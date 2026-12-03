//! The completion language: `extern` bodies, `type` sequences, sources and route names.
//!
//! An `extern` body and the right-hand side of a sequence `type` are read here into the
//! [`Sequence`] AST of `nu_protocol`, keeping the span of every part. An `extern` also gets the
//! ordinary [`Signature`] parameters Nushell needs to call the program, projected from the
//! flags and positionals that have a classic spelling; the whole body stays in its
//! [`ExternMeta`].
//!
//! The text is read byte by byte rather than with the signature lexer, because the language
//! glues markers to words that the lexer would split (`--[no-]track(-t)`, `-std=<std>`,
//! `@git-refs.name(kind: branch)`).

use crate::parse_shape_specs::{parse_completer, parse_shape_name};
use nu_protocol::{
    Branch, BuiltinTable, CompareTypes, Completion, Delegation, Element, ElementKind, ExternMeta,
    FixedColumn, Flag, FlagSpec, FlagValue, Group, Hole, Ledger, LedgerOp, ParseError,
    PositionalArg, RecordField, Repeat, RoutePart, Sequence, SequenceBuiltin, Signature, Span,
    Spanned, SpellingPart, SyntaxShape, TableRef, TableSource, Type, TypeExpr, TypeKind, Value,
    engine::StateWorkingSet,
};
use nu_utils::NuCow;

/// Where an element is written, which decides what a bare word means.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Level {
    /// The top of an `extern` body: a bare word is an untyped positional, as in a signature,
    /// and `name?:`, `...name:` and `--` are allowed.
    Extern,
    /// Anywhere else: a bare word is a type, so `TYPE` alone is an anonymous hole.
    Nested,
}

fn is_name_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-') || !byte.is_ascii()
}

fn is_separator(byte: u8) -> bool {
    byte.is_ascii_whitespace() || byte == b','
}

/// Whether a word ends an element: a separator, or a closer of the enclosing group.
fn ends_word(byte: Option<u8>) -> bool {
    byte.is_none_or(|byte| is_separator(byte) || matches!(byte, b')' | b']' | b'|'))
}

/// A comment-only line that starts like a flag or rest parameter is a commented-out parameter,
/// so it describes nothing (as in a `def` signature).
fn is_commented_out_parameter(comment: &str) -> bool {
    ["--", "-", "..."].iter().any(|prefix| {
        comment
            .strip_prefix(prefix)
            .and_then(|rest| rest.chars().next())
            .is_some_and(|c| c.is_alphabetic() || c == '$' || c == '_')
    })
}

/// A word of a delegation source such as `(command --until [";" "+"] --repeat)`.
struct SourceWord {
    text: String,
    span: Span,
    /// The items of a `[ … ]` word.
    list: Option<Vec<String>>,
}

/// Reads the completion language from one span of the source.
struct Reader<'a, 'b> {
    working_set: &'a mut StateWorkingSet<'b>,
    src: Vec<u8>,
    base: usize,
    pos: usize,
}

impl<'a, 'b> Reader<'a, 'b> {
    fn new(working_set: &'a mut StateWorkingSet<'b>, span: Span) -> Self {
        let src = working_set.get_span_contents(span).to_vec();
        Self {
            working_set,
            src,
            base: span.start,
            pos: 0,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn peek_at(&self, at: usize) -> Option<u8> {
        self.src.get(at).copied()
    }

    fn rest(&self) -> &[u8] {
        &self.src[self.pos.min(self.src.len())..]
    }

    fn span(&self, start: usize, end: usize) -> Span {
        Span::new(self.base + start, self.base + end)
    }

    fn text(&self, start: usize, end: usize) -> String {
        String::from_utf8_lossy(&self.src[start..end]).into_owned()
    }

    fn spanned(&self, start: usize, end: usize) -> Spanned<String> {
        Spanned {
            item: self.text(start, end),
            span: self.span(start, end),
        }
    }

    fn invalid(&mut self, message: &str, label: &str, start: usize, end: usize, help: &str) {
        let help = (!help.is_empty()).then(|| help.to_string());
        let span = self.span(start, end.max(start));
        self.working_set.error(ParseError::InvalidSequence(
            message.into(),
            span,
            label.into(),
            help,
        ));
    }

    fn skip_spaces(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t')) {
            self.pos += 1;
        }
    }

    fn skip_whitespace(&mut self) {
        while self.peek().is_some_and(|byte| byte.is_ascii_whitespace()) {
            self.pos += 1;
        }
    }

    /// Skip whitespace, commas and comments, returning each comment with whether it stands on
    /// a line of its own.
    fn skip_trivia(&mut self) -> Vec<(String, bool)> {
        let mut comments = vec![];
        loop {
            match self.peek() {
                Some(byte) if is_separator(byte) => self.pos += 1,
                Some(b'#') => {
                    let start = self.pos;
                    let standalone = self.src[..start]
                        .rsplit(|byte| *byte == b'\n')
                        .next()
                        .is_some_and(|line| line.iter().all(u8::is_ascii_whitespace));
                    while self.peek().is_some_and(|byte| byte != b'\n') {
                        self.pos += 1;
                    }
                    let comment = self.text(start + 1, self.pos).trim().to_string();
                    comments.push((comment, standalone));
                }
                _ => return comments,
            }
        }
    }

    /// Read a name made of letters, digits, `_` and `-`, returning where it starts and ends.
    fn read_name(&mut self) -> (usize, usize) {
        let start = self.pos;
        while self.peek().is_some_and(is_name_byte) {
            self.pos += 1;
        }
        (start, self.pos)
    }

    /// The index just past the quote that closes the one at `open`.
    fn quote_end(&self, open: usize) -> Option<usize> {
        let quote = self.src[open];
        let mut at = open + 1;
        while at < self.src.len() {
            match self.src[at] {
                b'\\' if quote == b'"' => at += 2,
                byte if byte == quote => return Some(at + 1),
                _ => at += 1,
            }
        }
        None
    }

    /// The index just past the bracket that closes the one at `open`, skipping quoted text.
    fn closing(&self, open: usize) -> Option<usize> {
        let (opener, closer) = match self.src[open] {
            b'(' => (b'(', b')'),
            b'[' => (b'[', b']'),
            b'<' => (b'<', b'>'),
            _ => return None,
        };
        let mut depth = 0usize;
        let mut at = open;
        while at < self.src.len() {
            match self.src[at] {
                b'"' | b'\'' | b'`' => {
                    at = self.quote_end(at)?;
                    continue;
                }
                byte if byte == opener => depth += 1,
                byte if byte == closer => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(at + 1);
                    }
                }
                _ => {}
            }
            at += 1;
        }
        None
    }

    /// Like [`Self::closing`], reporting an unclosed bracket and running to the end.
    fn closing_or_report(&mut self, open: usize, closer: &'static str) -> usize {
        match self.closing(open) {
            Some(end) => end,
            None => {
                let open_span = self.span(open, open + 1);
                let end = self.span(self.src.len(), self.src.len());
                self.working_set
                    .error(ParseError::unclosed(closer, open_span, end));
                self.src.len()
            }
        }
    }

    /// Read the quoted string at the current position, returning its text and the bounds of its
    /// contents. Double quotes take the usual escapes.
    fn read_quoted(&mut self) -> Option<(String, usize, usize)> {
        let open = self.pos;
        let Some(end) = self.quote_end(open) else {
            let quote = (self.src[open] as char).to_string();
            let open_span = self.span(open, open + 1);
            let end_span = self.span(self.src.len(), self.src.len());
            self.working_set
                .error(ParseError::unclosed(quote, open_span, end_span));
            self.pos = self.src.len();
            return None;
        };
        self.pos = end;
        let contents = &self.src[open + 1..end - 1];
        let text = if self.src[open] == b'"' {
            let mut out = Vec::with_capacity(contents.len());
            let mut bytes = contents.iter();
            while let Some(&byte) = bytes.next() {
                if byte != b'\\' {
                    out.push(byte);
                    continue;
                }
                match bytes.next() {
                    Some(b'n') => out.push(b'\n'),
                    Some(b't') => out.push(b'\t'),
                    Some(b'r') => out.push(b'\r'),
                    Some(&other) => out.push(other),
                    None => out.push(b'\\'),
                }
            }
            String::from_utf8_lossy(&out).into_owned()
        } else {
            String::from_utf8_lossy(contents).into_owned()
        };
        Some((text, open + 1, end - 1))
    }

    /// Read alternatives up to `close` (or the end): branches separated by `|`.
    fn parse_sequence(&mut self, close: Option<u8>, level: Level) -> Sequence {
        let start = self.pos;
        let mut branches = vec![self.parse_branch(close, level)];
        while self.peek() == Some(b'|') {
            self.pos += 1;
            branches.push(self.parse_branch(close, level));
        }
        Sequence {
            branches,
            span: self.span(start, self.pos),
        }
    }

    fn parse_branch(&mut self, close: Option<u8>, level: Level) -> Branch {
        let mut elements: Vec<Element> = vec![];
        self.skip_trivia();
        let start = self.pos;
        loop {
            match self.peek() {
                None | Some(b'|') => break,
                Some(byte) if Some(byte) == close => break,
                Some(byte @ (b')' | b']')) => {
                    let what = format!("unexpected `{}`", byte as char);
                    self.invalid(&what, "nothing to close here", self.pos, self.pos + 1, "");
                    self.pos += 1;
                }
                _ => {
                    let before = self.pos;
                    if let Some(element) = self.parse_element(level) {
                        elements.push(element);
                    }
                    if self.pos == before {
                        self.pos += 1;
                    }
                }
            }
            let comments = self.skip_trivia();
            if let Some(element) = elements.last_mut() {
                for (comment, standalone) in comments {
                    if standalone && is_commented_out_parameter(&comment) {
                        continue;
                    }
                    if !element.description.is_empty() {
                        element.description.push('\n');
                    }
                    element.description.push_str(&comment);
                }
            }
        }
        let span = match (elements.first(), elements.last()) {
            (Some(first), Some(last)) => Span::new(first.span.start, last.span.end),
            _ => self.span(start, start),
        };
        Branch { elements, span }
    }

    fn parse_element(&mut self, level: Level) -> Option<Element> {
        let start = self.pos;
        let kind = match self.peek()? {
            b'(' => self.parse_group(),
            b'[' => ElementKind::Group(Box::new(Group {
                body: self.parse_bracketed(),
                repeat: Repeat::Once,
                repeat_span: None,
            })),
            b'"' | b'\'' | b'`' => self.parse_quoted_element()?,
            b'$' => {
                self.pos += 1;
                let (name_start, name_end) = self.read_name();
                if name_start == name_end {
                    self.invalid(
                        "Expected a hole name after `$`",
                        "back-reference without a name",
                        start,
                        self.pos,
                        "`$name` matches the text the earlier hole `name` matched",
                    );
                    return None;
                }
                ElementKind::BackRef(self.spanned(name_start, name_end))
            }
            b'.' if self.rest().starts_with(b"...") => self.parse_rest_hole(level)?,
            b'-' if self.rest().starts_with(b"--") && ends_word(self.peek_at(self.pos + 2)) => {
                self.pos += 2;
                if level != Level::Extern {
                    self.invalid(
                        "A bare `--` in a sequence",
                        "write the literal as `\"--\"`",
                        start,
                        self.pos,
                        "a bare `--` is the terminator of an extern's positionals",
                    );
                    return None;
                }
                ElementKind::Terminator
            }
            b'-' | b'+' | b'/' => ElementKind::Flag(Box::new(self.parse_flag(None)?)),
            b'=' => {
                // A default value with no parameter before it: reported once, value skipped.
                let span = self.span(start, start + 1);
                self.working_set
                    .error(ParseError::Expected("parameter or flag", span));
                self.pos += 1;
                self.skip_spaces();
                self.skip_word();
                return None;
            }
            byte if is_name_byte(byte) => self.parse_named(level),
            byte => {
                let what = format!("Unexpected `{}` in a sequence", byte as char);
                while !ends_word(self.peek()) {
                    self.pos += 1;
                }
                self.invalid(
                    &what,
                    "not a literal, hole, flag or group",
                    start,
                    self.pos,
                    "literals are quoted: `\"@\"`",
                );
                return None;
            }
        };
        Some(Element {
            kind,
            span: self.span(start, self.pos),
            description: String::new(),
        })
    }

    /// A `[ … ]` at the current position, as a sequence.
    fn parse_bracketed(&mut self) -> Sequence {
        let open = self.pos;
        self.pos += 1;
        let body = self.parse_sequence(Some(b']'), Level::Nested);
        self.expect_closer(open, b']');
        body
    }

    fn expect_closer(&mut self, open: usize, closer: u8) {
        if self.peek() == Some(closer) {
            self.pos += 1;
        } else {
            let open_span = self.span(open, open + 1);
            let end = self.span(self.pos, self.pos);
            let closer = if closer == b')' { ")" } else { "]" };
            self.working_set
                .error(ParseError::unclosed(closer, open_span, end));
        }
    }

    fn parse_group(&mut self) -> ElementKind {
        let open = self.pos;
        self.pos += 1;
        let body = self.parse_sequence(Some(b')'), Level::Nested);
        self.expect_closer(open, b')');
        let repeat = match self.peek() {
            Some(b'?') => Repeat::Optional,
            Some(b'*') => Repeat::ZeroOrMore,
            Some(b'+') => Repeat::OneOrMore,
            _ => Repeat::Once,
        };
        let repeat_span = (repeat != Repeat::Once).then(|| {
            self.pos += 1;
            self.span(self.pos - 1, self.pos)
        });
        ElementKind::Group(Box::new(Group {
            body,
            repeat,
            repeat_span,
        }))
    }

    /// A quoted literal, or a quoted flag spelling followed by `:` (`"-c:<stream>": string`).
    fn parse_quoted_element(&mut self) -> Option<ElementKind> {
        let start = self.pos;
        let (text, contents_start, contents_end) = self.read_quoted()?;
        if self.peek() == Some(b':') && text.starts_with(['-', '+', '/']) {
            return Some(ElementKind::Flag(Box::new(
                self.parse_flag(Some((contents_start, contents_end)))?,
            )));
        }
        if text.is_empty() {
            self.invalid("An empty literal", "matches nothing", start, self.pos, "");
            return None;
        }
        Some(ElementKind::Literal(text))
    }

    fn parse_rest_hole(&mut self, level: Level) -> Option<ElementKind> {
        let start = self.pos;
        self.pos += 3;
        let (name_start, name_end) = self.read_name();
        if name_start == name_end {
            self.invalid(
                "Expected a name after `...`",
                "rest without a name",
                start,
                self.pos,
                "",
            );
            return None;
        }
        if level != Level::Extern {
            self.invalid(
                "A rest parameter inside a sequence",
                "only at the top of an extern",
                start,
                name_end,
                "a repeated part of a sequence is written `( … )*`",
            );
        }
        let name = self.spanned(name_start, name_end);
        let ty = self.parse_annotation();
        Some(ElementKind::Hole(Hole {
            name: Some(name),
            optional: false,
            rest: true,
            ty,
        }))
    }

    /// `: TYPE` after a name, or `any` when there is none; then any default value, which an
    /// `extern` ignores as a signature does.
    fn parse_annotation(&mut self) -> TypeExpr {
        let ty = if self.peek() == Some(b':') {
            self.pos += 1;
            self.skip_whitespace();
            self.parse_type_expr()
        } else {
            TypeExpr {
                kind: TypeKind::Shape(SyntaxShape::Any),
                span: self.span(self.pos, self.pos),
                completion: None,
                completion_span: None,
            }
        };
        self.skip_default_value();
        ty
    }

    /// Skip ` = value` after a parameter, which an `extern` accepts and ignores as a signature
    /// does, reporting a second default.
    fn skip_default_value(&mut self) {
        let mut defaults = 0;
        loop {
            let save = self.pos;
            self.skip_spaces();
            if defaults > 0 && self.peek() == Some(b':') {
                // A type after the default: reported, and skipped with its type.
                let span = self.span(self.pos, self.pos + 1);
                self.working_set.error(ParseError::Expected("type", span));
                self.pos += 1;
                self.skip_spaces();
                self.skip_word();
                return;
            }
            if self.peek() != Some(b'=') {
                self.pos = save;
                return;
            }
            let equals = self.pos;
            self.pos += 1;
            self.skip_spaces();
            self.skip_word();
            defaults += 1;
            if defaults == 2 {
                let span = self.span(equals, equals + 1);
                self.working_set.error(ParseError::LabeledErrorWithHelp {
                    error: "A positional parameter or flag can have at most one default value."
                        .into(),
                    label: "extra default value".into(),
                    help: "remove the extra default value".into(),
                    span,
                });
            }
        }
    }

    /// Skip one value word, with its quotes and brackets.
    fn skip_word(&mut self) {
        while !ends_word(self.peek()) {
            match self.peek() {
                Some(b'"' | b'\'' | b'`') => {
                    self.pos = self.quote_end(self.pos).unwrap_or(self.src.len())
                }
                Some(b'(' | b'[' | b'{') => {
                    self.pos = self.closing(self.pos).unwrap_or(self.src.len())
                }
                _ => self.pos += 1,
            }
        }
    }

    /// A word starting with a name: `name: TYPE`, or at the top of an extern a positional, or
    /// elsewhere an anonymous hole of the type the word names.
    fn parse_named(&mut self, level: Level) -> ElementKind {
        let start = self.pos;
        let (name_start, name_end) = self.read_name();
        let optional = self.peek() == Some(b'?');
        let typed = self.peek_at(self.pos + usize::from(optional)) == Some(b':');
        if level == Level::Nested && !typed {
            self.pos = start;
            return ElementKind::Hole(Hole {
                name: None,
                optional: false,
                rest: false,
                ty: self.parse_type_expr(),
            });
        }
        if optional {
            self.pos += 1;
            if level == Level::Nested {
                self.invalid(
                    "An optional hole inside a sequence",
                    "`?` only makes an extern's positional optional",
                    name_start,
                    self.pos,
                    "an optional part of a sequence is written `( … )?`",
                );
            }
        }
        let name = self.spanned(name_start, name_end);
        let ty = self.parse_annotation();
        ElementKind::Hole(Hole {
            name: Some(name),
            optional,
            rest: false,
            ty,
        })
    }

    /// A flag: its spelling (already quoted, or read here), then `: TYPE`, `: ...TYPE` or
    /// `: [name: T, value: U]`.
    fn parse_flag(&mut self, quoted: Option<(usize, usize)>) -> Option<FlagSpec> {
        let (spelling_start, spelling_end) = match quoted {
            Some(bounds) => bounds,
            None => {
                let start = self.pos;
                while let Some(byte) = self.peek() {
                    match byte {
                        b'<' | b'[' | b'(' => {
                            self.pos = self.closing(self.pos).unwrap_or(self.src.len())
                        }
                        b':' => break,
                        _ if ends_word(Some(byte)) => break,
                        _ => self.pos += 1,
                    }
                }
                (start, self.pos)
            }
        };
        let mut flag = self.parse_spelling(spelling_start, spelling_end)?;
        flag.span = self.span(
            quoted.map_or(spelling_start, |(start, _)| start - 1),
            quoted.map_or(spelling_end, |(_, end)| end + 1),
        );

        // `--long (-s)`, the short alternative written apart.
        let save = self.pos;
        self.skip_spaces();
        if flag.short.is_none()
            && flag.leading_text().starts_with("--")
            && self.rest().starts_with(b"(-")
            && self.peek_at(self.pos + 3) == Some(b')')
        {
            let letter = self.src[self.pos + 2] as char;
            flag.short = Some(Spanned {
                item: letter,
                span: self.span(self.pos + 2, self.pos + 3),
            });
            self.pos += 4;
        } else {
            self.pos = save;
        }

        if self.peek() == Some(b':') {
            self.pos += 1;
            self.skip_whitespace();
            flag.value = if self.rest().starts_with(b"...") {
                self.pos += 3;
                FlagValue::Variadic(self.parse_type_expr())
            } else if self.peek() == Some(b'[') && self.is_word_list(self.pos) {
                self.parse_word_list()
            } else {
                FlagValue::Value(self.parse_type_expr())
            };
        }
        self.skip_default_value();

        if flag.is_glued() && !matches!(flag.value, FlagValue::Value(_)) {
            self.invalid(
                "A glued value needs a type",
                "this spelling has a hole",
                spelling_start,
                spelling_end,
                "give the hole's type after the spelling: `-I<dir>: directory`",
            );
        }
        Some(flag)
    }

    /// Read the parts and markers of a flag spelling between `start` and `end`.
    fn parse_spelling(&mut self, start: usize, end: usize) -> Option<FlagSpec> {
        let mut flag = FlagSpec {
            spelling: vec![],
            span: self.span(start, end),
            short: None,
            negatable: None,
            optional_attached: None,
            repeatable: None,
            value: FlagValue::Switch,
        };
        let mut text_start = start;
        let mut text: Vec<u8> = vec![];
        let flush =
            |reader: &Self, flag: &mut FlagSpec, text: &mut Vec<u8>, from: usize, to: usize| {
                if !text.is_empty() {
                    flag.spelling.push(SpellingPart::Text(Spanned {
                        item: String::from_utf8_lossy(text).into_owned(),
                        span: reader.span(from, to),
                    }));
                    text.clear();
                }
            };
        let mut at = start;
        while at < end {
            let byte = self.src[at];
            let close = |open: u8, close: u8| {
                (open == byte)
                    .then(|| self.src[at..end].iter().position(|b| *b == close))
                    .flatten()
                    .map(|offset| at + offset)
            };
            match byte {
                b'[' => {
                    let Some(close) = close(b'[', b']') else {
                        self.invalid("Unclosed `[` in a flag spelling", "", at, end, "");
                        return None;
                    };
                    let marker = &self.src[at + 1..close];
                    let span = self.span(at, close + 1);
                    if marker == b"no-" && text == b"--" && flag.spelling.is_empty() {
                        flag.negatable = Some(span);
                    } else if marker == b"=" {
                        flag.optional_attached = Some(span);
                    } else {
                        self.invalid(
                            "Unknown marker in a flag spelling",
                            "not `[no-]` or `[=]`",
                            at,
                            close + 1,
                            "`--[no-]name` declares a negatable flag, `--name[=]: T` an optional `=`-attached value",
                        );
                    }
                    at = close + 1;
                }
                b'<' => {
                    let Some(close) = close(b'<', b'>') else {
                        self.invalid("Unclosed `<` in a flag spelling", "", at, end, "");
                        return None;
                    };
                    flush(self, &mut flag, &mut text, text_start, at);
                    let name_ok =
                        close > at + 1 && self.src[at + 1..close].iter().all(|b| is_name_byte(*b));
                    if !name_ok {
                        self.invalid(
                            "Expected a hole name in `< >`",
                            "",
                            at,
                            close + 1,
                            "a glued value is written like a man page: `-I<dir>: directory`",
                        );
                    }
                    flag.spelling
                        .push(SpellingPart::Hole(self.spanned(at + 1, close)));
                    at = close + 1;
                    text_start = at;
                }
                b'(' => {
                    let Some(close) = close(b'(', b')') else {
                        self.invalid("Unclosed `(` in a flag spelling", "", at, end, "");
                        return None;
                    };
                    let inner = &self.src[at + 1..close];
                    match inner {
                        [b'-', letter] if letter.is_ascii_graphic() => {
                            flag.short = Some(Spanned {
                                item: *letter as char,
                                span: self.span(at + 2, close),
                            });
                        }
                        _ => self.invalid(
                            "Expected a short flag in `( )`",
                            "",
                            at,
                            close + 1,
                            "a long flag's short form is written `--long(-s)`",
                        ),
                    }
                    at = close + 1;
                }
                b'*' => {
                    flag.repeatable = Some(self.span(at, at + 1));
                    at += 1;
                }
                _ => {
                    if text.is_empty() {
                        text_start = at;
                    }
                    text.push(byte);
                    at += 1;
                }
            }
        }
        flush(self, &mut flag, &mut text, text_start, at);

        let leader_ok = matches!(flag.spelling.first(), Some(SpellingPart::Text(text)) if text.item.len() > 1 || text.item == "+" || flag.spelling.len() > 1);
        if !leader_ok {
            self.invalid(
                "Expected a flag name",
                "a flag is spelled `--name`, `-n`, `-name`, `+name` or `/NAME`",
                start,
                end,
                "",
            );
            return None;
        }
        Some(flag)
    }

    /// Whether the `[ … ]` at `open` is a flag's fixed run of words: named holes separated by
    /// commas, as in a signature (`--arg: [name: string, value: string]`). Any other bracketed
    /// value is a sequence read inside one word.
    fn is_word_list(&self, open: usize) -> bool {
        let Some(end) = self.closing(open) else {
            return false;
        };
        let mut depth = 0usize;
        let mut at = open + 1;
        let mut comma = false;
        while at < end - 1 {
            match self.src[at] {
                b'"' | b'\'' | b'`' if depth == 0 => return false,
                b'(' | b'[' | b'<' => depth += 1,
                b')' | b']' | b'>' => depth = depth.saturating_sub(1),
                b',' if depth == 0 => comma = true,
                b'|' if depth == 0 => return false,
                _ => {}
            }
            at += 1;
        }
        comma
    }

    /// `[name: T, value: U]` after a flag.
    fn parse_word_list(&mut self) -> FlagValue {
        let open = self.pos;
        let body = self.parse_bracketed();
        let mut holes = vec![];
        for branch in body.branches {
            for element in branch.elements {
                match element.kind {
                    ElementKind::Hole(hole)
                        if hole.name.is_some() && !hole.rest && !hole.optional =>
                    {
                        holes.push(hole)
                    }
                    _ => self.invalid(
                        "Expected a named hole in a flag's words",
                        "",
                        element.span.start - self.base,
                        element.span.end - self.base,
                        "each word of `--arg: [name: T, value: U]` is a named hole",
                    ),
                }
            }
        }
        if holes.is_empty() {
            self.invalid("A flag with no words", "", open, self.pos, "");
        }
        FlagValue::Words(holes)
    }

    /// A type, then its `@source` if one follows.
    fn parse_type_expr(&mut self) -> TypeExpr {
        let start = self.pos;
        let kind = match self.peek() {
            Some(b'[') => TypeKind::Sequence(self.parse_bracketed()),
            Some(byte) if is_name_byte(byte) => {
                let (name_start, name_end) = self.read_name();
                if self.peek() == Some(b'<') {
                    self.parse_generic(name_start, name_end)
                } else {
                    self.resolve_type_name(name_start, name_end)
                }
            }
            _ => {
                let span = self.span(self.pos, self.pos);
                self.working_set.error(ParseError::Expected("type", span));
                TypeKind::Shape(SyntaxShape::Any)
            }
        };
        let span = self.span(start, self.pos);
        let (completion, completion_span) = if self.peek() == Some(b'@') {
            let at = self.pos;
            let completion = self.parse_source();
            (completion, Some(self.span(at, self.pos)))
        } else {
            (None, None)
        };
        TypeExpr {
            kind,
            span,
            completion,
            completion_span,
        }
    }

    fn resolve_type_name(&mut self, start: usize, end: usize) -> TypeKind {
        let name = &self.src[start..end];
        if let Some(builtin) = SequenceBuiltin::from_name(name) {
            return TypeKind::Builtin(builtin);
        }
        if let Some(id) = self.working_set.find_type_alias(name) {
            return TypeKind::Alias(id);
        }
        let name = name.to_vec();
        let span = self.span(start, end);
        TypeKind::Shape(parse_shape_name(self.working_set, &name, span))
    }

    /// `list<T>`, `record<k: T, …>`, or another generic Nushell type.
    fn parse_generic(&mut self, name_start: usize, name_end: usize) -> TypeKind {
        let open = self.pos;
        let end = self.closing_or_report(open, ">");
        match &self.src[name_start..name_end] {
            b"list" => {
                self.pos = open + 1;
                self.skip_whitespace();
                let inner = self
                    .parse_command_name(end)
                    .unwrap_or_else(|| self.parse_type_expr());
                self.finish_generic(end);
                TypeKind::List(Box::new(inner))
            }
            b"record" => {
                self.pos = open + 1;
                let mut fields = vec![];
                loop {
                    self.skip_trivia();
                    if self.pos + 1 >= end {
                        break;
                    }
                    let key = match self.peek() {
                        Some(b'"' | b'\'' | b'`') => match self.read_quoted() {
                            Some((text, start, end)) => Spanned {
                                item: text,
                                span: self.span(start, end),
                            },
                            None => break,
                        },
                        _ => {
                            let (key_start, key_end) = self.read_name();
                            self.spanned(key_start, key_end)
                        }
                    };
                    self.skip_spaces();
                    if key.item.is_empty() || self.peek() != Some(b':') {
                        let span = self.span(self.pos, self.pos);
                        self.working_set
                            .error(ParseError::Expected("`key: type` in record<…>", span));
                        break;
                    }
                    self.pos += 1;
                    self.skip_whitespace();
                    let ty = self.parse_type_expr();
                    fields.push(RecordField { key, ty });
                }
                self.pos = end;
                TypeKind::Record(fields)
            }
            _ => {
                let span = self.span(name_start, end);
                let bytes = self.src[name_start..end].to_vec();
                self.pos = end;
                TypeKind::Shape(parse_shape_name(self.working_set, &bytes, span))
            }
        }
    }

    /// Step past the `>` of a generic type that ends at `end`, reporting anything before it.
    fn finish_generic(&mut self, end: usize) {
        self.skip_whitespace();
        if self.pos + 1 < end {
            let span = self.span(self.pos, end - 1);
            self.working_set.error(ParseError::ExtraTokens(span));
        }
        self.pos = end;
    }

    /// The name of an extern inside `list<…>` (`list<ld>`): a name that is no type but a
    /// command, alone up to the `>` at `end - 1`.
    fn parse_command_name(&mut self, end: usize) -> Option<TypeExpr> {
        let start = self.pos;
        let (name_start, name_end) = self.read_name();
        let name = &self.src[name_start..name_end];
        let alone = self.src[name_end..end - 1]
            .iter()
            .all(u8::is_ascii_whitespace);
        let is_command = alone
            && !name.is_empty()
            && SequenceBuiltin::from_name(name).is_none()
            && !crate::parse_shape_specs::BUILTIN_TYPE_NAMES.contains(&name)
            && self.working_set.find_type_alias(name).is_none()
            && self.working_set.find_decl(name).is_some();
        if !is_command {
            self.pos = start;
            return None;
        }
        Some(TypeExpr {
            kind: TypeKind::Command(self.text(name_start, name_end)),
            span: self.span(name_start, name_end),
            completion: None,
            completion_span: None,
        })
    }

    /// What follows `@`.
    fn parse_source(&mut self) -> Option<Completion> {
        let at = self.pos;
        self.pos += 1;
        match self.peek() {
            Some(b'[') => {
                let end = self.closing_or_report(self.pos, "]");
                let bytes = self.src[self.pos..end].to_vec();
                let span = self.span(self.pos, end);
                self.pos = end;
                parse_completer(self.working_set, &bytes, span)
            }
            Some(b'"' | b'\'' | b'`') => {
                let start = self.pos;
                self.read_quoted()?;
                let bytes = self.src[start..self.pos].to_vec();
                let span = self.span(start, self.pos);
                parse_completer(self.working_set, &bytes, span)
            }
            Some(b'$') => self.parse_const_source(),
            Some(b'(') => self.parse_delegation(),
            Some(byte) if is_name_byte(byte) => self.parse_named_source(),
            _ => {
                let span = self.span(at, self.pos);
                self.working_set
                    .error(ParseError::Expected("completion source after `@`", span));
                None
            }
        }
    }

    /// `.column` and `(k: v, …)` after a source's name.
    fn parse_projection(&mut self) -> (Option<Spanned<String>>, Vec<FixedColumn>) {
        let column = if self.peek() == Some(b'.') {
            self.pos += 1;
            let (start, end) = self.read_name();
            if start == end {
                let span = self.span(start, end);
                self.working_set
                    .error(ParseError::Expected("column name after `.`", span));
                None
            } else {
                Some(self.spanned(start, end))
            }
        } else {
            None
        };
        let fixed = if self.peek() == Some(b'(') {
            self.parse_fixed()
        } else {
            vec![]
        };
        (column, fixed)
    }

    fn parse_fixed(&mut self) -> Vec<FixedColumn> {
        let end = self.closing_or_report(self.pos, ")");
        self.pos += 1;
        let mut fixed = vec![];
        loop {
            self.skip_trivia();
            if self.pos + 1 >= end {
                break;
            }
            let (key_start, key_end) = self.read_name();
            self.skip_spaces();
            if key_start == key_end || self.peek() != Some(b':') {
                let span = self.span(self.pos, self.pos);
                self.working_set
                    .error(ParseError::Expected("`column: value`", span));
                break;
            }
            self.pos += 1;
            self.skip_spaces();
            let value = match self.peek() {
                Some(b'"' | b'\'' | b'`') => match self.read_quoted() {
                    Some((text, start, end)) => Spanned {
                        item: text,
                        span: self.span(start, end),
                    },
                    None => break,
                },
                _ => {
                    let start = self.pos;
                    while self.pos + 1 < end && !ends_word(self.peek()) {
                        self.pos += 1;
                    }
                    self.spanned(start, self.pos)
                }
            };
            if value.item.is_empty() {
                self.working_set
                    .error(ParseError::Expected("a value", value.span));
                break;
            }
            fixed.push(FixedColumn {
                column: self.spanned(key_start, key_end),
                value,
            });
        }
        self.pos = end;
        fixed
    }

    /// `@NAME`, `@NAME.column`, `@NAME.column(k: v)`.
    fn parse_named_source(&mut self) -> Option<Completion> {
        let (name_start, name_end) = self.read_name();
        let name = self.src[name_start..name_end].to_vec();
        let name_span = self.span(name_start, name_end);
        let (column, fixed) = self.parse_projection();
        let plain = column.is_none() && fixed.is_empty();
        if plain {
            match name.as_slice() {
                b"command" => {
                    return Some(Completion::Delegation(Delegation::Command {
                        until: vec![],
                        repeat: false,
                        lazy: false,
                    }));
                }
                b"remote" => {
                    return Some(Completion::Delegation(Delegation::Remote {
                        destination: None,
                    }));
                }
                _ => {}
            }
        }
        let table = if let Some(decl_id) = self.working_set.find_decl(&name) {
            if plain {
                // A command named alone is a completer, as in a `def` signature.
                return Some(Completion::Command(decl_id));
            }
            TableRef::Provider(decl_id)
        } else if let Some(builtin) = BuiltinTable::from_name(&name) {
            TableRef::Builtin(builtin)
        } else {
            self.working_set
                .error(ParseError::UnknownCommand(name_span));
            return None;
        };
        let source = TableSource {
            table,
            table_span: name_span,
            column,
            fixed,
        };
        check_columns(self.working_set, &source);
        Some(Completion::Table(Box::new(source)))
    }

    /// `@$name`, `@$name.column`, `@$name.column(k: v)`: a `const` table.
    fn parse_const_source(&mut self) -> Option<Completion> {
        let start = self.pos;
        self.pos += 1;
        let (_, name_end) = self.read_name();
        let name = self.src[start..name_end].to_vec();
        let name_span = self.span(start, name_end);
        let (column, fixed) = self.parse_projection();
        let value = self
            .working_set
            .find_variable(&name)
            .and_then(|var_id| self.working_set.get_variable(var_id).const_val.clone());
        let Some(value) = value else {
            self.invalid(
                "Not a constant",
                "a table source must be known when the declaration is parsed",
                start,
                name_end,
                "declare it with `const`",
            );
            return None;
        };
        if column.is_none()
            && fixed.is_empty()
            && let Value::List { vals, .. } = &value
            && !vals.iter().any(|val| matches!(val, Value::Record { .. }))
        {
            let words = vals.iter().map(|val| val.coerce_string()).collect();
            return match words {
                Ok(words) => Some(Completion::List(NuCow::Owned(words))),
                Err(err) => {
                    self.working_set
                        .error(err.wrap(self.working_set, name_span));
                    None
                }
            };
        }
        let source = TableSource {
            table: TableRef::Const(Box::new(value)),
            table_span: name_span,
            column,
            fixed,
        };
        check_columns(self.working_set, &source);
        Some(Completion::Table(Box::new(source)))
    }

    /// The words between the parentheses at the current position.
    fn read_source_words(&mut self, end: usize) -> Vec<SourceWord> {
        let mut words = vec![];
        self.pos += 1;
        loop {
            self.skip_whitespace();
            if self.pos + 1 >= end {
                break;
            }
            let start = self.pos;
            let (text, list) = match self.peek() {
                Some(b'"' | b'\'' | b'`') => match self.read_quoted() {
                    Some((text, _, _)) => (text, None),
                    None => break,
                },
                Some(b'[') => {
                    let list_end = self.closing_or_report(self.pos, "]");
                    self.pos += 1;
                    let mut items = vec![];
                    loop {
                        self.skip_trivia();
                        if self.pos + 1 >= list_end {
                            break;
                        }
                        match self.peek() {
                            Some(b'"' | b'\'' | b'`') => match self.read_quoted() {
                                Some((text, _, _)) => items.push(text),
                                None => break,
                            },
                            _ => {
                                let item_start = self.pos;
                                while self.pos + 1 < list_end
                                    && !self.peek().is_some_and(is_separator)
                                {
                                    self.pos += 1;
                                }
                                items.push(self.text(item_start, self.pos));
                            }
                        }
                    }
                    self.pos = list_end;
                    (self.text(start, list_end), Some(items))
                }
                _ => {
                    while self.pos + 1 < end
                        && !self.peek().is_some_and(|b| b.is_ascii_whitespace())
                    {
                        self.pos += 1;
                    }
                    (self.text(start, self.pos), None)
                }
            };
            words.push(SourceWord {
                text,
                span: self.span(start, self.pos),
                list,
            });
        }
        self.pos = end;
        words
    }

    /// `(command …)`, `(argv-of …)`, `(script …)`, `(remote …)`, `(labels …)`.
    fn parse_delegation(&mut self) -> Option<Completion> {
        let open = self.pos;
        let end = self.closing_or_report(open, ")");
        let words = self.read_source_words(end);
        let Some((head, args)) = words.split_first() else {
            self.invalid("An empty source", "", open, end, "");
            return None;
        };
        let spanned = |word: &SourceWord| Spanned {
            item: word.text.clone(),
            span: word.span,
        };
        let unexpected = |reader: &mut Self, word: &SourceWord| {
            let span = word.span;
            reader.working_set.error(ParseError::InvalidSequence(
                format!("Unexpected `{}` in `({} …)`", word.text, head.text),
                span,
                "not understood here".into(),
                None,
            ));
        };
        let completion = match head.text.as_str() {
            "command" => {
                let (mut until, mut repeat, mut lazy) = (vec![], false, false);
                let mut args = args.iter();
                while let Some(word) = args.next() {
                    match word.text.as_str() {
                        "--until" => match args.next() {
                            Some(word) => {
                                until = word.list.clone().unwrap_or_else(|| vec![word.text.clone()])
                            }
                            None => unexpected(self, word),
                        },
                        "--repeat" => repeat = true,
                        "--lazy" => lazy = true,
                        _ => unexpected(self, word),
                    }
                }
                Completion::Delegation(Delegation::Command {
                    until,
                    repeat,
                    lazy,
                })
            }
            "argv-of" => {
                let Some(command) = args.first().filter(|word| !word.text.starts_with('-')) else {
                    self.invalid(
                        "`(argv-of …)` needs a command",
                        "",
                        open,
                        end,
                        "`(argv-of ld --split \",\")`",
                    );
                    return None;
                };
                if self
                    .working_set
                    .find_decl(command.text.as_bytes())
                    .is_none()
                {
                    self.working_set
                        .error(ParseError::UnknownCommand(command.span));
                }
                let mut split = None;
                let mut rest = args[1..].iter();
                while let Some(word) = rest.next() {
                    match (word.text.as_str(), rest.next()) {
                        ("--split", Some(by)) => split = Some(by.text.clone()),
                        _ => unexpected(self, word),
                    }
                }
                Completion::Delegation(Delegation::ArgvOf {
                    command: spanned(command),
                    split,
                })
            }
            "script" => match args {
                [shell] => Completion::Delegation(Delegation::Script {
                    shell: spanned(shell),
                }),
                _ => {
                    self.invalid("`(script …)` takes a shell", "", open, end, "`(script sh)`");
                    return None;
                }
            },
            "remote" => match args {
                [] => Completion::Delegation(Delegation::Remote { destination: None }),
                [destination] => Completion::Delegation(Delegation::Remote {
                    destination: Some(spanned(destination)),
                }),
                [_, extra, ..] => {
                    unexpected(self, extra);
                    return None;
                }
            },
            "labels" => {
                let Some((name, flags)) = args.split_first() else {
                    self.invalid("`(labels …)` needs a ledger name", "", open, end, "");
                    return None;
                };
                let op = match flags {
                    [] => LedgerOp::Available,
                    [flag] if flag.text == "--declare" => LedgerOp::Declare,
                    [flag] if flag.text == "--consume" => LedgerOp::Consume,
                    [flag, ..] => {
                        unexpected(self, flag);
                        return None;
                    }
                };
                Completion::Ledger(Ledger {
                    name: spanned(name),
                    op,
                })
            }
            _ => {
                self.working_set.error(ParseError::InvalidSequence(
                    format!("Unknown source `({} …)`", head.text),
                    head.span,
                    "not a source form".into(),
                    Some(
                        "a parenthesized source is `(command …)`, `(argv-of …)`, \
                         `(script …)`, `(remote …)` or `(labels …)`"
                            .into(),
                    ),
                ));
                return None;
            }
        };
        Some(completion)
    }
}

/// The columns of a table source and their types, when they are known while parsing: from a
/// provider's declared output (`-> table<name: string, kind: string>`) or a `const` table.
fn table_columns(working_set: &StateWorkingSet, table: &TableRef) -> Option<Vec<(String, Type)>> {
    let columns: Vec<(String, Type)> = match table {
        TableRef::Provider(decl_id) => working_set
            .get_decl(*decl_id)
            .signature()
            .input_output_types
            .iter()
            .flat_map(|(_, output)| match output {
                Type::Table(columns) => columns.iter().cloned().collect::<Vec<_>>(),
                Type::List(item) => match &**item {
                    Type::Record(columns) => columns.iter().cloned().collect(),
                    _ => vec![],
                },
                _ => vec![],
            })
            .collect(),
        TableRef::Const(value) => match &**value {
            Value::List { vals, .. } => {
                let mut columns: Vec<(String, Type)> = vec![];
                for val in vals {
                    if let Value::Record { val: record, .. } = val {
                        for (column, value) in record.iter() {
                            if !columns.iter().any(|(name, _)| name == column) {
                                columns.push((column.clone(), value.get_type()));
                            }
                        }
                    }
                }
                columns
            }
            _ => vec![],
        },
        TableRef::Builtin(_) => vec![],
    };
    (!columns.is_empty()).then_some(columns)
}

fn source_name(working_set: &StateWorkingSet, source: &TableSource) -> String {
    String::from_utf8_lossy(working_set.get_span_contents(source.table_span)).into_owned()
}

/// Report a column or fixed key that the source's known columns don't have.
fn check_columns(working_set: &mut StateWorkingSet, source: &TableSource) {
    let Some(columns) = table_columns(working_set, &source.table) else {
        return;
    };
    let named = source
        .column
        .iter()
        .chain(source.fixed.iter().map(|fixed| &fixed.column));
    let mut errors = vec![];
    for column in named {
        if !columns.iter().any(|(name, _)| *name == column.item) {
            errors.push(ParseError::UnknownSourceColumn {
                source_name: source_name(working_set, source),
                column: column.item.clone(),
                columns: columns
                    .iter()
                    .map(|(name, _)| name.as_str())
                    .collect::<Vec<_>>()
                    .join(", "),
                span: column.span,
            });
        }
    }
    for error in errors {
        working_set.error(error);
    }
}

/// The shape Nushell gives a word of this type: a type alias's shape, an ordinary type, and
/// `string` for everything the completion language reads inside a word.
pub(crate) fn word_shape(working_set: &StateWorkingSet, ty: &TypeExpr) -> SyntaxShape {
    match &ty.kind {
        TypeKind::Shape(shape) => shape.clone(),
        TypeKind::Alias(id) => working_set.get_type_alias(*id).shape.clone(),
        _ => SyntaxShape::String,
    }
}

/// The completion of a type: its own `@source`, or that of the alias it names.
fn type_completion(working_set: &StateWorkingSet, ty: &TypeExpr) -> Option<Completion> {
    ty.completion.clone().or_else(|| match &ty.kind {
        TypeKind::Alias(id) => working_set.get_type_alias(*id).completion.clone(),
        _ => None,
    })
}

/// Parse an `extern` body, the text between its brackets.
///
/// The returned signature has the parameters Nushell needs to call the program: each named
/// positional, and each flag with a classic spelling (`--long(-s)`, `--long`, `-s`, and both
/// halves of `--[no-]long`). Other spellings reach the program as they are written. The whole
/// body, with every spelling and group, is in the signature's [`ExternMeta`]; it is checked as
/// a whole by [`check_declaration`] once the extern's route is known.
pub(crate) fn parse_extern_signature(
    working_set: &mut StateWorkingSet,
    span: Span,
) -> Box<Signature> {
    let mut reader = Reader::new(working_set, span);
    let sequence = reader.parse_sequence(None, Level::Extern);
    if sequence.branches.len() > 1 {
        working_set.error(ParseError::InvalidSequence(
            "Alternatives at the top of an extern".into(),
            sequence.span,
            "the body is one sequence".into(),
            Some(
                "group them, `( a | b )`, or declare the same name again for another reading"
                    .into(),
            ),
        ));
    }
    let body: Vec<Element> = sequence
        .branches
        .into_iter()
        .flat_map(|branch| branch.elements)
        .collect();

    let mut signature = Signature::new(String::new());
    for element in &body {
        match &element.kind {
            ElementKind::Hole(hole) => {
                project_positional(working_set, element, hole, &mut signature)
            }
            ElementKind::Flag(_) | ElementKind::Group(_) => element.visit(&mut |element| {
                if let ElementKind::Flag(flag) = &element.kind {
                    project_flag(working_set, flag, &element.description, &mut signature);
                }
            }),
            ElementKind::Literal(_) | ElementKind::BackRef(_) | ElementKind::Terminator => {}
        }
    }
    signature.extern_meta = Some(Box::new(ExternMeta::new(vec![], body)));
    Box::new(signature)
}

fn project_positional(
    working_set: &mut StateWorkingSet,
    element: &Element,
    hole: &Hole,
    signature: &mut Signature,
) {
    let Some(name) = &hole.name else {
        working_set.error(ParseError::InvalidSequence(
            "A positional of an extern needs a name".into(),
            element.span,
            "no name".into(),
            Some("write `name: TYPE`".into()),
        ));
        return;
    };
    let positional = PositionalArg {
        name: name.item.clone(),
        desc: element.description.clone(),
        shape: word_shape(working_set, &hole.ty),
        completion: type_completion(working_set, &hole.ty),
        var_id: None,
        default_value: None,
    };
    if hole.rest {
        // A program may read several runs of words (`find [...start: path, ...expr: find-expr]`);
        // Nushell's signature has room for the first, and passes the rest along with it.
        if signature.rest_positional.is_none() {
            signature.rest_positional = Some(positional);
        }
    } else if hole.optional {
        signature.optional_positional.push(positional);
    } else {
        if !signature.optional_positional.is_empty() {
            working_set.error(ParseError::RequiredAfterOptional(
                positional.name.clone(),
                element.span,
            ));
        }
        signature.required_positional.push(positional);
    }
}

fn project_flag(
    working_set: &StateWorkingSet,
    flag: &FlagSpec,
    description: &str,
    signature: &mut Signature,
) {
    if flag.is_glued() || flag.optional_attached.is_some() {
        return;
    }
    let (arg, completion) = match &flag.value {
        FlagValue::Switch => (None, None),
        FlagValue::Value(ty) => (
            Some(word_shape(working_set, ty)),
            type_completion(working_set, ty),
        ),
        FlagValue::Variadic(_) | FlagValue::Words(_) => return,
    };
    let text = flag.leading_text();
    let mut named = Flag::new(String::new());
    named.desc = description.to_string();
    named.arg = arg;
    named.completion = completion;
    if let Some(long) = text.strip_prefix("--") {
        named.long = long.to_string();
        named.short = flag.short.as_ref().map(|short| short.item);
        signature.named.push(named);
        if flag.negatable.is_some() {
            signature
                .named
                .push(Flag::new(format!("no-{long}")).desc(description));
        }
    } else if let Some(short) = text.strip_prefix('-')
        && let [letter] = short.chars().collect::<Vec<_>>().as_slice()
    {
        named.short = Some(*letter);
        signature.named.push(named);
    }
}

/// Whether the right-hand side of a `type` is written in the completion language: a sequence,
/// alternatives, or a type with an `@source`.
pub(crate) fn is_sequence_type(bytes: &[u8]) -> bool {
    bytes.trim_ascii_start().starts_with(b"[")
        || has_top_level(bytes, b'|')
        || bytes.contains(&b'@')
}

/// Whether `byte` occurs in `bytes` outside quotes and brackets.
fn has_top_level(bytes: &[u8], wanted: u8) -> bool {
    let mut depth = 0usize;
    let mut quote = None;
    for &byte in bytes {
        match (quote, byte) {
            (Some(q), _) if byte == q => quote = None,
            (Some(_), _) => {}
            (None, b'"' | b'\'' | b'`') => quote = Some(byte),
            (None, b'(' | b'[' | b'<') => depth += 1,
            (None, b')' | b']' | b'>') => depth = depth.saturating_sub(1),
            (None, _) if byte == wanted && depth == 0 => return true,
            _ => {}
        }
    }
    false
}

/// The shape a `type` written in the completion language has before its statement is parsed,
/// so that the statements of its block can name it in any order.
pub(crate) fn predeclared_type_shape(working_set: &mut StateWorkingSet, span: Span) -> SyntaxShape {
    let bytes = working_set.get_span_contents(span).to_vec();
    if bytes.trim_ascii_start().starts_with(b"[") || has_top_level(&bytes, b'|') {
        return SyntaxShape::String;
    }
    match crate::parse_shape_specs::completer_position(&bytes) {
        Some(at) => {
            let errors = working_set.parse_errors.len();
            let shape = parse_shape_name(working_set, bytes[..at].trim_ascii(), span);
            working_set.parse_errors.truncate(errors);
            shape
        }
        None => SyntaxShape::String,
    }
}

/// What the right-hand side of a `type` written in the completion language defines.
pub(crate) struct TypeDefinition {
    pub shape: SyntaxShape,
    pub sequence: Option<Sequence>,
    pub completion: Option<Completion>,
}

/// Parse the right-hand side of a `type` written in the completion language: alternatives
/// separated by `|`, each a bracketed sequence or a single type with an optional `@source`.
///
/// A single ordinary type with a source (`int@procs.pid`) is an alias of that type that also
/// carries the source; anything else is a sequence, which Nushell treats as a string.
pub(crate) fn parse_type_definition(
    working_set: &mut StateWorkingSet,
    span: Span,
) -> TypeDefinition {
    let mut reader = Reader::new(working_set, span);
    let start = reader.pos;
    let mut branches = vec![];
    loop {
        reader.skip_trivia();
        let branch_start = reader.pos;
        let branch = if reader.peek() == Some(b'[') {
            let mut inner = reader.parse_bracketed();
            if inner.branches.len() == 1 {
                let mut branch = inner.branches.remove(0);
                branch.span = reader.span(branch_start, reader.pos);
                branch
            } else {
                let span = inner.span;
                Branch {
                    elements: vec![Element {
                        kind: ElementKind::Group(Box::new(Group {
                            body: inner,
                            repeat: Repeat::Once,
                            repeat_span: None,
                        })),
                        span,
                        description: String::new(),
                    }],
                    span,
                }
            }
        } else {
            let ty = reader.parse_type_expr();
            let span = reader.span(branch_start, reader.pos);
            Branch {
                elements: vec![Element {
                    kind: ElementKind::Hole(Hole {
                        name: None,
                        optional: false,
                        rest: false,
                        ty,
                    }),
                    span,
                    description: String::new(),
                }],
                span,
            }
        };
        branches.push(branch);
        reader.skip_trivia();
        match reader.peek() {
            Some(b'|') => reader.pos += 1,
            None => break,
            Some(_) => {
                let extra = reader.span(reader.pos, reader.src.len());
                reader.working_set.error(ParseError::ExtraTokens(extra));
                break;
            }
        }
    }
    let sequence = Sequence {
        branches,
        span: reader.span(start, reader.pos),
    };
    drop(reader);

    if let [branch] = sequence.branches.as_slice()
        && let [element] = branch.elements.as_slice()
        && let ElementKind::Hole(Hole { name: None, ty, .. }) = &element.kind
        && matches!(ty.kind, TypeKind::Shape(_) | TypeKind::Alias(_))
    {
        return TypeDefinition {
            shape: word_shape(working_set, ty),
            completion: type_completion(working_set, ty),
            sequence: None,
        };
    }
    let elements: Vec<Element> = sequence
        .branches
        .iter()
        .flat_map(|branch| branch.elements.iter().cloned())
        .collect();
    check_declaration(working_set, &elements, None);
    TypeDefinition {
        shape: SyntaxShape::String,
        sequence: Some(sequence),
        completion: None,
    }
}

/// Parse an `extern`'s name as a route: command and subcommand words, then flags of the parent
/// with an optional literal value, `<name: TYPE>` holes, and `--`. A first word that names a
/// sequence `type` scopes the section to that type.
///
/// `span` is the span of the name as written, quotes included.
pub(crate) fn parse_route(working_set: &mut StateWorkingSet, span: Span) -> Vec<RoutePart> {
    let bytes = working_set.get_span_contents(span);
    let span = if matches!(bytes.first(), Some(b'"' | b'\'' | b'`')) && bytes.len() >= 2 {
        Span::new(span.start + 1, span.end - 1)
    } else {
        span
    };
    let mut reader = Reader::new(working_set, span);
    let mut route = vec![];
    loop {
        reader.skip_whitespace();
        let Some(byte) = reader.peek() else {
            break;
        };
        let start = reader.pos;
        if byte == b'<' {
            let end = reader.closing_or_report(start, ">");
            let inner_start = start + 1;
            let inner = Span::new(
                reader.base + inner_start,
                reader.base + end.saturating_sub(1).max(inner_start),
            );
            let mut inner_reader = Reader::new(reader.working_set, inner);
            inner_reader.skip_whitespace();
            match inner_reader.parse_element(Level::Nested) {
                Some(Element {
                    kind: ElementKind::Hole(hole),
                    ..
                }) if hole.name.is_some() => route.push(RoutePart::Hole(hole)),
                _ => {
                    let span = reader.span(start, end);
                    reader.working_set.error(ParseError::InvalidSequence(
                        "Expected `<name: TYPE>` in a route".into(),
                        span,
                        "not a named hole".into(),
                        None,
                    ));
                }
            }
            reader.pos = end;
            continue;
        }
        while reader
            .peek()
            .is_some_and(|byte| !byte.is_ascii_whitespace())
        {
            reader.pos += 1;
        }
        let word = reader.spanned(start, reader.pos);
        if word.item == "--" {
            route.push(RoutePart::Terminator(word.span));
        } else if word.item.starts_with(['-', '+', '/']) {
            route.push(RoutePart::Flag {
                flag: word,
                value: None,
            });
        } else if let Some(RoutePart::Flag {
            value: value @ None,
            ..
        }) = route.last_mut()
        {
            *value = Some(word);
        } else if route.is_empty()
            && let Some(id) = reader.working_set.find_type_alias(word.item.as_bytes())
            && reader.working_set.get_type_alias(id).sequence.is_some()
        {
            route.push(RoutePart::Type(Spanned {
                item: id,
                span: word.span,
            }));
        } else {
            route.push(RoutePart::Word(word));
        }
    }
    route
}

/// The names and type of the holes, flags and sources of one declaration (an `extern` body or a
/// `type`'s sequence), with the inline sequences of its holes, but not the `type`s it names.
#[derive(Default)]
struct Declaration<'e> {
    holes: Vec<&'e Hole>,
    flags: Vec<&'e FlagSpec>,
    sources: Vec<(&'e TableSource, Span)>,
    back_refs: Vec<&'e Spanned<String>>,
    remotes: Vec<&'e Spanned<String>>,
    sequences: Vec<&'e [Element]>,
}

impl<'e> Declaration<'e> {
    fn of(elements: &'e [Element]) -> Self {
        let mut declaration = Self::default();
        declaration.add_elements(elements);
        declaration
    }

    fn add_elements(&mut self, elements: &'e [Element]) {
        self.sequences.push(elements);
        for element in elements {
            match &element.kind {
                ElementKind::Hole(hole) => {
                    self.holes.push(hole);
                    self.add_type(&hole.ty);
                }
                ElementKind::Flag(flag) => {
                    self.flags.push(flag);
                    match &flag.value {
                        FlagValue::Switch => {}
                        FlagValue::Value(ty) | FlagValue::Variadic(ty) => self.add_type(ty),
                        FlagValue::Words(holes) => {
                            for hole in holes {
                                self.holes.push(hole);
                                self.add_type(&hole.ty);
                            }
                        }
                    }
                }
                ElementKind::Group(group) => self.add_sequence(&group.body),
                ElementKind::BackRef(name) => self.back_refs.push(name),
                ElementKind::Literal(_) | ElementKind::Terminator => {}
            }
        }
    }

    fn add_sequence(&mut self, sequence: &'e Sequence) {
        for branch in &sequence.branches {
            self.add_elements(&branch.elements);
        }
    }

    fn add_type(&mut self, ty: &'e TypeExpr) {
        match &ty.completion {
            Some(Completion::Table(source)) => self
                .sources
                .push((source, ty.completion_span.unwrap_or(ty.span))),
            Some(Completion::Delegation(Delegation::Remote {
                destination: Some(destination),
            })) => self.remotes.push(destination),
            _ => {}
        }
        match &ty.kind {
            TypeKind::List(inner) => self.add_type(inner),
            TypeKind::Record(fields) => {
                for field in fields {
                    self.add_type(&field.ty);
                }
            }
            TypeKind::Sequence(sequence) => self.add_sequence(sequence),
            TypeKind::Shape(_)
            | TypeKind::Builtin(_)
            | TypeKind::Alias(_)
            | TypeKind::Command(_) => {}
        }
    }

    fn hole(&self, key: &str) -> Option<&'e Hole> {
        self.holes
            .iter()
            .copied()
            .find(|hole| hole.join_key() == Some(key))
    }
}

/// The type a hole's value has, for comparing it with a column it joins: the element type of a
/// `list<T>`, the shape of an ordinary type, `string` for text.
fn hole_type(working_set: &StateWorkingSet, ty: &TypeExpr) -> Type {
    match &ty.kind {
        TypeKind::List(inner) => hole_type(working_set, inner),
        _ => word_shape(working_set, ty).to_type(),
    }
}

/// The names an `extern`'s ancestors and siblings give a provider's parameters: the flags and
/// holes of the parent commands of `route`.
fn ancestor_names(working_set: &StateWorkingSet, route: &[RoutePart]) -> Vec<String> {
    let words: Vec<&str> = route
        .iter()
        .map_while(|part| match part {
            RoutePart::Word(word) => Some(word.item.as_str()),
            _ => None,
        })
        .collect();
    let mut names = vec![];
    for len in 1..=words.len() {
        let name = words[..len].join(" ");
        let Some(decl_id) = working_set.find_decl(name.as_bytes()) else {
            continue;
        };
        let signature = working_set.get_decl(decl_id).signature();
        names.extend(signature.named.iter().map(|flag| flag.long.clone()));
        if let Some(meta) = &signature.extern_meta {
            let declaration = Declaration::of(&meta.body);
            names.extend(declaration.flags.iter().map(|flag| flag.name().to_string()));
            names.extend(
                declaration
                    .holes
                    .iter()
                    .filter_map(|hole| hole.join_key())
                    .map(str::to_string),
            );
        }
    }
    names
}

fn same_name(a: &str, b: &str) -> bool {
    a.len() == b.len()
        && a.bytes()
            .zip(b.bytes())
            .all(|(a, b)| a == b || (matches!(a, b'-' | b'_') && matches!(b, b'-' | b'_')))
}

/// Check one declaration as a whole: back-references and `(remote NAME)` name a hole, no two
/// `text` holes follow each other, a source's columns that join a hole agree with its type, and
/// (for an `extern`, given its `route`) every parameter of a provider is bound by a hole or flag
/// of the declaration or of its parent commands.
pub(crate) fn check_declaration(
    working_set: &mut StateWorkingSet,
    elements: &[Element],
    route: Option<&[RoutePart]>,
) {
    let declaration = Declaration::of(elements);
    let mut errors = vec![];
    for name in declaration.back_refs.iter().chain(&declaration.remotes) {
        let named = |hole: &&Hole| {
            hole.name
                .as_ref()
                .is_some_and(|hole| hole.item == name.item)
        };
        if !declaration.holes.iter().any(named) {
            errors.push(ParseError::InvalidSequence(
                format!("No hole named `{}`", name.item),
                name.span,
                "names no hole of this declaration".into(),
                Some("name a hole: `name: TYPE`".into()),
            ));
        }
    }

    for elements in &declaration.sequences {
        for pair in elements.windows(2) {
            let is_text = |element: &Element| {
                matches!(
                    &element.kind,
                    ElementKind::Hole(Hole {
                        ty: TypeExpr {
                            kind: TypeKind::Builtin(SequenceBuiltin::Text),
                            ..
                        },
                        ..
                    })
                )
            };
            if is_text(&pair[0]) && is_text(&pair[1]) {
                errors.push(ParseError::AdjacentText(pair[1].span));
            }
        }
    }

    for (source, span) in &declaration.sources {
        let Some(columns) = table_columns(working_set, &source.table) else {
            continue;
        };
        let offered = source.column.as_ref().map(|column| column.item.as_str());
        for (column, column_type) in &columns {
            if Some(column.as_str()) == offered {
                continue;
            }
            let Some(hole) = declaration.hole(column) else {
                continue;
            };
            let hole_ty = hole_type(working_set, &hole.ty);
            let agree = matches!(column_type, Type::Any)
                || matches!(hole_ty, Type::Any)
                || column_type.is_assignable_to(&hole_ty)
                || hole_ty.is_assignable_to(column_type);
            if !agree {
                errors.push(ParseError::JoinTypeMismatch {
                    source_name: source_name(working_set, source),
                    column: column.clone(),
                    column_type: column_type.to_string(),
                    hole_type: hole_ty.to_string(),
                    span: *span,
                    hole: hole.name.as_ref().map_or(hole.ty.span, |name| name.span),
                });
            }
        }
    }

    if let Some(route) = route {
        let mut bound: Vec<String> = ancestor_names(working_set, route);
        bound.extend(declaration.flags.iter().map(|flag| flag.name().to_string()));
        bound.extend(
            declaration
                .holes
                .iter()
                .filter_map(|hole| hole.join_key())
                .map(str::to_string),
        );
        for part in route {
            if let RoutePart::Hole(hole) = part
                && let Some(key) = hole.join_key()
            {
                bound.push(key.to_string());
            }
        }
        for (source, span) in &declaration.sources {
            let TableRef::Provider(decl_id) = source.table else {
                continue;
            };
            let decl = working_set.get_decl(decl_id);
            let signature = decl.signature();
            let parameters = signature
                .required_positional
                .iter()
                .chain(&signature.optional_positional)
                .chain(&signature.rest_positional)
                .map(|positional| positional.name.clone())
                .chain(
                    signature
                        .named
                        .iter()
                        .filter(|flag| flag.long != "help")
                        .map(|flag| flag.long.clone()),
                );
            for param in parameters {
                if !bound.iter().any(|name| same_name(name, &param)) {
                    errors.push(ParseError::UnboundProviderParameter {
                        provider: decl.name().to_string(),
                        param,
                        span: *span,
                    });
                }
            }
        }
    }

    for error in errors {
        working_set.error(error);
    }
}

/// Check that each flag of a section's route is declared on its parent: the `extern` named by
/// the route's words, or the sequence `type` the route starts with.
pub(crate) fn check_route_flags(working_set: &mut StateWorkingSet, route: &[RoutePart]) {
    let mut parent_words = vec![];
    let mut parent_type = None;
    let mut errors = vec![];
    for part in route {
        match part {
            RoutePart::Word(word) => parent_words.push(word.item.as_str()),
            RoutePart::Type(id) => parent_type = Some(id.item),
            RoutePart::Flag { flag, .. } => {
                let (parent, declared) = match parent_type {
                    Some(id) => {
                        let alias = working_set.get_type_alias(id);
                        let declared = alias.sequence.as_ref().is_some_and(|sequence| {
                            let mut found = false;
                            sequence.visit(&mut |element| {
                                if let ElementKind::Flag(spec) = &element.kind {
                                    found |= spec.spellings().contains(&flag.item);
                                }
                            });
                            found
                        });
                        (alias.name.clone(), Some(declared))
                    }
                    None => {
                        let parent = parent_words.join(" ");
                        let declared = working_set.find_decl(parent.as_bytes()).map(|decl_id| {
                            let signature = working_set.get_decl(decl_id).signature();
                            match &signature.extern_meta {
                                Some(meta) => meta.flag(&flag.item).is_some(),
                                None => signature.named.iter().any(|named| {
                                    flag.item.strip_prefix("--") == Some(named.long.as_str())
                                        || named.short.is_some_and(|short| {
                                            flag.item.strip_prefix('-')
                                                == Some(short.encode_utf8(&mut [0; 4]))
                                        })
                                }),
                            }
                        });
                        (parent, declared)
                    }
                };
                match declared {
                    Some(true) => {}
                    Some(false) => errors.push(ParseError::RouteFlagNotDeclared {
                        parent,
                        flag: flag.item.clone(),
                        span: flag.span,
                    }),
                    None => errors.push(ParseError::InvalidSequence(
                        format!("No extern `{parent}` declares this section's flag"),
                        flag.span,
                        format!("`{parent}` is not declared"),
                        Some(format!(
                            "declare `extern {parent} [ … ]` with the flag first"
                        )),
                    )),
                }
            }
            RoutePart::Hole(_) | RoutePart::Terminator(_) => {}
        }
    }
    for error in errors {
        working_set.error(error);
    }
}
