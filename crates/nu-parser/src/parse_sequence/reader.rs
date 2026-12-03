//! Reading sequences, flags and types.

use super::{Level, ends_word, is_commented_out_parameter, is_name_byte, is_separator};
use crate::parse_shape_specs::parse_shape_name;
use nu_protocol::{
    Branch, Element, ElementKind, FlagSpec, FlagValue, Group, Hole, ParseError, RecordField,
    Repeat, Sequence, SequenceBuiltin, Span, Spanned, SpellingPart, SyntaxShape, TypeExpr,
    TypeKind, engine::StateWorkingSet,
};

/// Reads the completion language from one span of the source.
pub(super) struct Reader<'a, 'b> {
    pub(super) working_set: &'a mut StateWorkingSet<'b>,
    pub(super) src: Vec<u8>,
    pub(super) base: usize,
    pub(super) pos: usize,
}

impl<'a, 'b> Reader<'a, 'b> {
    pub(super) fn new(working_set: &'a mut StateWorkingSet<'b>, span: Span) -> Self {
        let src = working_set.get_span_contents(span).to_vec();
        Self {
            working_set,
            src,
            base: span.start,
            pos: 0,
        }
    }

    pub(super) fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    pub(super) fn peek_at(&self, at: usize) -> Option<u8> {
        self.src.get(at).copied()
    }

    pub(super) fn rest(&self) -> &[u8] {
        &self.src[self.pos.min(self.src.len())..]
    }

    pub(super) fn span(&self, start: usize, end: usize) -> Span {
        Span::new(self.base + start, self.base + end)
    }

    pub(super) fn text(&self, start: usize, end: usize) -> String {
        String::from_utf8_lossy(&self.src[start..end]).into_owned()
    }

    pub(super) fn spanned(&self, start: usize, end: usize) -> Spanned<String> {
        Spanned {
            item: self.text(start, end),
            span: self.span(start, end),
        }
    }

    pub(super) fn invalid(
        &mut self,
        message: &str,
        label: &str,
        start: usize,
        end: usize,
        help: &str,
    ) {
        let help = (!help.is_empty()).then(|| help.to_string());
        let span = self.span(start, end.max(start));
        self.working_set.error(ParseError::InvalidSequence(
            message.into(),
            span,
            label.into(),
            help,
        ));
    }

    pub(super) fn skip_spaces(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t')) {
            self.pos += 1;
        }
    }

    pub(super) fn skip_whitespace(&mut self) {
        while self.peek().is_some_and(|byte| byte.is_ascii_whitespace()) {
            self.pos += 1;
        }
    }

    /// Skip whitespace, commas and comments, returning each comment with whether it stands on
    /// a line of its own.
    pub(super) fn skip_trivia(&mut self) -> Vec<(String, bool)> {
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
    pub(super) fn read_name(&mut self) -> (usize, usize) {
        let start = self.pos;
        while self.peek().is_some_and(is_name_byte) {
            self.pos += 1;
        }
        (start, self.pos)
    }

    /// The index just past the quote that closes the one at `open`.
    pub(super) fn quote_end(&self, open: usize) -> Option<usize> {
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
    pub(super) fn closing(&self, open: usize) -> Option<usize> {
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
    pub(super) fn closing_or_report(&mut self, open: usize, closer: &'static str) -> usize {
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

    /// The bracket that closes the one at `open`, as the end of what the brackets hold and the
    /// position just past the closer. Unclosed, as a line being written is, both are the end of
    /// the text, and that is reported.
    pub(super) fn bracket_bounds(&mut self, open: usize, closer: &'static str) -> (usize, usize) {
        match self.closing(open) {
            Some(end) => (end - 1, end),
            None => {
                let end = self.closing_or_report(open, closer);
                (end, end)
            }
        }
    }

    /// Read the quoted string at the current position, returning its text and the bounds of its
    /// contents. Double quotes take the usual escapes.
    pub(super) fn read_quoted(&mut self) -> Option<(String, usize, usize)> {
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
    pub(super) fn parse_sequence(&mut self, close: Option<u8>, level: Level) -> Sequence {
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

    pub(super) fn parse_branch(&mut self, close: Option<u8>, level: Level) -> Branch {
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

    pub(super) fn parse_element(&mut self, level: Level) -> Option<Element> {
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
    pub(super) fn parse_bracketed(&mut self) -> Sequence {
        let open = self.pos;
        self.pos += 1;
        let body = self.parse_sequence(Some(b']'), Level::Nested);
        self.expect_closer(open, b']');
        body
    }

    pub(super) fn expect_closer(&mut self, open: usize, closer: u8) {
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

    pub(super) fn parse_group(&mut self) -> ElementKind {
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
    pub(super) fn parse_quoted_element(&mut self) -> Option<ElementKind> {
        let start = self.pos;
        let (text, contents_start, contents_end) = self.read_quoted()?;
        if matches!(self.peek(), Some(b':' | b'*')) && text.starts_with(['-', '+', '/']) {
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

    pub(super) fn parse_rest_hole(&mut self, level: Level) -> Option<ElementKind> {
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
    pub(super) fn parse_annotation(&mut self) -> TypeExpr {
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
    pub(super) fn skip_default_value(&mut self) {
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
    pub(super) fn skip_word(&mut self) {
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
    pub(super) fn parse_named(&mut self, level: Level) -> ElementKind {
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
    pub(super) fn parse_flag(&mut self, quoted: Option<(usize, usize)>) -> Option<FlagSpec> {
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
        let (mut flag, untyped) = self.parse_spelling(spelling_start, spelling_end)?;
        flag.span = self.span(
            quoted.map_or(spelling_start, |(start, _)| start - 1),
            quoted.map_or(spelling_end, |(_, end)| end + 1),
        );
        // `"-c:<stream: string>"*`: markers after a quoted spelling.
        if quoted.is_some() && self.peek() == Some(b'*') {
            flag.repeatable = Some(self.span(self.pos, self.pos + 1));
            self.pos += 1;
        }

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

        // A hole without a type of its own is the value, typed after `:`.
        match (
            untyped.as_slice(),
            std::mem::replace(&mut flag.value, FlagValue::Switch),
        ) {
            ([], value) => flag.value = value,
            ([index], FlagValue::Value(ty)) => {
                if let Some(SpellingPart::Hole(hole)) = flag.spelling.get_mut(*index) {
                    hole.ty = ty;
                }
                flag.value = FlagValue::Glued { hole: *index };
            }
            ([_], _) => self.invalid(
                "A glued value needs a type",
                "this spelling's hole is the value",
                spelling_start,
                spelling_end,
                "give its type after the spelling, `-I<dir>: directory`, or give the hole a type \
                 of its own to read the value from the next word: `\"-c:<s: string>\": T`",
            ),
            (_, _) => self.invalid(
                "Several holes without a type in one spelling",
                "only one can be the value",
                spelling_start,
                spelling_end,
                "type the others where they are written: `<name: TYPE>`",
            ),
        }
        Some(flag)
    }

    /// Read the parts and markers of a flag spelling between `start` and `end`, with the
    /// indices of the holes written without a type.
    pub(super) fn parse_spelling(
        &mut self,
        start: usize,
        end: usize,
    ) -> Option<(FlagSpec, Vec<usize>)> {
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
        let mut untyped = vec![];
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
                    let after_leader = text == b"--" && flag.spelling.is_empty();
                    flush(self, &mut flag, &mut text, text_start, at);
                    let marker = &self.src[at + 1..close];
                    let span = self.span(at, close + 1);
                    if marker == b"no-" && after_leader {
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
                    let Some(close) = self.closing(at).filter(|close| *close <= end) else {
                        self.invalid("Unclosed `<` in a flag spelling", "", at, end, "");
                        return None;
                    };
                    flush(self, &mut flag, &mut text, text_start, at);
                    let (hole, typed) = self.parse_spelling_hole(at, close)?;
                    if !typed {
                        untyped.push(flag.spelling.len());
                    }
                    flag.spelling.push(SpellingPart::Hole(hole));
                    at = close;
                    text_start = at;
                }
                b'(' => {
                    let Some(close) = close(b'(', b')') else {
                        self.invalid("Unclosed `(` in a flag spelling", "", at, end, "");
                        return None;
                    };
                    flush(self, &mut flag, &mut text, text_start, at);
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
                    flush(self, &mut flag, &mut text, text_start, at);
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
        Some((flag, untyped))
    }

    /// The hole `<name>` or `<name: TYPE>` between `open` and `end` (just past the `>`) in a
    /// spelling, and whether it has a type of its own.
    fn parse_spelling_hole(&mut self, open: usize, end: usize) -> Option<(Hole, bool)> {
        let resume = self.pos;
        self.pos = open + 1;
        let (name_start, name_end) = self.read_name();
        let name = self.spanned(name_start, name_end);
        self.skip_spaces();
        let ty = if self.peek() == Some(b':') {
            self.pos += 1;
            self.skip_whitespace();
            Some(self.parse_type_expr())
        } else {
            None
        };
        self.skip_whitespace();
        let well_formed = name_start < name_end && self.pos + 1 == end;
        self.pos = resume;
        if !well_formed {
            self.invalid(
                "Expected `<name>` or `<name: TYPE>` in a flag spelling",
                "",
                open,
                end,
                "a glued value is written like a man page: `-I<dir>: directory`",
            );
            return None;
        }
        let typed = ty.is_some();
        let ty = ty.unwrap_or_else(|| TypeExpr {
            kind: TypeKind::Shape(SyntaxShape::Any),
            span: self.span(name_end, name_end),
            completion: None,
            completion_span: None,
        });
        let hole = Hole {
            name: Some(name),
            optional: false,
            rest: false,
            ty,
        };
        Some((hole, typed))
    }

    /// Whether the `[ … ]` at `open` is a flag's fixed run of words: named holes separated by
    /// commas, as in a signature (`--arg: [name: string, value: string]`). Any other bracketed
    /// value is a sequence read inside one word.
    pub(super) fn is_word_list(&self, open: usize) -> bool {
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
    pub(super) fn parse_word_list(&mut self) -> FlagValue {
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
    pub(super) fn parse_type_expr(&mut self) -> TypeExpr {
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

    pub(super) fn resolve_type_name(&mut self, start: usize, end: usize) -> TypeKind {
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
    pub(super) fn parse_generic(&mut self, name_start: usize, name_end: usize) -> TypeKind {
        let open = self.pos;
        let (inner_end, end) = self.bracket_bounds(open, ">");
        match &self.src[name_start..name_end] {
            b"list" => {
                self.pos = open + 1;
                self.skip_whitespace();
                let inner = self
                    .parse_command_name(inner_end)
                    .unwrap_or_else(|| self.parse_type_expr());
                self.finish_generic(inner_end, end);
                TypeKind::List(Box::new(inner))
            }
            b"record" => {
                self.pos = open + 1;
                let mut fields = vec![];
                loop {
                    self.skip_trivia();
                    if self.pos >= inner_end {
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

    /// Step past the `>` of a generic type whose contents end at `inner_end` and which ends at
    /// `end`, reporting anything left before it.
    pub(super) fn finish_generic(&mut self, inner_end: usize, end: usize) {
        self.skip_whitespace();
        if self.pos < inner_end {
            let span = self.span(self.pos, inner_end);
            self.working_set.error(ParseError::ExtraTokens(span));
        }
        self.pos = end;
    }

    /// The name of an extern inside `list<…>` (`list<ld>`): a name that is no type but a
    /// command, alone up to `inner_end`, where the `>` is.
    pub(super) fn parse_command_name(&mut self, inner_end: usize) -> Option<TypeExpr> {
        let start = self.pos;
        let (name_start, name_end) = self.read_name();
        let name = &self.src[name_start..name_end];
        let alone = (self.src.get(name_end..inner_end))
            .is_some_and(|rest| rest.iter().all(u8::is_ascii_whitespace));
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
}
