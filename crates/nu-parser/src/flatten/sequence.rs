//! Flattening the completion language: an `extern`'s name and body, and the right-hand side of a
//! `type`, cut into the parts they are written with.
//!
//! The parts reuse the existing shapes, so no theme needs new keys:
//!
//! | Part | Shape |
//! |---|---|
//! | a literal `"@"`, a route's words, a section's flag value, a column, a fixed `(k: v)` | [`String`](FlatShape::String) |
//! | a flag's spelling (with its quotes) and short form, a route's flags, `--` | [`Flag`](FlatShape::Flag) |
//! | `\|` between alternatives | [`Pipe`](FlatShape::Pipe) |
//! | `?`, `*`, `+` after a group, `[no-]`, `[=]`, a flag's `*`, the `@` of a source | [`Operator`](FlatShape::Operator) |
//! | `$name`, the text an earlier hole matched | [`Literal`](FlatShape::Literal) |
//! | a provider `@name` | [`InternalCall`](FlatShape::InternalCall) |
//! | a `const` table `@$table` | [`Variable`](FlatShape::Variable) |
//! | a builtin source `@hosts`, a source form `@(command …)` | [`Keyword`](FlatShape::Keyword) |
//! | the words of `@[a b]` | [`String`](FlatShape::String), its brackets [`List`](FlatShape::List) |
//! | everything else: brackets, names, colons, types, `list<…>` | [`Signature`](FlatShape::Signature) |
//!
//! The signature parts are left as they were: the line editor cuts a signature into names,
//! types and operators on its own.

use super::FlatShape;
use nu_protocol::{
    Completion, Element, ElementKind, ExternDecl, FlagSpec, FlagValue, GlobalFlags, Hole,
    RoutePart, Sequence, Span, SpellingPart, SyntaxShape, TableRef, engine::StateWorkingSet,
};

/// The parts of an `extern`'s body, the signature at `span`, sorted and covering all of it.
pub(super) fn extern_body(
    working_set: &StateWorkingSet,
    decl: &ExternDecl,
    span: Span,
) -> Vec<(Span, FlatShape)> {
    let mut parts = Parts::new(working_set);
    if let Some(reading) = decl.readings.first() {
        for element in &reading.elements {
            parts.element(element);
        }
    }
    parts.covering(span, FlatShape::Signature)
}

/// The parts of the right-hand side of a `type`, at `span`, sorted and covering all of it.
pub(super) fn type_definition(
    working_set: &StateWorkingSet,
    shape: &SyntaxShape,
    span: Span,
) -> Vec<(Span, FlatShape)> {
    let mut parts = Parts::new(working_set);
    parts.shape(shape);
    parts.covering(span, FlatShape::Signature)
}

/// The parts of an `extern`'s name, the string at `span`, read as a route: its words, the
/// parent's flags and their values, holes and `--`.
pub(super) fn route(
    working_set: &StateWorkingSet,
    decl: &ExternDecl,
    span: Span,
) -> Vec<(Span, FlatShape)> {
    let mut parts = Parts::new(working_set);
    for part in &decl.route {
        match part {
            RoutePart::Word(_) => {}
            RoutePart::Type(name) => parts.push(name.span, FlatShape::Signature),
            RoutePart::Flag { flag, value } => {
                parts.push(flag.span, FlatShape::Flag);
                if let Some(value) = value {
                    parts.push(value.span, FlatShape::String);
                }
            }
            RoutePart::Hole(hole) => {
                // `<name: TYPE>`: a hole written like one of the body's.
                let Some(name) = &hole.name else { continue };
                let open = parts.before(name.span.start, b'<');
                let close = parts.after(hole_end(hole), b'>');
                let mut inner = Parts::new(working_set);
                inner.hole(hole);
                let region = Span::new(
                    open.unwrap_or(name.span.start),
                    close.unwrap_or(hole_end(hole)),
                );
                for piece in inner.covering(region, FlatShape::Signature) {
                    parts.push(piece.0, piece.1);
                }
            }
            RoutePart::Terminator(span) => parts.push(*span, FlatShape::Flag),
        }
    }
    parts.covering(span, FlatShape::String)
}

/// Whether the string at `span` is the name `decl`'s route was read from.
pub(super) fn is_route_of(decl: &ExternDecl, span: Span) -> bool {
    decl.route.first().is_some_and(|part| {
        let start = match part {
            RoutePart::Word(word) => word.span.start,
            RoutePart::Type(name) => name.span.start,
            RoutePart::Flag { flag, .. } => flag.span.start,
            RoutePart::Hole(hole) => hole.shape_span.start,
            RoutePart::Terminator(span) => span.start,
        };
        span.start <= start && start < span.end
    })
}

/// Recolor the flattened arguments of an extern's attributes: the flags `@at-most-one`,
/// `@requires`, `@last-wins`, and `@global [...]` name are flags, and the provider `@expand`
/// names is a call.
pub(super) fn attributes(decl: &ExternDecl, flattened: &mut [(Span, FlatShape)]) {
    let reading = decl.readings.first();
    let names_flag = |span: Span| {
        reading.is_some_and(|reading| {
            reading.rules.iter().any(|rule| {
                rule.span
                    .is_some_and(|rule_span| rule_span.contains_span(span))
            }) || reading.last_wins.iter().any(|flag| flag.span == span)
        }) || matches!(
            &decl.global,
            GlobalFlags::Flags(flags) if flags.iter().any(|flag| flag.span == span)
        )
    };
    for (span, shape) in flattened {
        match shape {
            FlatShape::String if names_flag(*span) => *shape = FlatShape::Flag,
            FlatShape::String if decl.expand.as_ref().is_some_and(|e| e.span == *span) => {
                if let Some(expand) = &decl.expand {
                    *shape = FlatShape::InternalCall(expand.item);
                }
            }
            _ => {}
        }
    }
}

/// Where a hole's written text ends: past its type and source.
fn hole_end(hole: &Hole) -> usize {
    let ends = [
        hole.name.as_ref().map(|name| name.span.end),
        Some(hole.shape_span.end),
        hole.shape.completion().map(|c| c.span.end),
    ];
    ends.into_iter()
        .flatten()
        .max()
        .unwrap_or(hole.shape_span.end)
}

/// The parts found so far, in any order.
struct Parts<'a> {
    working_set: &'a StateWorkingSet<'a>,
    found: Vec<(Span, FlatShape)>,
}

impl<'a> Parts<'a> {
    fn new(working_set: &'a StateWorkingSet<'a>) -> Self {
        Self {
            working_set,
            found: Vec::new(),
        }
    }

    fn push(&mut self, span: Span, shape: FlatShape) {
        if span.start < span.end {
            self.found.push((span, shape));
        }
    }

    /// The parts sorted, with what lies between them inside `span` given `fill`. A part that
    /// overlaps one before it, or lies outside `span`, is dropped.
    fn covering(mut self, span: Span, fill: FlatShape) -> Vec<(Span, FlatShape)> {
        self.found.sort_by_key(|(span, _)| (span.start, span.end));
        let mut out = Vec::with_capacity(self.found.len() * 2 + 1);
        let mut at = span.start;
        for (part, shape) in self.found {
            if part.start < at || part.end > span.end {
                continue;
            }
            if part.start > at {
                out.push((Span::new(at, part.start), fill.clone()));
            }
            out.push((part, shape));
            at = part.end;
        }
        if at < span.end {
            out.push((Span::new(at, span.end), fill));
        }
        out
    }

    /// The source text of `span`.
    fn text(&self, span: Span) -> &[u8] {
        self.working_set.get_span_contents(span)
    }

    /// Where the last `byte` before `at` is, looking back over whitespace only.
    fn before(&self, at: usize, byte: u8) -> Option<usize> {
        let mut start = at;
        while start > 0 {
            let found = self.text(Span::new(start - 1, start)).first().copied()?;
            if found == byte {
                return Some(start - 1);
            }
            if !found.is_ascii_whitespace() {
                return None;
            }
            start -= 1;
        }
        None
    }

    /// Just past the first `byte` from `at` on, looking over whitespace only.
    fn after(&self, at: usize, byte: u8) -> Option<usize> {
        let mut end = at;
        loop {
            let found = self.text(Span::new(end, end + 1)).first().copied()?;
            if found == byte {
                return Some(end + 1);
            }
            if !found.is_ascii_whitespace() {
                return None;
            }
            end += 1;
        }
    }

    fn sequence(&mut self, sequence: &Sequence) {
        for (index, branch) in sequence.branches.iter().enumerate() {
            if let Some(previous) = index.checked_sub(1).map(|i| &sequence.branches[i]) {
                self.separator(previous.span.end, branch.span.start);
            }
            for element in &branch.elements {
                self.element(element);
            }
        }
    }

    /// The `|` written between two alternatives.
    fn separator(&mut self, from: usize, to: usize) {
        if from >= to {
            return;
        }
        let between = Span::new(from, to);
        if let Some(offset) = self.text(between).iter().position(|byte| *byte == b'|') {
            self.push(Span::new(from + offset, from + offset + 1), FlatShape::Pipe);
        }
    }

    fn element(&mut self, element: &Element) {
        match &element.kind {
            ElementKind::Literal(_) => self.push(element.span, FlatShape::String),
            ElementKind::Hole(hole) => self.hole(hole),
            ElementKind::Flag(flag) => self.flag(flag),
            ElementKind::Group(group) => {
                self.sequence(&group.body);
                if let Some(repeat) = group.repeat_span {
                    self.push(repeat, FlatShape::Operator);
                }
            }
            ElementKind::BackRef(_) => self.push(element.span, FlatShape::Literal),
            ElementKind::Terminator => self.push(element.span, FlatShape::Flag),
        }
    }

    fn hole(&mut self, hole: &Hole) {
        self.shape(&hole.shape);
    }

    fn flag(&mut self, flag: &FlagSpec) {
        // The quotes of a quoted spelling (`"-c:<stream: string>"`) are the flag's.
        let text = self.text(flag.span);
        if text.len() >= 2 && matches!(text[0], b'"' | b'\'') && text.last() == Some(&text[0]) {
            let (open, close) = (flag.span.start, flag.span.end - 1);
            self.push(Span::new(open, open + 1), FlatShape::Flag);
            self.push(Span::new(close, close + 1), FlatShape::Flag);
        }
        for part in &flag.spelling {
            match part {
                SpellingPart::Text(text) => self.push(text.span, FlatShape::Flag),
                SpellingPart::Hole(hole) => self.hole(hole),
            }
        }
        let markers = [flag.negatable, flag.optional_attached, flag.repeatable];
        for marker in markers.into_iter().flatten() {
            self.push(marker, FlatShape::Operator);
        }
        if let Some(short) = &flag.short {
            // The letter, with the dash before it.
            let dash = short.span.start.saturating_sub(1);
            self.push(Span::new(dash, short.span.end), FlatShape::Flag);
        }
        match &flag.value {
            FlagValue::Switch | FlagValue::Glued { .. } => {}
            FlagValue::Value(shape) | FlagValue::Variadic(shape) => self.shape(&shape.item),
            FlagValue::Words(holes) => {
                for hole in holes {
                    self.hole(hole);
                }
            }
        }
    }

    fn shape(&mut self, shape: &SyntaxShape) {
        match shape {
            SyntaxShape::Sequence(sequence) => self.sequence(sequence),
            SyntaxShape::List(inner) | SyntaxShape::Keyword(_, inner) => self.shape(inner),
            SyntaxShape::Record(fields) | SyntaxShape::Table(fields) => {
                for (_, field_shape) in fields.iter() {
                    self.shape(field_shape);
                }
            }
            SyntaxShape::OneOf(shapes) | SyntaxShape::Closure(Some(shapes)) => {
                for inner in shapes {
                    self.shape(inner);
                }
            }
            SyntaxShape::WithCompletion(inner, completion) => {
                self.shape(inner);
                self.source(&completion.item, completion.span);
            }
            _ => {}
        }
    }

    /// `@source`, written at `span` from its `@`.
    fn source(&mut self, completion: &Completion, span: Span) {
        if span.is_empty() {
            return;
        }
        let at = Span::new(span.start, span.start + 1);
        self.push(at, FlatShape::Operator);
        let rest = Span::new(at.end, span.end);
        match completion {
            Completion::Table(table) => {
                let shape = match &table.table {
                    TableRef::Provider(decl_id) => FlatShape::InternalCall(*decl_id),
                    TableRef::Const(_) => self
                        .working_set
                        .find_variable(self.text(table.table_span))
                        .map_or(FlatShape::String, FlatShape::Variable),
                    TableRef::Builtin(_) => FlatShape::Keyword,
                };
                self.push(table.table_span, shape);
                if let Some(column) = &table.column {
                    self.push(column.span, FlatShape::String);
                }
                for fixed in &table.fixed {
                    self.push(fixed.column.span, FlatShape::String);
                    self.push(fixed.value.span, FlatShape::String);
                }
            }
            Completion::Command(decl_id) => self.push(rest, FlatShape::InternalCall(*decl_id)),
            Completion::List(_) => self.words(rest),
            Completion::Builtin(_) => self.push(rest, FlatShape::Keyword),
            Completion::Delegation(_) | Completion::Ledger(_) => {
                if self.text(rest).first() == Some(&b'(') {
                    self.form(rest);
                } else {
                    self.push(rest, FlatShape::Keyword);
                }
            }
        }
    }

    /// `[a b "c d"]`: its words, and its brackets as a list's.
    fn words(&mut self, span: Span) {
        let text = self.text(span).to_vec();
        let mut at = 0;
        while at < text.len() {
            let start = at;
            match text[at] {
                b'[' | b']' => {
                    at += 1;
                    self.push(
                        Span::new(span.start + start, span.start + at),
                        FlatShape::List,
                    );
                }
                byte if byte.is_ascii_whitespace() || byte == b',' => at += 1,
                _ => {
                    at = word_end(&text, at);
                    self.push(
                        Span::new(span.start + start, span.start + at),
                        FlatShape::String,
                    );
                }
            }
        }
    }

    /// `(command --until [";"] --repeat)`, `(labels NAME --declare)`: its name is a keyword,
    /// then flags and their values.
    fn form(&mut self, span: Span) {
        let text = self.text(span).to_vec();
        let mut at = 0;
        let mut named = false;
        while at < text.len() {
            let start = at;
            match text[at] {
                b'(' | b')' => at += 1,
                b'[' => {
                    // The list ends at the first `]` outside its quoted words: `["]"]`.
                    let mut close = at + 1;
                    while close < text.len() && text[close] != b']' {
                        close = match text[close] {
                            byte if byte.is_ascii_whitespace() || byte == b',' => close + 1,
                            _ => word_end(&text, close),
                        };
                    }
                    let close = (close + 1).min(text.len());
                    self.words(Span::new(span.start + at, span.start + close));
                    at = close;
                }
                byte if byte.is_ascii_whitespace() => at += 1,
                byte => {
                    at = word_end(&text, at);
                    let shape = match () {
                        _ if !named => FlatShape::Keyword,
                        _ if byte == b'-' => FlatShape::Flag,
                        _ => FlatShape::String,
                    };
                    named = true;
                    self.push(Span::new(span.start + start, span.start + at), shape);
                }
            }
        }
    }
}

/// Where the word starting at `at` in `text` ends: at a space or a bracket, or past the quote
/// that closes it.
fn word_end(text: &[u8], at: usize) -> usize {
    match text[at] {
        quote @ (b'"' | b'\'' | b'`') => {
            let mut end = at + 1;
            while end < text.len() && text[end] != quote {
                end += if quote == b'"' && text[end] == b'\\' {
                    2
                } else {
                    1
                };
            }
            (end + 1).min(text.len())
        }
        _ => {
            let mut end = at;
            while end < text.len()
                && !text[end].is_ascii_whitespace()
                && !matches!(text[end], b'[' | b']' | b'(' | b')' | b',')
            {
                end += 1;
            }
            end.max(at + 1)
        }
    }
}
