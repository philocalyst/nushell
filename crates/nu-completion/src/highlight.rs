//! Highlighting the words of a command line through the externs that declare them.
//!
//! A call of a command whose family is declared in the completion language is routed as
//! completion routes it, and each word is cut by what reads it: an option's spelling, the
//! literals, holes and flags of the sequence its value or the rest of the line is, the brackets a
//! sequence writes (`#{…}`, find's `( … )`), and the commands a call runs (`sudo find`, `-exec rm
//! {} +`), which are highlighted the same way in turn.
//!
//! The pass is syntax only: it asks the catalog for nothing but families, so no provider and no
//! other code of the user's runs, and it gives up at a deadline (see [`BUDGET`]), leaving the
//! call as it would be without it. Text nothing declares, and words past what parses while a
//! line is typed, get no highlight.

use crate::{
    earley::{
        Derivation, Granularity, Input, Lexeme, Read, SeqGrammar, SeqId, closing_bracket,
        opening_bracket,
    },
    router::{
        Admission, Atom, Catalog, Found, Inherited, MAX_DEPTH, Route, Routed, World, route,
        ruled_out, sub_range,
    },
    scan::{Event, Kind},
    spec::{Domain, Spec},
    values::Call,
};
use nu_utils::time::Instant;
use std::{ops::Range, time::Duration};

/// How long highlighting one call may take before it gives up.
pub const BUDGET: Duration = Duration::from_millis(5);

/// What a piece of a command line is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Role {
    /// The name of a command another runs (`find` of `sudo find`, `rm` of `-exec rm`).
    Command,
    /// A word of a command's route (`switch` of `git switch`).
    Subcommand,
    /// An option's or a sequence flag's spelling, glued spellings included (`-Wl,`, `-c:`).
    Flag,
    /// A literal word or keyword of a sequence (`-o`, `if=`).
    Keyword,
    /// A literal of punctuation (`@`, `:`, `#{`, `,`, `!`), an option's `=`, `--`, and the words
    /// that end a command (`;`, `+`).
    Operator,
    /// A value of a hole or an option, by its type.
    Value(Value),
}

/// The type of a [`Role::Value`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Value {
    /// A named value, or one offered from a source (`user`, `host`, a tmux variable).
    String,
    Int,
    Bool,
    Path,
    Directory,
}

/// A piece of a command line and what it is, by its span in the line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Highlight {
    pub span: Range<usize>,
    pub role: Role,
}

/// The highlights of a call: pieces in order, not overlapping, and the brackets that pair.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Highlights {
    pub spans: Vec<Highlight>,
    /// The position in the line of each bracket that opens, with the one that closes it.
    pub brackets: Vec<(usize, usize)>,
}

/// Highlight the call of `atoms` (its head first) by the families `catalog` declares, unless
/// that takes past `deadline`. The head itself is left to the caller; `None` when the call's
/// command is not declared or time ran out.
pub fn highlight(
    catalog: &dyn Catalog,
    atoms: &[Atom<'_>],
    deadline: Instant,
) -> Option<Highlights> {
    let mut painter = Painter {
        catalog: Families(catalog),
        deadline,
        spans: Vec::new(),
        brackets: Vec::new(),
        late: false,
    };
    let known = painter.call(atoms, 0);
    if !known || painter.late || Instant::now() >= deadline {
        return None;
    }
    Some(painter.finish())
}

/// A catalog's families and nothing else: what highlighting may ask, so that it never runs a
/// provider or looks at what one gave.
#[derive(Clone, Copy)]
struct Families<'c>(&'c dyn Catalog);

impl Catalog for Families<'_> {
    fn family(&self, head: &str) -> Vec<&Spec> {
        self.0.family(head)
    }
    fn relation(&self, _: &World, _: &str) -> Found<'_> {
        Found::Missing
    }
    fn world(&self, _: &str) -> Admission {
        Admission::Unresolved
    }
}

struct Painter<'c> {
    catalog: Families<'c>,
    deadline: Instant,
    /// In the order painted: of two that overlap, the first painted stays.
    spans: Vec<Highlight>,
    brackets: Vec<(usize, usize)>,
    /// Time ran out.
    late: bool,
}

impl Painter<'_> {
    fn paint(&mut self, span: Range<usize>, role: Role) {
        if span.start < span.end {
            self.spans.push(Highlight { span, role });
        }
    }

    fn finish(mut self) -> Highlights {
        let mut order: Vec<usize> = (0..self.spans.len()).collect();
        order.sort_by_key(|&i| (self.spans[i].span.start, i));
        let mut spans: Vec<Highlight> = Vec::with_capacity(order.len());
        for i in order {
            let span = &self.spans[i];
            if spans
                .last()
                .is_none_or(|last| last.span.end <= span.span.start)
            {
                spans.push(span.clone());
            }
        }
        self.brackets.sort_unstable();
        self.brackets.dedup();
        Highlights {
            spans,
            brackets: self.brackets,
        }
    }

    fn out_of_time(&mut self) -> bool {
        self.late |= Instant::now() >= self.deadline;
        self.late
    }

    /// Paint the call of `atoms`, whose head is a command another runs from `depth` 1 on.
    /// Whether its command is declared.
    fn call(&mut self, atoms: &[Atom<'_>], depth: usize) -> bool {
        let Some(head) = atoms.first() else {
            return false;
        };
        if depth > 0 {
            self.paint(word_span(head), Role::Command);
        }
        if depth >= MAX_DEPTH || self.out_of_time() {
            return false;
        }
        // The call is routed as if a word were being written after its last.
        let end = atoms.last().map_or(0, |a| a.span.end);
        let mut line: Vec<Atom<'_>> = atoms.to_vec();
        line.push(Atom::bare("", end..end));
        let hole = atoms.len();
        let words: Vec<Option<&str>> = line.iter().map(|a| a.text).collect();
        let spreads: Vec<bool> = line.iter().map(|a| a.spread).collect();
        let catalog = self.catalog;
        match route(&catalog, &words, &spreads, 0, hole, false) {
            Routed::Unknown => false,
            // `tmux neww ; splitw`: the calls before the last `;` and the one after it.
            Routed::Again { sub_start, end } => {
                self.call(&atoms[..end], depth);
                self.paint(word_span(&atoms[end]), Role::Operator);
                let again: Vec<Atom<'_>> = (atoms[..sub_start].iter())
                    .chain(&atoms[end + 1..])
                    .cloned()
                    .collect();
                if again.len() > sub_start {
                    self.call(&again, depth);
                }
                true
            }
            // Only a provider says what an unknown subcommand stands for.
            Routed::Expanded { .. } => true,
            Routed::Call(route) => {
                self.route(&route, &line, &words, hole, depth);
                true
            }
        }
    }

    fn route(
        &mut self,
        route: &Route<'_, '_>,
        atoms: &[Atom<'_>],
        words: &[Option<&str>],
        hole: usize,
        depth: usize,
    ) {
        for &at in &route.route_words {
            self.paint(word_span(&atoms[at]), Role::Subcommand);
        }
        for (spec, scan, range) in &route.leading {
            let events = (scan.events.iter()).filter(|ev| range.contains(&ev.atom));
            self.events(spec, events.cloned().collect(), atoms, hole, depth);
        }
        // The first reading the line does not rule out, by what is written alone.
        let fits = |_: &str, _: &str| true;
        let alive = route.readings.iter().find(|reading| {
            let call = Call {
                spec: &reading.spec,
                atoms,
                words,
                scan: &reading.scan,
                hole,
                fits: &fits,
                inherited: Inherited::default(),
                depth,
            };
            ruled_out(&call, &self.catalog).is_none()
        });
        if let Some(reading) = alive.or(route.readings.first()) {
            let events = reading.scan.events.clone();
            self.events(&reading.spec, events, atoms, hole, depth);
        }
    }

    /// Paint what the scan of `spec` says of the words before `hole`.
    fn events(
        &mut self,
        spec: &Spec,
        events: Vec<Event>,
        atoms: &[Atom<'_>],
        hole: usize,
        depth: usize,
    ) {
        let events: Vec<_> = events.into_iter().filter(|ev| ev.atom < hole).collect();
        let mut i = 0;
        while i < events.len() {
            let ev = &events[i];
            let atom = &atoms[ev.atom];
            match ev.kind {
                Kind::Option { .. } => self.paint(sub_range(atom, ev.sub.clone()), Role::Flag),
                Kind::Attached { slot } => {
                    // `--name=value`: its `=`.
                    if let Some(text) = atom.text
                        && ev.sub.start > 0
                        && text.get(ev.sub.start - 1..ev.sub.start) == Some("=")
                    {
                        let eq = ev.sub.start - 1..ev.sub.start;
                        self.paint(sub_range(atom, eq), Role::Operator);
                    }
                    match spec.slots()[slot].glued {
                        Some(rule) => self.chars(spec.sequences(), rule, atom, 0, depth, true),
                        None => self.value(spec, slot, atom, ev.sub.clone(), depth),
                    }
                }
                Kind::Operand { slot }
                    if let Some(Domain::Sequence {
                        id,
                        granularity: Granularity::Words,
                    }) = spec.domain(slot) =>
                {
                    let run = run_of(&events[i..], Kind::Operand { slot });
                    self.words(spec.sequences(), *id, atoms, &run, depth);
                    i += run.len();
                    continue;
                }
                Kind::Operand { slot } | Kind::Positional { slot: Some(slot) } => {
                    let whole = 0..atom.text.map_or(0, str::len);
                    self.value(spec, slot, atom, whole, depth);
                }
                Kind::Tail { slot } => {
                    let run = run_of(&events[i..], Kind::Tail { slot });
                    match spec.domain(slot) {
                        Some(Domain::Command { .. }) => {
                            let tail: Vec<Atom<'_>> =
                                run.iter().map(|&a| atoms[a].clone()).collect();
                            self.call(&tail, depth + 1);
                        }
                        Some(Domain::Sequence { id, .. }) => {
                            self.words(spec.sequences(), *id, atoms, &run, depth);
                        }
                        Some(Domain::Script { .. }) => {
                            self.paint(word_span(atom), Role::Command);
                        }
                        _ => {
                            for &a in &run {
                                let whole = 0..atoms[a].text.map_or(0, str::len);
                                self.value(spec, slot, &atoms[a], whole, depth);
                            }
                        }
                    }
                    i += run.len();
                    continue;
                }
                Kind::Body { slot } => {
                    let run = run_of(&events[i..], Kind::Body { slot });
                    let body: Vec<Atom<'_>> = run.iter().map(|&a| atoms[a].clone()).collect();
                    self.call(&body, depth + 1);
                    i += run.len();
                    continue;
                }
                Kind::Ends { .. } | Kind::Terminator => {
                    self.paint(word_span(atom), Role::Operator);
                }
                Kind::Positional { slot: None }
                | Kind::Name
                | Kind::Unknown
                | Kind::Spread
                | Kind::Unproved => {}
            }
            i += 1;
        }
    }

    /// Paint `range` of `atom`, a value of `slot`, by the slot's domain.
    fn value(
        &mut self,
        spec: &Spec,
        slot: usize,
        atom: &Atom<'_>,
        range: Range<usize>,
        depth: usize,
    ) {
        let Some(domain) = spec.domain(slot) else {
            return;
        };
        match domain {
            Domain::Sequence {
                id,
                granularity: Granularity::Chars,
            } => self.chars(spec.sequences(), *id, atom, range.start, depth, false),
            Domain::ArgvOf { command, split } => self.argv(command, split, atom, range, depth),
            Domain::Command { .. } => self.paint(sub_range(atom, range), Role::Command),
            other => {
                if let Some(value) = value_of(other) {
                    self.paint(sub_range(atom, range), Role::Value(value));
                }
            }
        }
    }

    /// `-Wl,-rpath,/x`: the word, split at `split`, is a command line of `command`.
    fn argv(
        &mut self,
        command: &str,
        split: &str,
        atom: &Atom<'_>,
        range: Range<usize>,
        depth: usize,
    ) {
        let Some(text) = atom.text.and_then(|t| t.get(range.clone())) else {
            return;
        };
        let at = |r: Range<usize>| sub_range(atom, range.start + r.start..range.start + r.end);
        let mut line = vec![Atom::bare(command, 0..0)];
        let mut start = 0;
        for (i, _) in text.match_indices(split).chain([(text.len(), "")]) {
            let span = at(start..i);
            line.push(Atom::bare(&text[start..i], span));
            if i < text.len() {
                self.paint(at(i..i + split.len()), Role::Operator);
            }
            start = i + split.len();
        }
        self.call(&line, depth + 1);
    }

    /// Paint the characters of `atom` from `offset` as rule `rule` reads them. A glued spelling
    /// (`-c:v`) begins with a flag's.
    fn chars(
        &mut self,
        grammar: &SeqGrammar,
        rule: SeqId,
        atom: &Atom<'_>,
        offset: usize,
        depth: usize,
        glued: bool,
    ) {
        let Some(text) = atom.text.and_then(|t| t.get(offset..)) else {
            return;
        };
        let Some(derivation) = self.derive(grammar, rule, Input::Chars(text)) else {
            return;
        };
        let at = |r: Range<usize>| sub_range(atom, offset + r.start..offset + r.end);
        for (i, piece) in derivation.pieces.iter().enumerate() {
            let span = piece.range.clone();
            match piece.read {
                Read::Literal if glued && i == 0 && span.start == 0 => {
                    self.paint(at(span), Role::Flag)
                }
                Read::Literal => self.paint(at(span.clone()), literal_role(&text[span])),
                Read::Flag(_) => self.paint(at(span), Role::Flag),
                Read::BackRef => self.paint(at(span), Role::Operator),
                Read::Hole(id) => {
                    let hole = grammar.hole(id);
                    match &hole.domain {
                        Some(Domain::ArgvOf { command, split }) => self.argv(
                            command,
                            split,
                            atom,
                            offset + span.start..offset + span.end,
                            depth,
                        ),
                        Some(Domain::Command { .. }) => self.paint(at(span), Role::Command),
                        _ => {
                            if let Some(value) = hole_value(hole) {
                                self.paint(at(span), Role::Value(value));
                            }
                        }
                    }
                }
                Read::Space | Read::Text | Read::Quoted => {}
            }
        }
        for &(open, close) in &derivation.brackets {
            let (open, close) = (
                &derivation.pieces[open].range,
                &derivation.pieces[close].range,
            );
            let (Some(o), Some(c)) = (
                opening_bracket(&text[open.clone()]),
                closing_bracket(&text[close.clone()]),
            ) else {
                continue;
            };
            let (o, c) = (
                at(open.start + o..open.start + o + 1),
                at(close.start + c..close.start + c + 1),
            );
            self.brackets.push((o.start, c.start));
        }
    }

    /// Paint the words `run` (indices into `atoms`) as rule `rule` reads them.
    fn words(
        &mut self,
        grammar: &SeqGrammar,
        rule: SeqId,
        atoms: &[Atom<'_>],
        run: &[usize],
        depth: usize,
    ) {
        let words: Vec<Option<&str>> = run.iter().map(|&a| atoms[a].text).collect();
        let Some(derivation) = self.derive(grammar, rule, Input::Words(&words)) else {
            return;
        };
        let mut pieces = derivation.pieces.iter().peekable();
        while let Some(piece) = pieces.next() {
            let atom = &atoms[run[piece.range.start]];
            let Some(text) = atom.text else { continue };
            match piece.read {
                Read::Literal => self.paint(word_span(atom), literal_role(text)),
                Read::Flag(_) => self.paint(word_span(atom), Role::Flag),
                Read::BackRef => self.paint(word_span(atom), Role::Operator),
                Read::Hole(id) => {
                    let hole = grammar.hole(id);
                    match (&hole.lexeme, &hole.domain) {
                        // `-exec rm {} +`: the words of the command its holes read.
                        (_, Some(Domain::Command { .. })) => {
                            let mut command = vec![atom.clone()];
                            while let Some(next) = pieces.next_if(|p| p.read == Read::Hole(id)) {
                                command.push(atoms[run[next.range.start]].clone());
                            }
                            self.call(&command, depth + 1);
                        }
                        (Lexeme::Seq(inner), _) => {
                            let glued = hole.name.is_none()
                                && grammar
                                    .leading_literal(*inner)
                                    .is_some_and(|lit| lit.starts_with(['-', '+']));
                            self.chars(grammar, *inner, atom, 0, depth, glued);
                        }
                        (_, Some(Domain::ArgvOf { command, split })) => {
                            self.argv(command, split, atom, 0..text.len(), depth)
                        }
                        _ => {
                            if let Some(value) = hole_value(hole) {
                                self.paint(word_span(atom), Role::Value(value));
                            }
                        }
                    }
                }
                Read::Space | Read::Text | Read::Quoted => {}
            }
        }
        for &(open, close) in &derivation.brackets {
            let bracket = |piece: usize, find: fn(&str) -> Option<usize>| {
                let atom = &atoms[run[derivation.pieces[piece].range.start]];
                let at = find(atom.text?)?;
                Some(sub_range(atom, at..at + 1).start)
            };
            if let (Some(o), Some(c)) = (
                bracket(open, opening_bracket),
                bracket(close, closing_bracket),
            ) {
                self.brackets.push((o, c));
            }
        }
    }

    fn derive(
        &mut self,
        grammar: &SeqGrammar,
        rule: SeqId,
        input: Input<'_>,
    ) -> Option<Derivation> {
        if self.out_of_time() {
            return None;
        }
        match grammar.derive(rule, input, Some(self.deadline)) {
            Ok(derivation) => Some(derivation),
            Err(_) => {
                self.late |= Instant::now() >= self.deadline;
                None
            }
        }
    }
}

/// The atoms of the events from the first of `events` on that are of `kind`.
fn run_of(events: &[Event], kind: Kind) -> Vec<usize> {
    (events.iter())
        .take_while(|e| e.kind == kind)
        .map(|e| e.atom)
        .collect()
}

/// The span of `atom`'s text: inside its quotes, if it is quoted.
fn word_span(atom: &Atom<'_>) -> Range<usize> {
    atom.inner.clone().unwrap_or_else(|| atom.span.clone())
}

/// A literal of letters or digits is a keyword (`-o`, `if=`), one of punctuation an operator.
fn literal_role(text: &str) -> Role {
    match text.chars().any(char::is_alphanumeric) {
        true => Role::Keyword,
        false => Role::Operator,
    }
}

/// The value a hole holds, by how it reads and what it offers; `None` for unnamed free text.
fn hole_value(hole: &crate::earley::Hole) -> Option<Value> {
    match &hole.lexeme {
        Lexeme::Int => return Some(Value::Int),
        Lexeme::OneOf(words) if words.iter().all(|w| w == "true" || w == "false") => {
            return Some(Value::Bool);
        }
        _ => {}
    }
    match &hole.domain {
        Some(domain) => value_of(domain),
        None => hole.name.as_ref().map(|_| Value::String),
    }
}

/// The value a domain offers, if it offers a kind of value.
fn value_of(domain: &Domain) -> Option<Value> {
    match domain {
        Domain::Path => Some(Value::Path),
        Domain::Dir => Some(Value::Directory),
        Domain::Words(_) | Domain::System(_) | Domain::Table(_) | Domain::Ledger { .. } => {
            Some(Value::String)
        }
        Domain::Text
        | Domain::Fallback
        | Domain::Command { .. }
        | Domain::Script { .. }
        | Domain::Sequence { .. }
        | Domain::ArgvOf { .. } => None,
    }
}
