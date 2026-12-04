//! Answering the domains of `extern`s: sequences read by the Earley chart, table columns narrowed
//! by fixed cells and joins, command lines inside a word (`argv-of`), and ledgers.
//!
//! Rows narrow themselves: a column named like another hole or slot of the same declaration keeps
//! the rows holding that hole's values, wherever it is on the line. A declaration is the `extern`
//! (its slots and the inline sequences they are read with) or a `type` sequence (its own holes).

use crate::{
    earley::{
        Binding, Candidate, Cursor, Expect, Granularity, HoleId, Input, Lexeme, Parse, Reading,
        SeqGrammar, SeqId,
    },
    router::{
        Asked, Atom, Deferred, Freshness, Inherited, Note, Owner, Part, Router, Section, Verdict,
        Witness, call_cwd, provider_name, provider_narrows, push_offer, sub_range,
    },
    scan::{Kind, Scan},
    spec::{Domain, Param, RuleKind, Slot, Spec, TableDomain, TableSource},
};
use nu_protocol::LedgerOp;
use std::{collections::BTreeSet, ops::Range, sync::Arc};

/// Values by key: what one reading of a declaration gives.
pub(crate) type Given = Vec<(String, String)>;

/// The call a cursor is in, as one reading of its spec scans it.
pub(crate) struct Call<'c, 'a> {
    pub(crate) spec: &'c Spec,
    pub(crate) atoms: &'c [Atom<'a>],
    pub(crate) words: &'c [Option<&'a str>],
    pub(crate) scan: &'c Scan,
    pub(crate) hole: usize,
    pub(crate) fits: &'c dyn Fn(&str, &str) -> bool,
    pub(crate) inherited: Inherited<'c>,
    /// How deep in nested command lines the call is.
    pub(crate) depth: usize,
}

/// The key a slot binds by: its name without dashes (`--profile` binds `profile`).
pub(crate) fn slot_key(name: &str) -> &str {
    name.trim_start_matches('-')
}

/// Whether two keys name the same thing: `-` and `_` are alike (`cluster-id`, `cluster_id`).
pub(crate) fn same_key(a: &str, b: &str) -> bool {
    a.len() == b.len()
        && (a.bytes().zip(b.bytes()))
            .all(|(a, b)| a == b || (a == b'-' || a == b'_') && (b == b'-' || b == b'_'))
}

/// What `value` written for `slot` gives: the value by the slot's key, and by its short
/// option's too (`--socket(-L) x` gives `socket=x` and `L=x`), so that a provider binds it by
/// either name.
pub(crate) fn slot_given(slot: &Slot, value: &str) -> Vec<(String, String)> {
    let mut out = vec![(slot_key(&slot.name).to_owned(), value.to_owned())];
    if let Some(short) = slot.short.as_deref().map(slot_key)
        && short != out[0].0
    {
        out.push((short.to_owned(), value.to_owned()));
    }
    out
}

/// What a switch written on the line gives: `true` by its own keys, or `false` by the keys of
/// the switch it negates (`--no-track` gives `track=false`).
pub(crate) fn switch_given(spec: &Spec, slot: usize) -> Vec<(String, String)> {
    let def = &spec.slots()[slot];
    match def.negated_of.and_then(|of| spec.slots().get(of)) {
        Some(negated) => slot_given(negated, "false"),
        None => slot_given(def, "true"),
    }
}

/// The words of switches a later switch of the same group overrides: `--track --no-track`
/// gives only `track=false`, and of `(--a | --b)*` only the last written counts.
pub(crate) fn superseded_switches(spec: &Spec, scan: &Scan) -> BTreeSet<usize> {
    let slots = spec.slots();
    let group = |slot: usize| -> Option<usize> {
        if let Some(of) = slots[slot].negated_of {
            return Some(of);
        }
        if slots.iter().any(|s| s.negated_of == Some(slot)) {
            return Some(slot);
        }
        (spec.rules().iter())
            .position(|r| r.kind == RuleKind::Overrides && r.group.contains(&slot))
            .map(|rule| slots.len() + rule)
    };
    let switches: Vec<(usize, usize)> = (scan.events.iter())
        .filter_map(|ev| match ev.kind {
            Kind::Option { slot } if !slots[slot].takes_value() => Some((ev.atom, group(slot)?)),
            _ => None,
        })
        .collect();
    (switches.iter().enumerate())
        .filter(|(i, (_, g))| switches[i + 1..].iter().any(|(_, later)| later == g))
        .map(|(_, (atom, _))| *atom)
        .collect()
}

/// What the readings a nested parse sits in give: values by key, one set per enclosing
/// reading (all of them stay live), and the ledger labels of the reading at the cursor.
#[derive(Debug, Clone, Default)]
struct Outer {
    given: Vec<Given>,
    labels: Vec<Label>,
    /// Reading the words of the call, the call's word the parse's first word is.
    first_word: Option<usize>,
}

/// Where a hole is in the word at the cursor: the bytes it replaces, what is typed of it, and
/// for a command's hole the call's word the command starts at.
struct Placed<'t> {
    range: Range<usize>,
    typed: &'t str,
    command_from: usize,
}

/// Where the command whose word at `cursor` (of a words parse) is bound to `hole` starts: the
/// first of the words before it bound to the same hole, in the reading that leaves the fewest
/// (`env A=1 git ch` reads `A=1` as an assignment, not as the command).
fn command_start(cand: &Candidate, hole: HoleId, cursor: usize) -> usize {
    let start_in = |reading: &Reading| {
        let bound = |at: usize| (reading.bindings.iter()).any(|b| b.hole == hole && b.atom == at);
        let mut start = cursor;
        while start > 0 && bound(start - 1) {
            start -= 1;
        }
        start
    };
    (cand.readings.iter()).map(start_in).max().unwrap_or(cursor)
}

/// A ledger label written on the line, with what its hole or slot does with it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Label {
    ledger: String,
    op: LedgerOp,
    value: String,
}

/// The labels the ledger holes of a reading of `grammar` hold.
fn labels_of<'t>(
    grammar: &SeqGrammar,
    bindings: &[Binding],
    text: impl Fn(&Binding) -> Option<&'t str>,
) -> Vec<Label> {
    (bindings.iter())
        .filter_map(|b| match &grammar.hole(b.hole).domain {
            Some(Domain::Ledger { name, op }) => Some(Label {
                ledger: name.clone(),
                op: *op,
                value: text(b)?.to_owned(),
            }),
            _ => None,
        })
        .collect()
}

/// What a reading of `grammar` binds, by key, reading each binding's text with `text`.
fn pairs<'t>(
    grammar: &SeqGrammar,
    bindings: &[Binding],
    text: impl Fn(&Binding) -> Option<&'t str>,
) -> Given {
    (bindings.iter())
        .filter(|b| !b.range.is_empty())
        .filter_map(|b| Some((grammar.hole(b.hole).key()?.to_owned(), text(b)?.to_owned())))
        .collect()
}

/// The bindings that join with what is offered for `cand`: all but those inside another item of
/// a list than the one at the cursor (`bob@staging,alice@⌶` leaves bob's out).
fn in_cursor_instance(
    grammar: &SeqGrammar,
    cand: &Candidate,
    bindings: &[Binding],
) -> Vec<Binding> {
    let at = cand.replace.start;
    let others: Vec<&Binding> = (bindings.iter())
        .filter(|b| grammar.hole(b.hole).instance)
        .filter(|b| b.atom != cand.atom || !(b.range.start..=b.range.end).contains(&at))
        .collect();
    (bindings.iter())
        .filter(|b| {
            !others.iter().any(|item| {
                item.atom == b.atom
                    && item.range.start <= b.range.start
                    && b.range.end <= item.range.end
            })
        })
        .cloned()
        .collect()
}

pub(crate) fn values_of<'g>(given: &'g [(String, String)], key: &str) -> Vec<&'g str> {
    (given.iter())
        .filter(|(k, _)| same_key(k, key))
        .map(|(_, v)| v.as_str())
        .collect()
}

impl Call<'_, '_> {
    fn word(&self) -> &str {
        self.words[self.hole].unwrap_or("")
    }

    /// What is typed in `range` of the word at the cursor, up to byte `at`.
    fn typed(&self, range: &Range<usize>, at: usize) -> &str {
        let word = self.word();
        let end = word.floor_char_boundary(at.clamp(range.start, range.end));
        word.get(range.start..end).unwrap_or("")
    }

    /// The values the call gives, by key, wherever they are on the line except the word at the
    /// cursor: each slot's, a switch's `true`, and those of the keyed holes of the inline
    /// sequences its slots are read with (`-u: list<string@procs.user>` gives `user`s).
    pub(crate) fn declared(&self) -> Given {
        let (spec, words) = (self.spec, self.words);
        let mut out = Given::new();
        let (mut tails, mut runs) = (BTreeSet::new(), BTreeSet::new());
        let superseded = superseded_switches(spec, self.scan);
        for ev in &self.scan.events {
            if ev.atom == self.hole {
                continue;
            }
            match ev.kind {
                Kind::Option { slot } => {
                    let def = &spec.slots()[slot];
                    if !def.takes_value() && def.glued.is_none() && !superseded.contains(&ev.atom) {
                        out.extend(switch_given(spec, slot));
                    }
                    // A glued spelling gives the holes in it (`-c:v` gives `stream`).
                    if let (Some(rule), Some(word)) = (def.glued, words[ev.atom]) {
                        self.inline_given(rule, word, &mut out);
                    }
                }
                Kind::Attached { slot } if spec.slots()[slot].glued.is_some() => {}
                // `--arg name value`: the words an option takes, read by a words sequence.
                Kind::Operand { slot }
                    if matches!(
                        spec.domain(slot),
                        Some(Domain::Sequence {
                            granularity: Granularity::Words,
                            ..
                        })
                    ) =>
                {
                    let run = self.operand_run(slot, ev.atom);
                    if runs.insert(run.start) {
                        out.extend(self.words_given(slot, run));
                    }
                }
                Kind::Operand { slot }
                | Kind::Attached { slot }
                | Kind::Positional { slot: Some(slot) } => {
                    let text = match ev.kind {
                        Kind::Attached { .. } => words[ev.atom].and_then(|w| w.get(ev.sub.clone())),
                        _ => words[ev.atom],
                    };
                    let Some(text) = text else { continue };
                    out.extend(slot_given(&spec.slots()[slot], text));
                    if let Some(Domain::Sequence {
                        id,
                        granularity: Granularity::Chars,
                    }) = spec.domain(slot)
                    {
                        self.inline_given(*id, text, &mut out);
                    }
                }
                Kind::Tail { slot } if tails.insert(slot) => {
                    out.extend(self.words_given(slot, ev.atom..words.len()));
                }
                _ => {}
            }
        }
        out
    }

    /// What an inline sequence (one written in the `extern`, not a named `type`) gives reading
    /// `text`.
    fn inline_given(&self, rule: SeqId, text: &str, out: &mut Given) {
        let grammar = self.spec.sequences();
        if !grammar.rule(rule).name.is_empty() {
            return;
        }
        if let Ok(parse) = grammar.parse(rule, Input::Chars(text), None)
            && let Some(reading) = parse.readings.first()
        {
            out.extend(pairs(grammar, &reading.bindings, |b| {
                text.get(b.range.clone())
            }));
        }
    }

    /// The words around `atom` that option `slot` takes, one after another (`name value` of
    /// `--arg name value`).
    pub(crate) fn operand_run(&self, slot: usize, atom: usize) -> Range<usize> {
        let takes = |at: usize| {
            (self.scan.events.iter()).any(|ev| ev.atom == at && ev.kind == Kind::Operand { slot })
        };
        let mut run = atom..atom + 1;
        while run.start > 0 && takes(run.start - 1) {
            run.start -= 1;
        }
        while takes(run.end) {
            run.end += 1;
        }
        run
    }

    /// What an inline words sequence read over the words `run` gives, the word at the cursor
    /// aside.
    fn words_given(&self, slot: usize, run: Range<usize>) -> Given {
        let start = run.start;
        let grammar = self.spec.sequences();
        let Some(Domain::Sequence { id, .. }) = self.spec.domain(slot) else {
            return Given::new();
        };
        if !grammar.rule(*id).name.is_empty() {
            return Given::new();
        }
        let mut tail: Vec<Option<&str>> = self.words[run].to_vec();
        if let Some(at) = self.hole.checked_sub(start).filter(|&at| at < tail.len()) {
            tail[at] = None;
        }
        let Ok(parse) = grammar.parse(*id, Input::Words(&tail), None) else {
            return Given::new();
        };
        (parse.readings.first())
            .map(|r| pairs(grammar, &r.bindings, |b| tail[b.atom]?.get(b.range.clone())))
            .unwrap_or_default()
    }

    /// Every ledger label the call writes, the word at the cursor aside: in ledger slots, and
    /// in the ledger holes of the sequences its words are read with, named types too.
    fn labels(&self) -> Vec<Label> {
        let (spec, words) = (self.spec, self.words);
        let grammar = spec.sequences();
        let mut out = Vec::new();
        let mut runs = BTreeSet::new();
        let chars = |id: SeqId, text: &str, out: &mut Vec<Label>| {
            if let Ok(parse) = grammar.parse(id, Input::Chars(text), None)
                && let Some(reading) = parse.readings.first()
            {
                out.extend(labels_of(grammar, &reading.bindings, |b| {
                    text.get(b.range.clone())
                }));
            }
        };
        for ev in self.scan.events.iter().filter(|ev| ev.atom != self.hole) {
            let (slot, text) = match ev.kind {
                Kind::Option { slot } => {
                    if let (Some(rule), Some(word)) = (spec.slots()[slot].glued, words[ev.atom]) {
                        chars(rule, word, &mut out);
                    }
                    continue;
                }
                Kind::Attached { slot } if spec.slots()[slot].glued.is_some() => continue,
                Kind::Attached { slot } => {
                    (slot, words[ev.atom].and_then(|w| w.get(ev.sub.clone())))
                }
                Kind::Operand { slot }
                | Kind::Positional { slot: Some(slot) }
                | Kind::Tail { slot } => (slot, words[ev.atom]),
                _ => continue,
            };
            match spec.domain(slot) {
                Some(Domain::Ledger { name, op }) => out.extend(text.map(|value| Label {
                    ledger: name.clone(),
                    op: *op,
                    value: value.to_owned(),
                })),
                Some(Domain::Sequence {
                    id,
                    granularity: Granularity::Chars,
                }) => {
                    if let Some(text) = text {
                        chars(*id, text, &mut out);
                    }
                }
                Some(Domain::Sequence {
                    id,
                    granularity: Granularity::Words,
                }) => {
                    let run = match ev.kind {
                        Kind::Tail { .. } => ev.atom..words.len(),
                        _ => self.operand_run(slot, ev.atom),
                    };
                    if runs.insert(run.start) {
                        let mut run_words: Vec<Option<&str>> = words[run.clone()].to_vec();
                        if let Some(at) = self
                            .hole
                            .checked_sub(run.start)
                            .filter(|&at| at < run_words.len())
                        {
                            run_words[at] = None;
                        }
                        if let Ok(parse) = grammar.parse(*id, Input::Words(&run_words), None)
                            && let Some(reading) = parse.readings.first()
                        {
                            out.extend(labels_of(grammar, &reading.bindings, |b| {
                                run_words
                                    .get(b.atom)
                                    .copied()
                                    .flatten()?
                                    .get(b.range.clone())
                            }));
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// Labels of ledger `ledger` declared and not consumed, on the line and in `also` (what the
    /// reading at the cursor holds). Using an available label does not consume it.
    fn available(&self, ledger: &str, also: &[Label]) -> Vec<String> {
        let labels: Vec<Label> = self
            .labels()
            .into_iter()
            .chain(also.iter().cloned())
            .collect();
        let of = |op| (labels.iter()).filter(move |l| l.ledger == ledger && l.op == op);
        let consumed: BTreeSet<&str> = of(LedgerOp::Consume).map(|l| l.value.as_str()).collect();
        let mut out: Vec<String> = Vec::new();
        for label in of(LedgerOp::Declare) {
            if !consumed.contains(label.value.as_str()) && !out.contains(&label.value) {
                out.push(label.value.clone());
            }
        }
        out
    }
}

impl Router<'_> {
    /// Answer `domain`, one of an `extern`'s, for slot `slot` in `range` of the word at the
    /// cursor (byte `at` of it). Returns whether the domain was one of these.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn answer_extern_domain(
        &self,
        cx: &Call<'_, '_>,
        slot: usize,
        domain: &Domain,
        range: Range<usize>,
        at: usize,
        part: &Part,
        sections: &mut Vec<Section>,
    ) -> bool {
        let base = Section {
            owner: Owner {
                key: cx.spec.key(slot),
                part: part.clone(),
            },
            replace: Some(sub_range(&cx.atoms[cx.hole], range.clone())),
            witness: None,
            notes: Vec::new(),
            offers: Vec::new(),
            verdict: Verdict::Offered,
        };
        match domain {
            Domain::Sequence {
                id,
                granularity: Granularity::Chars,
            } => self.answer_chars(cx, slot, *id, range, at, sections),
            Domain::Table(table) => {
                let mut section = base;
                let key = slot_key(&cx.spec.slots()[slot].name).to_owned();
                let given = [cx.declared()];
                let typed = cx.typed(&range, at);
                self.answer_table(cx, &mut section, table, Some(&key), &given, range, typed);
                sections.push(section);
            }
            // A new label is whatever is written.
            Domain::Ledger {
                op: LedgerOp::Declare,
                ..
            } => sections.push(Section {
                verdict: Verdict::Text,
                ..base
            }),
            Domain::Ledger { name, .. } => {
                let mut section = base;
                let typed = cx.typed(&range, at);
                for label in cx.available(name, &[]) {
                    if (cx.fits)(typed, &label) {
                        push_offer(
                            &mut section,
                            &cx.atoms[cx.hole],
                            &range,
                            &label,
                            None,
                            part.clone(),
                        );
                    }
                }
                if section.offers.is_empty() {
                    section.verdict = Verdict::Empty("no-match");
                }
                sections.push(section);
            }
            Domain::ArgvOf { command, split } => {
                self.answer_argv_of(cx, command, split, range, at, sections);
            }
            _ => return false,
        }
        true
    }

    /// The word at the cursor (its `range`), read by rule `id` as characters.
    fn answer_chars(
        &self,
        cx: &Call<'_, '_>,
        slot: usize,
        id: SeqId,
        range: Range<usize>,
        at: usize,
        sections: &mut Vec<Section>,
    ) {
        let grammar = cx.spec.sequences();
        let word = cx.word();
        let text = &word[range.clone()];
        let cursor = Cursor {
            at: text.floor_char_boundary(at.clamp(range.start, range.end) - range.start),
            offset: 0,
            fits: cx.fits,
        };
        let Ok(parse) = grammar.parse(id, Input::Chars(text), Some(cursor)) else {
            sections.push(self.opaque_at(cx, slot, "sequence-overflow"));
            return;
        };
        let read = |b: &Binding| text.get(b.range.clone());
        let inline = grammar.rule(id).name.is_empty();
        self.answer_parse(
            cx,
            slot,
            &parse,
            range.start,
            at,
            &Outer::default(),
            &read,
            inline,
            sections,
        );
    }

    /// The words `run`, read by rule `id`, with the cursor in word `hole`.
    pub(crate) fn answer_words(
        &self,
        cx: &Call<'_, '_>,
        slot: usize,
        id: SeqId,
        run: Range<usize>,
        typed_in_hole: usize,
        sections: &mut Vec<Section>,
    ) {
        let grammar = cx.spec.sequences();
        let start = run.start;
        let tail: Vec<Option<&str>> = cx.words[run].to_vec();
        let cursor = Cursor {
            at: cx.hole - start,
            offset: typed_in_hole,
            fits: cx.fits,
        };
        let Ok(parse) = grammar.parse(id, Input::Words(&tail), Some(cursor)) else {
            sections.push(self.opaque_at(cx, slot, "sequence-overflow"));
            return;
        };
        let read = |b: &Binding| tail.get(b.atom).copied().flatten()?.get(b.range.clone());
        let inline = grammar.rule(id).name.is_empty();
        let outer = Outer {
            first_word: Some(start),
            ..Outer::default()
        };
        self.answer_parse(
            cx,
            slot,
            &parse,
            0,
            typed_in_hole,
            &outer,
            &read,
            inline,
            sections,
        );
    }

    fn opaque_at(&self, cx: &Call<'_, '_>, slot: usize, reason: &str) -> Section {
        Section {
            owner: Owner {
                key: cx.spec.key(slot),
                part: Part::Value,
            },
            replace: None,
            witness: None,
            notes: Vec::new(),
            offers: Vec::new(),
            verdict: Verdict::Opaque(reason.into()),
        }
    }

    /// Offer what `parse` expects at the cursor (byte `at` of the word), its candidates' ranges
    /// starting at byte `base` of the word. `outer` is what an enclosing reading gives; an
    /// `inline` sequence's holes also join with the rest of the `extern`.
    #[allow(clippy::too_many_arguments)]
    fn answer_parse<'t>(
        &self,
        cx: &Call<'_, '_>,
        slot: usize,
        parse: &Parse,
        base: usize,
        at: usize,
        outer: &Outer,
        read: &dyn Fn(&Binding) -> Option<&'t str>,
        inline: bool,
        sections: &mut Vec<Section>,
    ) {
        let grammar = cx.spec.sequences();
        let (word, atom) = (cx.word(), &cx.atoms[cx.hole]);
        let mut literals = Section {
            owner: Owner {
                key: cx.spec.key(slot),
                part: Part::Value,
            },
            replace: None,
            witness: None,
            notes: Vec::new(),
            offers: Vec::new(),
            verdict: Verdict::Offered,
        };
        let first = sections.len();
        let typed_at = |cand: &Candidate| {
            let start = base + cand.replace.start;
            word.get(start..at.max(start)).unwrap_or("")
        };
        // While a typed fragment is extended (`pane_cur` → `pane_current_command`), what may
        // follow it (`}`) is not offered at the cursor.
        let extending = (parse.candidates.iter())
            .any(|c| matches!(c.expect, Expect::Hole(_)) && !typed_at(c).is_empty());
        // A word whose characters a rule has read past its start (`A=` of an assignment) is
        // that rule's, not a command's first word.
        let structured = (parse.candidates.iter()).any(|c| {
            (c.nested.as_deref()).is_some_and(|nested| {
                let readings = (nested.candidates.iter())
                    .flat_map(|inner| &inner.readings)
                    .chain(&nested.readings);
                (readings.flat_map(|reading| &reading.bindings))
                    .any(|b| (1..at).contains(&b.range.end))
            })
        });
        let commands =
            |hole: HoleId| matches!(grammar.hole(hole).domain, Some(Domain::Command { .. }));
        for cand in &parse.candidates {
            if structured
                && let Expect::Hole(hole) = cand.expect
                && commands(hole)
            {
                continue;
            }
            let range = base + cand.replace.start..base + cand.replace.end;
            let typed = typed_at(cand);
            match &cand.expect {
                // A literal written in full already is no completion.
                Expect::Literal(text) if typed == text => {}
                Expect::Literal(_) if extending && range.is_empty() => {}
                Expect::Literal(text) => {
                    push_offer(&mut literals, atom, &range, text, None, Part::Value);
                }
                Expect::Flag(flag) => {
                    let flag = grammar.flag(*flag);
                    let description = flag.description.clone();
                    push_offer(
                        &mut literals,
                        atom,
                        &range,
                        &flag.spelling,
                        description,
                        Part::OptionName,
                    );
                }
                Expect::Hole(hole) => {
                    let declared = inline.then(|| cx.declared());
                    let given = self.readings_given(grammar, cand, read, &outer.given, declared);
                    // Labels the reading at the cursor holds, in this word or its others.
                    let mut labels = outer.labels.clone();
                    if let Some(reading) = cand.readings.first() {
                        labels.extend(labels_of(grammar, &reading.bindings, read));
                    }
                    match &cand.nested {
                        Some(nested) => {
                            let inner = |b: &Binding| word.get(b.range.clone());
                            // Inline only inside what is inline: a `type`'s own parts are its.
                            let inline = inline
                                && matches!(&grammar.hole(*hole).lexeme,
                                    Lexeme::Seq(rule) if grammar.rule(*rule).name.is_empty());
                            let outer = Outer {
                                given,
                                labels,
                                first_word: None,
                            };
                            self.answer_parse(
                                cx, slot, nested, 0, at, &outer, &inner, inline, sections,
                            );
                        }
                        None => {
                            let from = (outer.first_word)
                                .map(|first| first + command_start(cand, *hole, cx.hole - first));
                            let at = Placed {
                                range,
                                typed,
                                command_from: from.unwrap_or(cx.hole),
                            };
                            self.answer_hole(cx, slot, *hole, &given, &labels, at, sections)
                        }
                    }
                }
            }
        }
        if !literals.offers.is_empty() {
            literals.replace = literals.offers.first().map(|o| o.replace.clone());
            sections.insert(first, literals);
        } else if sections.len() == first {
            literals.verdict = Verdict::Empty("no-match");
            sections.push(literals);
        }
    }

    /// The values each reading a candidate is part of gives, by key, with what each reading
    /// that encloses it gives: one set per pair of an inner and an outer reading.
    fn readings_given<'t>(
        &self,
        grammar: &SeqGrammar,
        cand: &Candidate,
        read: &dyn Fn(&Binding) -> Option<&'t str>,
        outer: &[Given],
        declared: Option<Given>,
    ) -> Vec<Given> {
        let inner: Vec<Given> = match cand.readings.is_empty() {
            true => vec![Given::new()],
            false => (cand.readings.iter())
                .map(|r| {
                    pairs(
                        grammar,
                        &in_cursor_instance(grammar, cand, &r.bindings),
                        read,
                    )
                })
                .collect(),
        };
        let alone = [Given::new()];
        let outer = match outer.is_empty() {
            true => &alone[..],
            false => outer,
        };
        let mut out = Vec::with_capacity(inner.len() * outer.len());
        for inner in &inner {
            for outer in outer {
                let mut given = inner.clone();
                given.extend_from_slice(outer);
                given.extend(declared.iter().flatten().cloned());
                if !out.contains(&given) {
                    out.push(given);
                }
            }
        }
        out
    }

    /// Offer values of hole `hole` where `at` places it in the word at the cursor.
    #[allow(clippy::too_many_arguments)]
    fn answer_hole(
        &self,
        cx: &Call<'_, '_>,
        slot: usize,
        hole: HoleId,
        given: &[Given],
        labels: &[Label],
        at: Placed<'_>,
        sections: &mut Vec<Section>,
    ) {
        let Placed {
            range,
            typed,
            command_from,
        } = at;
        let def = cx.spec.sequences().hole(hole);
        let name = def.key().unwrap_or("_");
        let atom = &cx.atoms[cx.hole];
        let part = Part::Capture(name.to_owned());
        let mut section = Section {
            owner: Owner {
                key: cx.spec.key(slot),
                part: part.clone(),
            },
            replace: Some(sub_range(atom, range.clone())),
            witness: None,
            notes: Vec::new(),
            offers: Vec::new(),
            verdict: Verdict::Offered,
        };
        let items: Option<Vec<(String, Option<String>)>> = match &def.domain {
            // `string@[f d l]` read as one of its words offers them.
            None if let Lexeme::OneOf(words) = &def.lexeme => {
                Some(words.iter().map(|w| (w.clone(), None)).collect())
            }
            None | Some(Domain::Text) => {
                section.verdict = Verdict::Text;
                None
            }
            Some(Domain::ArgvOf { command, split }) => {
                // The command line runs to the end of the word, past the cursor.
                let whole = range.start..cx.word().len();
                let at = range.start + typed.len();
                self.answer_argv_of(cx, command, split, whole, at, sections);
                return;
            }
            Some(Domain::Fallback) => {
                section.verdict = Verdict::Deferred(Deferred::Fallback);
                None
            }
            // A command named inside a sequence (`-exec ⌶` of a find expression): the line
            // from the word the command starts at is that command's.
            Some(Domain::Command { .. }) => {
                let byte_start = match command_from == cx.hole {
                    true => sub_range(atom, range.clone()).start,
                    false => cx.atoms[command_from].span.start,
                };
                section.verdict = Verdict::Deferred(Deferred::CommandLine {
                    from_atom: command_from,
                    byte_start,
                });
                None
            }
            Some(Domain::Words(items)) => Some(
                (items.iter())
                    .map(|i| (i.value.clone(), i.description.clone()))
                    .collect(),
            ),
            Some(Domain::System(table)) => match self.catalog.system(*table, self.world) {
                Some(items) => Some(items),
                None => {
                    section.verdict = Verdict::Opaque(format!("system-unavailable:{table}"));
                    None
                }
            },
            Some(Domain::Path | Domain::Dir) => {
                section.verdict = Verdict::Deferred(Deferred::Paths {
                    dirs: matches!(def.domain, Some(Domain::Dir)),
                    replace: sub_range(atom, range.clone()),
                    cwd: call_cwd(cx.spec, cx.words, cx.scan, cx.hole, cx.inherited.cwd)
                        .map(str::to_owned),
                });
                None
            }
            Some(Domain::Table(table)) => {
                self.answer_table(
                    cx,
                    &mut section,
                    table,
                    def.key(),
                    given,
                    range.clone(),
                    typed,
                );
                None
            }
            Some(Domain::Ledger {
                op: LedgerOp::Declare,
                ..
            }) => {
                section.verdict = Verdict::Text;
                None
            }
            Some(Domain::Ledger { name, .. }) => Some(
                cx.available(name, labels)
                    .into_iter()
                    .map(|l| (l, None))
                    .collect(),
            ),
            Some(_) => {
                section.verdict = Verdict::Opaque("unsupported-hole-domain".into());
                None
            }
        };
        if let Some(items) = items {
            for (value, description) in items {
                if (cx.fits)(typed, &value) {
                    push_offer(
                        &mut section,
                        atom,
                        &range,
                        &value,
                        description,
                        part.clone(),
                    );
                }
            }
            if section.offers.is_empty() {
                section.verdict = Verdict::Empty("no-match");
            }
        }
        sections.push(section);
    }

    /// Offer a column of `table`, narrowed by its fixed cells and, in each reading `given`, by
    /// its joins; `key` is what the hole or slot answered binds by.
    #[allow(clippy::too_many_arguments)]
    fn answer_table(
        &self,
        cx: &Call<'_, '_>,
        section: &mut Section,
        table: &TableDomain,
        key: Option<&str>,
        given: &[Given],
        range: Range<usize>,
        typed: &str,
    ) {
        // Every value of a parameter from the nearest place that gives any: the reading, the
        // call, then the routes above it.
        let declared = cx.declared();
        let reading = given.first().map_or(&[][..], Vec::as_slice);
        let param = |param: &Param| -> Option<Vec<String>> {
            [reading, &declared, cx.inherited.values]
                .into_iter()
                .flat_map(|from| param.names().map(move |name| values_of(from, name)))
                .find(|values| !values.is_empty())
                .map(|values| values.into_iter().map(str::to_owned).collect())
        };
        let params: Vec<(String, Vec<String>)> = (table.params.iter())
            .filter_map(|p| Some((p.name.clone(), param(p)?)))
            .collect();
        // A provider that matched what is typed itself is not narrowed by it again.
        let mut narrows = false;
        let (rows, source) = match &table.source {
            TableSource::Const(rows) => (Arc::clone(rows), "const".to_owned()),
            TableSource::Provider(decl_id) => {
                let name = provider_name(self.catalog, *decl_id);
                let mut asked = Asked::at(cx.atoms, cx.hole, range.clone(), typed);
                asked.cwd = call_cwd(cx.spec, cx.words, cx.scan, cx.hole, cx.inherited.cwd);
                let Some(provided) = self.catalog.provide_table(*decl_id, &params, &asked) else {
                    section.verdict = Verdict::Opaque(format!("provider-unavailable:{name}"));
                    return;
                };
                section.witness = Some(Witness {
                    relation: name.clone(),
                    status: provided.freshness.to_string(),
                });
                // Nothing yet: the provider still runs, and its rows come with a later answer.
                if provided.freshness == Freshness::Refreshing && provided.table.rows().is_empty() {
                    section.verdict = Verdict::Empty("refreshing");
                    return;
                }
                narrows = provider_narrows(self.catalog, *decl_id);
                (provided.table, name)
            }
        };
        // Without a column: the only one, the one named like the hole, else `value` (what a
        // custom completer's records offer).
        let present = |c: &&str| rows.column(c).is_some();
        let column = match (&table.column, key) {
            (Some(column), _) => Some(column.as_str()),
            (None, _) if rows.columns().len() == 1 => rows.columns().first().map(String::as_str),
            (None, key) => key.filter(present).or(Some("value")),
        };
        let Some(column) = column.filter(|c| rows.column(c).is_some()) else {
            section.verdict = Verdict::Opaque(format!("no-column:{source}"));
            return;
        };
        let fixed: Vec<&[String]> = (rows.rows().iter())
            .map(Vec::as_slice)
            .filter(|row| (table.fixed.iter()).all(|(k, v)| rows.cell(row, k) == Some(v.as_str())))
            .collect();
        let part = section.owner.part.clone();
        let atom = &cx.atoms[cx.hole];
        let mut offered = BTreeSet::new();
        let mut narrowed_away = false;
        for reading in given {
            let mut filters = Vec::new();
            let mut kept = fixed.clone();
            for join in &table.joins {
                let values = values_of(reading, &join.key);
                if values.is_empty() || rows.column(&join.column).is_none() || join.column == column
                {
                    continue;
                }
                kept.retain(|row| {
                    rows.cell(row, &join.column)
                        .is_some_and(|c| values.contains(&c))
                });
                filters.extend(
                    values
                        .iter()
                        .map(|v| (join.column.clone(), (*v).to_owned())),
                );
            }
            if !filters.is_empty() {
                let note = Note::Joined {
                    source: source.clone(),
                    column: column.to_owned(),
                    filters,
                    rows: kept.len(),
                };
                if !section.notes.contains(&note) {
                    section.notes.push(note);
                }
                narrowed_away |= kept.is_empty();
            }
            for row in kept {
                let Some(value) = rows.cell(row, column) else {
                    continue;
                };
                if !(narrows || (cx.fits)(typed, value)) || !offered.insert(value.to_owned()) {
                    continue;
                }
                let description = (column != "description")
                    .then(|| rows.cell(row, "description"))
                    .flatten()
                    .map(str::to_owned);
                push_offer(section, atom, &range, value, description, part.clone());
            }
        }
        if section.offers.is_empty() {
            section.verdict = Verdict::Empty(if narrowed_away {
                "join-empty"
            } else {
                "no-match"
            });
        }
    }

    /// `-Wl,-rpath,/x: list<ld>`: the word split at `split` is a command line of `command`.
    fn answer_argv_of(
        &self,
        cx: &Call<'_, '_>,
        command: &str,
        split: &str,
        range: Range<usize>,
        at: usize,
        sections: &mut Vec<Section>,
    ) {
        let atom = &cx.atoms[cx.hole];
        let word = &cx.word()[range.clone()];
        let cursor = at.clamp(range.start, range.end) - range.start;
        let mut atoms = vec![Atom {
            text: Some(command),
            spread: false,
            span: atom.span.start..atom.span.start,
            inner: None,
            quoting: atom.quoting,
        }];
        let (mut start, mut hole, mut typed) = (0, None, 0);
        for piece in word.split(split) {
            let piece_range = range.start + start..range.start + start + piece.len();
            if hole.is_none() && start <= cursor && cursor <= start + piece.len() {
                hole = Some(atoms.len());
                typed = cursor - start;
            }
            atoms.push(Atom {
                text: Some(piece),
                spread: false,
                span: sub_range(atom, piece_range.clone()),
                inner: atom.inner.as_ref().map(|_| sub_range(atom, piece_range)),
                quoting: atom.quoting,
            });
            start += piece.len() + split.len();
        }
        if let Some(hole) = hole {
            self.route_call(&atoms, 0, hole, typed, cx.fits, cx.depth + 1, sections);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        earley::{Granularity, Hole, Lexeme, SeqAtom, SeqFlag, SeqGrammar, SeqId},
        router::{Asked, Atom, Catalog, Freshness, Provided, Router, World},
        spec::{
            Domain, ExternMeta, Join, RouteKey, Rule, RuleKind, Slot, SlotKind, Spec, TableDomain,
            TableSource, WordItem,
        },
        table::Table,
    };
    use nu_protocol::{DeclId, LedgerOp, Signature};
    use std::{
        collections::HashMap,
        hash::{DefaultHasher, Hash, Hasher},
        sync::Arc,
    };

    /// Synthetic declaration id for a test provider name.
    fn provider_id(name: &str) -> DeclId {
        let mut hasher = DefaultHasher::new();
        name.hash(&mut hasher);
        DeclId::new((hasher.finish() as usize) & 0x0fff_ffff)
    }

    /// Specs, provider tables (by name, or by name and parameters), and alias expansions.
    #[derive(Default)]
    struct Shelf {
        specs: Vec<Spec>,
        tables: HashMap<String, (Table, Freshness)>,
        names: HashMap<DeclId, String>,
        expansions: HashMap<&'static str, Vec<String>>,
    }

    impl Catalog for Shelf {
        fn family(&self, head: &str) -> Vec<Arc<Spec>> {
            (self.specs.iter())
                .filter(|s| s.route().first().is_some_and(|w| w == head))
                .cloned()
                .map(Arc::new)
                .collect()
        }
        fn provider_signature(&self, decl_id: DeclId) -> Option<Arc<Signature>> {
            let name = self.names.get(&decl_id)?;
            Some(Arc::new(Signature::build(name)))
        }
        fn provide_table(
            &self,
            decl_id: DeclId,
            params: &[(String, Vec<String>)],
            _: &Asked<'_>,
        ) -> Option<Provided> {
            let name = self.names.get(&decl_id)?;
            let keyed: String = (params.iter())
                .map(|(k, v)| format!(" {k}={}", v.join(",")))
                .collect();
            let (table, freshness) =
                (self.tables.get(&format!("{name}{keyed}"))).or_else(|| self.tables.get(name))?;
            Some(Provided {
                table: Arc::new(table.clone()),
                freshness: *freshness,
            })
        }
        fn expand(&self, _: DeclId, word: &str) -> Option<Vec<String>> {
            self.expansions.get(word).cloned()
        }
    }

    impl Shelf {
        fn table(mut self, name: &str, columns: &[&str], rows: &[&[&str]]) -> Self {
            let base = name.split(' ').next().unwrap_or(name);
            self.names.insert(provider_id(base), base.into());
            self.tables
                .insert(name.into(), (table(columns, rows), Freshness::Fresh));
            self
        }

        /// The answer at `⌶` in `line`, words split at spaces.
        fn answer(&self, line: &str) -> (crate::Answer, String) {
            let (before, after) = line.split_once('⌶').expect("cursor");
            let text = format!("{before}{after}");
            let mut atoms = Vec::new();
            let (mut hole, mut typed, mut at) = (0, 0, 0);
            for word in text.split(' ') {
                if (at..=at + word.len()).contains(&before.len()) && atoms.len() >= hole {
                    hole = atoms.len();
                    typed = before.len() - at;
                }
                atoms.push(Atom::bare(word, at..at + word.len()));
                at += word.len() + 1;
            }
            let router = Router {
                catalog: self,
                world: &World::Local,
            };
            let fits = |typed: &str, candidate: &str| candidate.starts_with(typed);
            (router.answer(&atoms, hole, typed, &fits), text)
        }

        /// What is offered at `⌶`, sorted.
        fn offered(&self, line: &str) -> Vec<String> {
            let mut out: Vec<String> = self
                .answer(line)
                .0
                .offers()
                .map(|(_, o)| o.value.clone())
                .collect();
            out.sort();
            out.dedup();
            out
        }

        /// What `completion why` says at `⌶`.
        fn why(&self, line: &str) -> Vec<String> {
            let (answer, text) = self.answer(line);
            answer.lines(&text)
        }
    }

    fn table(columns: &[&str], rows: &[&[&str]]) -> Table {
        let owned = |cells: &[&str]| cells.iter().map(|c| (*c).to_owned()).collect::<Vec<_>>();
        Table::new(owned(columns), rows.iter().map(|r| owned(r))).expect("table")
    }

    fn words(items: &[&str]) -> Domain {
        Domain::Words(items.iter().map(|w| WordItem::plain(*w)).collect())
    }

    fn table_column(provider: &str, column: &str, joins: &[&str], params: &[&str]) -> TableDomain {
        TableDomain {
            source: TableSource::Provider(provider_id(provider)),
            column: Some(column.into()),
            fixed: Vec::new(),
            joins: (joins.iter())
                .map(|k| Join {
                    column: (*k).into(),
                    key: (*k).into(),
                })
                .collect(),
            params: params.iter().map(|p| (*p).into()).collect(),
        }
    }

    fn column(provider: &str, column: &str, joins: &[&str], params: &[&str]) -> Domain {
        Domain::Table(table_column(provider, column, joins, params))
    }

    fn flag(name: &str, short: Option<&str>, value: bool) -> Slot {
        Slot {
            once: true,
            ..Slot::option(name, short.map(str::to_owned), value)
        }
    }

    fn chars(id: SeqId) -> Domain {
        Domain::Sequence {
            id,
            granularity: Granularity::Chars,
        }
    }

    fn extern_(
        route: &str,
        slots: Vec<Slot>,
        domains: Vec<(usize, Domain)>,
        meta: ExternMeta,
        g: &Arc<SeqGrammar>,
    ) -> Spec {
        let route = route.split(' ').map(str::to_owned).collect();
        let mut spec = Spec::of_extern(route, slots, meta, Arc::clone(g));
        for (slot, domain) in domains {
            spec.bind(slot, domain);
        }
        spec
    }

    fn hole(
        g: &mut SeqGrammar,
        name: Option<&str>,
        lexeme: Lexeme,
        domain: Option<Domain>,
    ) -> SeqAtom {
        let mut hole = Hole::new(name, lexeme);
        hole.domain = domain;
        SeqAtom::Hole(g.add_hole(hole))
    }

    /// `type tmux-format = [(text | "#{" tmux-expr "}")*]`, completed inside its nesting.
    #[test]
    fn tmux_formats_complete_variables_inside_nested_conditionals() {
        let mut g = SeqGrammar::default();
        let var = hole(
            &mut g,
            Some("variable"),
            Lexeme::Free,
            Some(words(&["pane_current_command", "pane_id", "session_name"])),
        );
        let format = g.declare("tmux-format");
        let expr = g.declare("tmux-expr");
        g.define(
            format,
            SeqAtom::star(SeqAtom::Alt(vec![
                SeqAtom::Text,
                SeqAtom::Group(vec![
                    SeqAtom::lit("#{"),
                    SeqAtom::TypeRef(expr),
                    SeqAtom::lit("}"),
                ]),
            ])),
        );
        g.define(
            expr,
            SeqAtom::Alt(vec![
                var,
                SeqAtom::Group(vec![
                    SeqAtom::lit("#{"),
                    SeqAtom::TypeRef(expr),
                    SeqAtom::lit("}"),
                ]),
                SeqAtom::Group(vec![
                    SeqAtom::lit("?"),
                    SeqAtom::TypeRef(expr),
                    SeqAtom::lit(","),
                    SeqAtom::TypeRef(format),
                    SeqAtom::lit(","),
                    SeqAtom::TypeRef(format),
                ]),
                SeqAtom::Group(vec![
                    SeqAtom::Alt(vec![SeqAtom::lit("=="), SeqAtom::lit("!=")]),
                    SeqAtom::lit(":"),
                    SeqAtom::TypeRef(expr),
                    SeqAtom::lit(","),
                    SeqAtom::TypeRef(expr),
                ]),
            ]),
        );
        let g = Arc::new(g);
        let slots = vec![
            flag("-p", None, false),
            Slot::valued("format", SlotKind::Optional),
        ];
        let shelf = Shelf {
            specs: vec![extern_(
                "tmux display-message",
                slots,
                vec![(1, chars(format))],
                ExternMeta::default(),
                &g,
            )],
            ..Shelf::default()
        };
        assert_eq!(
            shelf.offered("tmux display-message -p #{?#{==:#{pane_⌶"),
            ["pane_current_command", "pane_id"]
        );
        let why = shelf.why("tmux display-message -p #{?#{==:#{pane_cur⌶},vim},a,b}");
        assert!(why.contains(&r#"offer=pane_current_command edited="tmux display-message -p #{?#{==:#{pane_current_command},vim},a,b}""#.to_owned()));
    }

    fn find_expr(g: &mut SeqGrammar) -> SeqId {
        let glob = g.add_hole(Hole::new(Some("name"), Lexeme::Free));
        let kind = g.add_hole(Hole::new(
            Some("type"),
            Lexeme::OneOf(vec!["f".into(), "d".into(), "l".into()]),
        ));
        let mut flag = |spelling: &str, value| {
            SeqAtom::Flag(g.add_flag(SeqFlag {
                spelling: spelling.into(),
                value,
                description: None,
            }))
        };
        let (name, ty, print) = (
            flag("-name", Some(glob)),
            flag("-type", Some(kind)),
            flag("-print", None),
        );
        let expr = g.declare("find-expr");
        let term = g.declare("find-term");
        g.define(
            expr,
            SeqAtom::Group(vec![
                SeqAtom::TypeRef(term),
                SeqAtom::star(SeqAtom::Group(vec![
                    SeqAtom::opt(SeqAtom::Alt(vec![SeqAtom::lit("-o"), SeqAtom::lit("-a")])),
                    SeqAtom::TypeRef(term),
                ])),
            ]),
        );
        g.define(
            term,
            SeqAtom::Alt(vec![
                SeqAtom::Group(vec![SeqAtom::lit("!"), SeqAtom::TypeRef(term)]),
                SeqAtom::Group(vec![
                    SeqAtom::lit("("),
                    SeqAtom::TypeRef(expr),
                    SeqAtom::lit(")"),
                ]),
                name,
                ty,
                print,
            ]),
        );
        expr
    }

    /// `export extern find [start?: path, ...expr: find-expr]`: the rest reads whole words.
    #[test]
    fn find_expressions_complete_as_words() {
        let mut g = SeqGrammar::default();
        let expr = find_expr(&mut g);
        let g = Arc::new(g);
        let slots = vec![
            Slot::valued("start", SlotKind::Optional),
            Slot::valued("expr", SlotKind::Rest),
        ];
        let domains = vec![
            (0, Domain::Path),
            (
                1,
                Domain::Sequence {
                    id: expr,
                    granularity: Granularity::Words,
                },
            ),
        ];
        let shelf = Shelf {
            specs: vec![extern_("find", slots, domains, ExternMeta::default(), &g)],
            ..Shelf::default()
        };
        assert_eq!(
            shelf.offered("find . ( -name x -o -type ⌶"),
            ["d", "f", "l"]
        );
        assert_eq!(
            shelf.offered("find . -name x -⌶"),
            ["-a", "-name", "-o", "-print", "-type"]
        );
        assert!(shelf.offered("find . ( -print ⌶").contains(&")".to_owned()));
    }

    /// `$delim` repeats what the delimiter hole matched.
    #[test]
    fn sed_substitutions_offer_their_own_delimiter() {
        let mut g = SeqGrammar::default();
        let delim = hole(
            &mut g,
            Some("delim"),
            Lexeme::OneOf(["/", "#", "|"].map(String::from).to_vec()),
            None,
        );
        let id = g.declare("sed-substitute");
        g.define(
            id,
            SeqAtom::Group(vec![
                SeqAtom::lit("s"),
                delim,
                SeqAtom::Text,
                SeqAtom::BackRef("delim".into()),
                SeqAtom::opt(SeqAtom::Text),
                SeqAtom::BackRef("delim".into()),
            ]),
        );
        let g = Arc::new(g);
        let shelf = Shelf {
            specs: vec![extern_(
                "sed",
                vec![Slot::valued("script", SlotKind::Required)],
                vec![(0, chars(id))],
                ExternMeta::default(),
                &g,
            )],
            ..Shelf::default()
        };
        assert_eq!(shelf.offered("sed s#a#b⌶"), ["#"]);
        assert_eq!(shelf.offered("sed s|x⌶"), ["|"]);
    }

    /// `type ff-output = [("-c:<stream>": string@ff-codecs.codec)* out: [(text ".")* text "." ext]]`
    fn ffmpeg() -> Shelf {
        let mut g = SeqGrammar::default();
        let stream = hole(
            &mut g,
            Some("stream"),
            Lexeme::OneOf(vec!["v".into(), "a".into()]),
            None,
        );
        let glued = g.anonymous(SeqAtom::Group(vec![SeqAtom::lit("-c:"), stream]));
        let codec_flag = hole(&mut g, None, Lexeme::Seq(glued), None);
        let codec = hole(
            &mut g,
            None,
            Lexeme::Free,
            Some(column("ff-codecs", "codec", &["ext", "stream"], &[])),
        );
        let ext = hole(&mut g, Some("ext"), Lexeme::Free, None);
        let stem = SeqAtom::Group(vec![SeqAtom::Text, SeqAtom::lit(".")]);
        let file = g.anonymous(SeqAtom::Group(vec![SeqAtom::star(stem.clone()), stem, ext]));
        let out = hole(&mut g, Some("out"), Lexeme::Seq(file), None);
        let output = g.declare("ff-output");
        g.define(
            output,
            SeqAtom::Group(vec![
                SeqAtom::star(SeqAtom::Group(vec![codec_flag, codec])),
                out,
            ]),
        );
        let g = Arc::new(g);
        let slots = vec![
            flag("-i", None, true),
            Slot::valued("outputs", SlotKind::Rest),
        ];
        let domains = vec![
            (0, Domain::Path),
            (
                1,
                Domain::Sequence {
                    id: output,
                    granularity: Granularity::Words,
                },
            ),
        ];
        let mut shelf = Shelf {
            specs: vec![extern_("ffmpeg", slots, domains, ExternMeta::default(), &g)],
            ..Shelf::default()
        }
        .table(
            "ff-codecs",
            &["ext", "stream", "codec", "description"],
            &[
                &["webm", "v", "libvpx-vp9", "VP9"],
                &["webm", "a", "libopus", "Opus"],
                &["mp4", "v", "libx264", "H.264"],
                &["mp4", "a", "aac", "AAC"],
                &["mp3", "a", "libmp3lame", "MP3"],
            ],
        );
        shelf.tables.get_mut("ff-codecs").expect("table").1 = Freshness::Stale;
        shelf
    }

    /// The output file right of the cursor narrows the codecs offered left of it.
    #[test]
    fn values_right_of_the_cursor_narrow_codecs() {
        let shelf = ffmpeg();
        assert_eq!(
            shelf.offered("ffmpeg -i in.mkv -c:v ⌶ out.webm"),
            ["libvpx-vp9"]
        );
        assert_eq!(
            shelf.offered("ffmpeg -i in.mkv -c:a ⌶ my.song.mp3"),
            ["libmp3lame"]
        );
        assert_eq!(
            shelf.offered("ffmpeg -i in.mkv -c:a lib⌶ clip.webm"),
            ["libopus"]
        );
        let why = shelf.why("ffmpeg -i in.mkv -c:v ⌶ out.webm");
        assert!(
            why.contains(&"witness relation=ff-codecs status=stale".to_owned()),
            "{why:?}"
        );
        assert!(
            why.contains(&"join=ff-codecs.codec where ext=webm,stream=v rows=1".to_owned()),
            "{why:?}"
        );
        // No codec is made for both a video stream and an mp3.
        let none = shelf.why("ffmpeg -i in.mkv -c:v ⌶ out.mp3");
        assert!(
            none.iter()
                .any(|l| l.contains("result=empty reason=join-empty")),
            "{none:?}"
        );
    }

    /// A provider parameter binds by name to a slot of the call, here right of the cursor.
    #[test]
    fn jq_keys_come_from_the_data_file_after_the_filter() {
        let mut g = SeqGrammar::default();
        let key = hole(
            &mut g,
            Some("key"),
            Lexeme::Free,
            Some(column("jq-keys", "key", &[], &["file"])),
        );
        let filter = g.declare("jq-filter");
        g.define(
            filter,
            SeqAtom::Group(vec![SeqAtom::Ws, SeqAtom::lit("."), key]),
        );
        let g = Arc::new(g);
        let slots = vec![
            Slot::valued("filter", SlotKind::Required),
            Slot::valued("file", SlotKind::Optional),
        ];
        let shelf = Shelf {
            specs: vec![extern_(
                "jq",
                slots,
                vec![(0, chars(filter)), (1, Domain::Path)],
                ExternMeta::default(),
                &g,
            )],
            ..Shelf::default()
        }
        .table(
            "jq-keys file=data.json",
            &["key"],
            &[&["name"], &["version"]],
        )
        .table("jq-keys file=other.json", &["key"], &[&["other"]]);
        assert_eq!(shelf.offered("jq .⌶ data.json"), ["name", "version"]);
        assert_eq!(shelf.offered("jq .⌶ other.json"), ["other"]);
    }

    fn ps() -> Shelf {
        let mut g = SeqGrammar::default();
        let list = |g: &mut SeqGrammar, item: SeqAtom| {
            g.anonymous(SeqAtom::Group(vec![
                item.clone(),
                SeqAtom::star(SeqAtom::Group(vec![SeqAtom::lit(","), item])),
            ]))
        };
        let user = hole(
            &mut g,
            None,
            Lexeme::Free,
            Some(column("procs", "user", &[], &[])),
        );
        let users = list(&mut g, user);
        let pid = hole(
            &mut g,
            None,
            Lexeme::Int,
            Some(column("procs", "pid", &["user"], &[])),
        );
        let pids = list(&mut g, pid);
        let letter = hole(
            &mut g,
            None,
            Lexeme::OneOf("auxefl".chars().map(String::from).collect()),
            None,
        );
        let bundle = g.anonymous(SeqAtom::plus(letter));
        let g = Arc::new(g);
        let unix = extern_(
            "ps",
            vec![
                flag("-e", None, false),
                flag("-f", None, false),
                flag("-u", None, true),
                flag("-p", None, true),
            ],
            vec![(2, chars(users)), (3, chars(pids))],
            ExternMeta::default(),
            &g,
        );
        let bsd = extern_(
            "ps",
            vec![
                Slot::valued("bundle", SlotKind::Optional),
                Slot::valued("pids", SlotKind::Rest),
            ],
            vec![(0, chars(bundle)), (1, column("procs", "pid", &[], &[]))],
            ExternMeta::default(),
            &g,
        );
        Shelf {
            specs: vec![unix, bsd],
            ..Shelf::default()
        }
        .table(
            "procs",
            &["pid", "user", "name"],
            &[
                &["1", "root", "init"],
                &["42", "alice", "vim"],
                &["43", "alice", "zsh"],
                &["77", "bob", "top"],
            ],
        )
    }

    /// Two `extern ps` are two readings, both live until the line rules one out; `-u` narrows
    /// the pids `-p` offers, by list membership.
    #[test]
    fn ps_readings_and_list_joins() {
        let shelf = ps();
        assert_eq!(shelf.offered("ps -u alice -p ⌶"), ["42", "43"]);
        assert_eq!(shelf.offered("ps -u alice,bob -p ⌶"), ["42", "43", "77"]);
        assert_eq!(shelf.offered("ps -u bob -p 1,⌶"), ["77"]);
        assert_eq!(shelf.offered("ps aux ⌶"), ["1", "42", "43", "77"]);
        assert!(shelf.offered("ps au⌶").contains(&"x".to_owned()));
        let why = shelf.why("ps -⌶");
        assert!(why.contains(&"reading=1/2".to_owned()), "{why:?}");
        assert!(
            why.contains(&"offer=-e edited=\"ps -e\"".to_owned()),
            "{why:?}"
        );
    }

    fn iptables(last_wins: bool) -> Shelf {
        let g = Arc::new(SeqGrammar::default());
        let mut parent_meta = ExternMeta::default();
        if last_wins {
            // Named by its long spelling; the sections key it by its short one.
            parent_meta.last_wins.push("--match".into());
        }
        let parent = extern_(
            "iptables",
            vec![
                flag("--append", Some("-A"), true),
                Slot {
                    once: false,
                    ..flag("--match", Some("-m"), true)
                },
                flag("--protocol", Some("-p"), true),
            ],
            Vec::new(),
            parent_meta,
            &g,
        );
        let section = |value: &str, slots: Vec<Slot>, domains| {
            let meta = ExternMeta {
                keys: vec![RouteKey::Flag {
                    name: "-m".into(),
                    value: Some(value.into()),
                }],
                ..ExternMeta::default()
            };
            extern_("iptables", slots, domains, meta, &g)
        };
        let state = section(
            "state",
            vec![flag("--state", None, true)],
            vec![(0, words(&["NEW", "ESTABLISHED"]))],
        );
        let comment = section("comment", vec![flag("--comment", None, true)], Vec::new());
        Shelf {
            specs: vec![parent, state, comment],
            ..Shelf::default()
        }
    }

    /// Flag-keyed sections open with their flag's value and add their flags to the parent's;
    /// with `@last-wins`, a later value replaces the earlier section.
    #[test]
    fn iptables_sections_accumulate_or_replace() {
        let cumulative = iptables(false);
        let offered = cumulative.offered("iptables -A INPUT -m state -m comment --⌶");
        assert!(
            offered.contains(&"--state".to_owned()) && offered.contains(&"--comment".to_owned())
        );
        assert_eq!(
            cumulative.offered("iptables -m state --state ⌶"),
            ["ESTABLISHED", "NEW"]
        );
        assert_eq!(cumulative.offered("iptables -m ⌶"), ["comment", "state"]);
        let why = cumulative.why("iptables -m state --st⌶");
        assert!(
            why.contains(&"section=iptables -m state".to_owned()),
            "{why:?}"
        );

        let replacing = iptables(true);
        let offered = replacing.offered("iptables -A INPUT -m state -m comment --⌶");
        assert!(
            !offered.contains(&"--state".to_owned()) && offered.contains(&"--comment".to_owned())
        );
    }

    /// A reading whose rules the line breaks, or whose sequence a finished word only begins,
    /// is ruled out.
    #[test]
    fn readings_are_ruled_out_by_rules_and_unfinished_values() {
        let mut g = SeqGrammar::default();
        let host = hole(&mut g, Some("host"), Lexeme::Free, None);
        let port = hole(&mut g, Some("port"), Lexeme::Int, None);
        let target = g.anonymous(SeqAtom::Group(vec![host, SeqAtom::lit(":"), port]));
        let g = Arc::new(g);
        let mut strict = extern_(
            "net",
            vec![
                flag("-a", None, false),
                flag("-b", None, false),
                flag("-x", None, false),
                Slot::valued("file", SlotKind::Optional),
            ],
            vec![(3, Domain::Path)],
            ExternMeta::default(),
            &g,
        );
        strict.add_rule(Rule::new(RuleKind::AtMostOne, vec![0, 1]));
        let target_reading = extern_(
            "net",
            vec![
                flag("-a", None, false),
                flag("-b", None, false),
                Slot::valued("target", SlotKind::Optional),
                flag("-y", None, false),
            ],
            vec![(2, chars(target))],
            ExternMeta::default(),
            &g,
        );
        let shelf = Shelf {
            specs: vec![strict, target_reading],
            ..Shelf::default()
        };
        // `-a -b` breaks the first reading's rule: only the second's options remain.
        assert_eq!(shelf.offered("net -a -b -⌶"), ["-y"]);
        // `host:` only begins a target: the second reading is out; the first offers `-x`, its
        // rule blocking `-b`.
        assert_eq!(shelf.offered("net -a -⌶ host:"), ["-x"]);
    }

    /// Routes bind by alias and by a unique prefix, and an alias provider expands a word.
    #[test]
    fn routes_bind_by_alias_prefix_and_expansion() {
        let g = Arc::new(SeqGrammar::default());
        let tmux = extern_(
            "tmux",
            vec![flag("-L", None, true)],
            Vec::new(),
            ExternMeta {
                prefix_match: true,
                ..ExternMeta::default()
            },
            &g,
        );
        let neww = extern_(
            "tmux new-window",
            vec![flag("-d", None, false)],
            Vec::new(),
            ExternMeta {
                aliases: vec!["neww".into()],
                ..ExternMeta::default()
            },
            &g,
        );
        let git = extern_(
            "git",
            vec![flag("-C", None, true)],
            Vec::new(),
            ExternMeta {
                expand: Some(provider_id("git-aliases")),
                ..ExternMeta::default()
            },
            &g,
        );
        let checkout = extern_(
            "git checkout",
            vec![Slot::valued("branch", SlotKind::Optional)],
            vec![(0, words(&["main", "dev"]))],
            ExternMeta::default(),
            &g,
        );
        let mut shelf = Shelf {
            specs: vec![tmux, neww, git, checkout],
            ..Shelf::default()
        };
        shelf.expansions.insert("co", vec!["checkout".into()]);
        assert_eq!(shelf.offered("tmux neww -⌶"), ["-d"]);
        assert_eq!(shelf.offered("tmux new-w -⌶"), ["-d"]);
        assert_eq!(shelf.offered("git co m⌶"), ["main"]);
    }

    /// `-Wl,<args>: list<ld>`: the words after `-Wl,` are a command line of `ld`.
    #[test]
    fn argv_of_completes_a_command_line_inside_a_word() {
        let mut g = SeqGrammar::default();
        let args = hole(
            &mut g,
            Some("args"),
            Lexeme::Free,
            Some(Domain::ArgvOf {
                command: "ld".into(),
                split: ",".into(),
            }),
        );
        let wl = g.anonymous(SeqAtom::Group(vec![SeqAtom::lit("-Wl,"), args]));
        let g = Arc::new(g);
        let gcc = extern_(
            "gcc",
            vec![Slot {
                glued: Some(wl),
                ..flag("-Wl", None, false)
            }],
            Vec::new(),
            ExternMeta::default(),
            &g,
        );
        let ld = extern_(
            "ld",
            vec![flag("--as-needed", None, false), flag("-rpath", None, true)],
            Vec::new(),
            ExternMeta::default(),
            &g,
        );
        let shelf = Shelf {
            specs: vec![gcc, ld],
            ..Shelf::default()
        };
        assert_eq!(shelf.offered("gcc -Wl,-rpath,/x,--as⌶"), ["--as-needed"]);
        let why = shelf.why("gcc -Wl,--as⌶");
        assert!(
            why.contains(&"offer=--as-needed edited=\"gcc -Wl,--as-needed\"".to_owned()),
            "{why:?}"
        );
    }

    /// `-std=<std>` completes inside its own word; the hole of `"-c:<stream>"` narrows the value
    /// in the word after it.
    #[test]
    fn glued_spellings_complete_inside_and_after_their_word() {
        let mut g = SeqGrammar::default();
        let std = hole(
            &mut g,
            Some("std"),
            Lexeme::OneOf(vec!["c11".into(), "c17".into()]),
            None,
        );
        let standard = g.anonymous(SeqAtom::Group(vec![SeqAtom::lit("-std="), std]));
        let stream = hole(
            &mut g,
            Some("stream"),
            Lexeme::OneOf(vec!["v".into(), "a".into()]),
            None,
        );
        let codec = g.anonymous(SeqAtom::Group(vec![SeqAtom::lit("-c:"), stream]));
        let g = Arc::new(g);
        let slots = vec![
            Slot {
                glued: Some(standard),
                ..flag("-std", None, false)
            },
            Slot {
                glued: Some(codec),
                ..flag("-c", None, true)
            },
        ];
        let domains = vec![(1, column("codecs", "codec", &["stream"], &[]))];
        let shelf = Shelf {
            specs: vec![extern_("enc", slots, domains, ExternMeta::default(), &g)],
            ..Shelf::default()
        }
        .table(
            "codecs",
            &["stream", "codec"],
            &[&["v", "libx264"], &["a", "aac"]],
        );
        assert_eq!(shelf.offered("enc -std=c⌶"), ["c11", "c17"]);
        assert_eq!(shelf.offered("enc -c:⌶"), ["a", "v"]);
        assert_eq!(shelf.offered("enc -c:a ⌶"), ["aac"]);
    }

    /// `@dbx-clusters.cluster_id(state: TERMINATED)`: the provider's parameters bind by name to
    /// the parent route's options, a negated switch giving `false`, and a fixed cell narrows.
    #[test]
    fn provider_parameters_bind_to_parent_routes_and_fixed_cells_narrow() {
        let g = Arc::new(SeqGrammar::default());
        let root = extern_(
            "databricks",
            vec![
                flag("--profile", Some("-p"), true),
                flag("--archived", None, false),
                Slot {
                    negated_of: Some(1),
                    ..flag("--no-archived", None, false)
                },
            ],
            Vec::new(),
            ExternMeta::default(),
            &g,
        );
        let clusters = Domain::Table(TableDomain {
            fixed: vec![("state".into(), "TERMINATED".into())],
            ..table_column("dbx-clusters", "cluster_id", &[], &["profile", "archived"])
        });
        let start = extern_(
            "databricks clusters start",
            vec![Slot::valued("cluster_id", SlotKind::Required)],
            vec![(0, clusters)],
            ExternMeta::default(),
            &g,
        );
        let shelf = Shelf {
            specs: vec![root, start],
            ..Shelf::default()
        }
        .table(
            "dbx-clusters profile=work archived=false",
            &["cluster_id", "state"],
            &[
                &["c1", "TERMINATED"],
                &["c2", "RUNNING"],
                &["c3", "TERMINATED"],
            ],
        );
        assert_eq!(
            shelf.offered("databricks --profile work --no-archived clusters start ⌶"),
            ["c1", "c3"]
        );
        assert!(shelf.offered("databricks clusters start ⌶").is_empty());
    }

    /// Options need not begin with `-`: `+<toolchain>` (cargo +nightly), `+sb`, `/MIR`; a word
    /// starting so that names none is still an operand.
    #[test]
    fn options_may_begin_with_other_punctuation() {
        let mut g = SeqGrammar::default();
        let toolchain = hole(
            &mut g,
            Some("toolchain"),
            Lexeme::Free,
            Some(words(&["nightly", "stable"])),
        );
        let plus = g.anonymous(SeqAtom::Group(vec![SeqAtom::lit("+"), toolchain]));
        let g = Arc::new(g);
        let cargo = extern_(
            "cargo",
            vec![
                Slot {
                    glued: Some(plus),
                    ..flag("+toolchain", None, false)
                },
                flag("--verbose", Some("-v"), false),
            ],
            Vec::new(),
            ExternMeta::default(),
            &g,
        );
        let build = extern_(
            "cargo build",
            vec![flag("--release", None, false)],
            Vec::new(),
            ExternMeta::default(),
            &g,
        );
        let robocopy = extern_(
            "robocopy",
            vec![
                flag("/MIR", None, false),
                flag("/E", None, false),
                Slot::valued("source", SlotKind::Optional),
            ],
            vec![(2, words(&["/src", "C:\\data"]))],
            ExternMeta::default(),
            &g,
        );
        let shelf = Shelf {
            specs: vec![cargo, build, robocopy],
            ..Shelf::default()
        };
        assert_eq!(shelf.offered("cargo +ni⌶"), ["nightly"]);
        assert_eq!(shelf.offered("cargo +nightly b⌶"), ["build"]);
        assert_eq!(shelf.offered("cargo -⌶"), ["--verbose", "-v"]);
        assert_eq!(shelf.offered("robocopy /M⌶"), ["/MIR"]);
        assert_eq!(shelf.offered("robocopy /⌶"), ["/E", "/MIR", "/src"]);
        assert_eq!(shelf.offered("robocopy /MIR /s⌶"), ["/src"]);
    }

    /// A section's sequences come from its own grammar: their ids move into the reading's.
    #[test]
    fn sections_bring_their_own_sequences() {
        let mut parent_g = SeqGrammar::default();
        let port = hole(&mut parent_g, Some("port"), Lexeme::Int, None);
        let port = parent_g.anonymous(port);
        let parent_g = Arc::new(parent_g);
        let parent = extern_(
            "fw",
            vec![
                Slot {
                    once: false,
                    ..flag("--match", Some("-m"), true)
                },
                flag("--port", None, true),
            ],
            vec![(1, chars(port))],
            ExternMeta::default(),
            &parent_g,
        );
        let mut section_g = SeqGrammar::default();
        let state = hole(
            &mut section_g,
            Some("state"),
            Lexeme::OneOf(vec!["NEW".into(), "RELATED".into()]),
            None,
        );
        let states = section_g.anonymous(SeqAtom::Group(vec![
            state.clone(),
            SeqAtom::star(SeqAtom::Group(vec![SeqAtom::lit(","), state])),
        ]));
        let meta = ExternMeta {
            keys: vec![RouteKey::Flag {
                name: "-m".into(),
                value: Some("state".into()),
            }],
            ..ExternMeta::default()
        };
        let section = extern_(
            "fw",
            vec![flag("--state", None, true)],
            vec![(0, chars(states))],
            meta,
            &Arc::new(section_g),
        );
        let shelf = Shelf {
            specs: vec![parent, section],
            ..Shelf::default()
        };
        assert_eq!(
            shelf.offered("fw -m state --state NEW,⌶"),
            ["NEW", "RELATED"]
        );
        assert_eq!(shelf.offered("fw -m state --port 2⌶"), Vec::<String>::new());
    }

    /// A list parameter takes every value the line gives it; a switch and its negation give
    /// only the last written.
    #[test]
    fn parameters_take_every_value_and_the_last_switch() {
        let mut g = SeqGrammar::default();
        let key = hole(
            &mut g,
            Some("key"),
            Lexeme::Free,
            Some(column("jq-keys", "key", &[], &["files", "raw"])),
        );
        let filter = g.anonymous(SeqAtom::Group(vec![SeqAtom::lit("."), key]));
        let g = Arc::new(g);
        let slots = vec![
            flag("--raw", None, false),
            Slot {
                negated_of: Some(0),
                ..flag("--no-raw", None, false)
            },
            Slot::valued("filter", SlotKind::Required),
            Slot::valued("files", SlotKind::Rest),
        ];
        let shelf = Shelf {
            specs: vec![extern_(
                "jq",
                slots,
                vec![(2, chars(filter)), (3, Domain::Path)],
                ExternMeta::default(),
                &g,
            )],
            ..Shelf::default()
        }
        .table("jq-keys files=a.json,b.json", &["key"], &[&["both"]])
        .table("jq-keys files=a.json raw=false", &["key"], &[&["cooked"]])
        .table("jq-keys files=a.json raw=true", &["key"], &[&["raw"]]);
        assert_eq!(shelf.offered("jq .⌶ a.json b.json"), ["both"]);
        assert_eq!(shelf.offered("jq --raw --no-raw .⌶ a.json"), ["cooked"]);
        assert_eq!(shelf.offered("jq --no-raw --raw .⌶ a.json"), ["raw"]);
    }

    /// `--arg*: [name: string, value: string@[…]]`: the words an option takes are read by a
    /// words sequence, and what they bind reaches the call's providers.
    #[test]
    fn options_taking_several_words_read_them_as_a_sequence() {
        let mut g = SeqGrammar::default();
        let name = hole(&mut g, Some("name"), Lexeme::Free, None);
        let value = hole(
            &mut g,
            Some("value"),
            Lexeme::Free,
            Some(words(&["on", "off"])),
        );
        let pair = g.anonymous(SeqAtom::Group(vec![name, value]));
        let g = Arc::new(g);
        let slots = vec![
            Slot {
                once: false,
                values: crate::spec::Values::Words(2),
                ..flag("--arg", None, true)
            },
            Slot::valued("query", SlotKind::Optional),
        ];
        let domains = vec![
            (
                0,
                Domain::Sequence {
                    id: pair,
                    granularity: Granularity::Words,
                },
            ),
            (1, column("vars", "var", &[], &["name"])),
        ];
        let shelf = Shelf {
            specs: vec![extern_("tool", slots, domains, ExternMeta::default(), &g)],
            ..Shelf::default()
        }
        .table("vars name=a,b", &["var"], &[&["$a"], &["$b"]]);
        assert_eq!(shelf.offered("tool --arg color o⌶"), ["off", "on"]);
        assert_eq!(shelf.offered("tool --arg a on --arg b off ⌶"), ["$a", "$b"]);
    }

    /// `-filter_complex [0:v]scale[small];[small]crop[out] -map [⌶`: labels declared in a
    /// named type's unnamed ledger holes, in another word or earlier in the same one; using a
    /// label does not consume it, only `--consume` does.
    #[test]
    fn ledger_labels_come_from_named_types_and_the_word_at_the_cursor() {
        let mut g = SeqGrammar::default();
        let ledger = |op| {
            Some(Domain::Ledger {
                name: "pads".into(),
                op,
            })
        };
        let input = hole(&mut g, None, Lexeme::Free, ledger(LedgerOp::Available));
        let output = hole(&mut g, None, Lexeme::Free, ledger(LedgerOp::Declare));
        let chain = g.declare("ff-chain");
        g.define(
            chain,
            SeqAtom::Group(vec![
                SeqAtom::star(SeqAtom::Group(vec![
                    SeqAtom::lit("["),
                    input.clone(),
                    SeqAtom::lit("]"),
                ])),
                SeqAtom::Text,
                SeqAtom::star(SeqAtom::Group(vec![
                    SeqAtom::lit("["),
                    output,
                    SeqAtom::lit("]"),
                ])),
            ]),
        );
        let graph = g.declare("ff-graph");
        g.define(
            graph,
            SeqAtom::Group(vec![
                SeqAtom::TypeRef(chain),
                SeqAtom::star(SeqAtom::Group(vec![
                    SeqAtom::lit(";"),
                    SeqAtom::TypeRef(chain),
                ])),
            ]),
        );
        let map = g.anonymous(SeqAtom::Group(vec![
            SeqAtom::lit("["),
            input,
            SeqAtom::lit("]"),
        ]));
        let g = Arc::new(g);
        let slots = vec![
            flag("-filter_complex", None, true),
            Slot {
                once: false,
                ..flag("-map", None, true)
            },
            Slot {
                once: false,
                ..flag("-drop", None, true)
            },
        ];
        let domains = vec![
            (0, chars(graph)),
            (1, chars(map)),
            (
                2,
                Domain::Ledger {
                    name: "pads".into(),
                    op: LedgerOp::Consume,
                },
            ),
        ];
        let shelf = Shelf {
            specs: vec![extern_("ffmpeg", slots, domains, ExternMeta::default(), &g)],
            ..Shelf::default()
        };
        let graph = "-filter_complex [0:v]scale[small];[small]crop[out]";
        assert_eq!(
            shelf.offered(&format!("ffmpeg {graph} -map [⌶")),
            ["out", "small"]
        );
        assert_eq!(
            shelf.offered(&format!("ffmpeg {graph} -drop small -map [⌶")),
            ["out"]
        );
        assert_eq!(
            shelf.offered("ffmpeg -filter_complex [0:v]scale[small];[⌶"),
            ["small"]
        );
    }

    /// Labels declared on the line and not yet consumed; a consuming slot offers them too.
    #[test]
    fn ledgers_offer_available_labels() {
        let g = Arc::new(SeqGrammar::default());
        let ledger = |op| Domain::Ledger {
            name: "pads".into(),
            op,
        };
        let spec = extern_(
            "mix",
            vec![
                Slot {
                    once: false,
                    ..flag("--declare", Some("-d"), true)
                },
                Slot {
                    once: false,
                    ..flag("--use", Some("-u"), true)
                },
            ],
            vec![
                (0, ledger(LedgerOp::Declare)),
                (1, ledger(LedgerOp::Consume)),
            ],
            ExternMeta::default(),
            &g,
        );
        let shelf = Shelf {
            specs: vec![spec],
            ..Shelf::default()
        };
        assert_eq!(shelf.offered("mix -d a -d b -u a -u ⌶"), ["b"]);
    }

    /// A rule says where it was written when it blocks an option.
    #[test]
    fn blocked_options_explain_the_group_that_blocks_them() {
        let g = Arc::new(SeqGrammar::default());
        let mut tar = extern_(
            "tar",
            vec![
                flag("--create", Some("-c"), false),
                flag("--extract", Some("-x"), false),
                flag("--verbose", Some("-v"), false),
            ],
            Vec::new(),
            ExternMeta::default(),
            &g,
        );
        tar.add_rule(
            Rule::new(RuleKind::ExactlyOne, vec![0, 1]).labelled("(--create | --extract)"),
        );
        let shelf = Shelf {
            specs: vec![tar],
            ..Shelf::default()
        };
        assert_eq!(shelf.offered("tar --create --⌶"), ["--verbose"]);
        let why = shelf.why("tar --create --⌶");
        assert!(
            why.contains(
                &"blocked=--extract rule=exactly-one(--create) by=(--create | --extract)"
                    .to_owned()
            ),
            "{why:?}"
        );
    }

    /// `(command --until [";"] --repeat)`: after `;` the words are another call of the same
    /// command, routed to its subcommands again.
    #[test]
    fn repeated_command_lists_route_each_call() {
        let g = Arc::new(SeqGrammar::default());
        let until = vec![crate::spec::Terminator {
            word: ";".into(),
            after: None,
        }];
        let tmux = extern_(
            "tmux",
            vec![
                flag("-L", None, true),
                Slot::valued("commands", SlotKind::Rest),
            ],
            vec![(
                1,
                Domain::Command {
                    until,
                    lazy: false,
                    repeat: true,
                },
            )],
            ExternMeta::default(),
            &g,
        );
        let neww = extern_(
            "tmux new-window",
            vec![flag("-d", None, false)],
            Vec::new(),
            ExternMeta {
                aliases: vec!["neww".into()],
                ..ExternMeta::default()
            },
            &g,
        );
        let splitw = extern_(
            "tmux split-window",
            vec![flag("-h", None, false)],
            Vec::new(),
            ExternMeta::default(),
            &g,
        );
        let shelf = Shelf {
            specs: vec![tmux, neww, splitw],
            ..Shelf::default()
        };
        assert_eq!(shelf.offered("tmux neww -d ; split-window -⌶"), ["-h"]);
        assert_eq!(
            shelf.offered("tmux neww ; ⌶"),
            ["new-window", "split-window"]
        );
        assert_eq!(shelf.offered("tmux neww -⌶ ; split-window"), ["-d"]);
    }

    /// Of several root readings, the one whose options reach furthest finds the subcommand,
    /// and a subcommand's `@alias` is not expanded by `@expand`.
    #[test]
    fn root_readings_and_aliases_before_expansion() {
        let g = Arc::new(SeqGrammar::default());
        let plain = extern_(
            "git",
            vec![flag("--version", None, false)],
            Vec::new(),
            ExternMeta {
                expand: Some(provider_id("git-aliases")),
                ..ExternMeta::default()
            },
            &g,
        );
        let global = extern_(
            "git",
            vec![flag("-C", None, true)],
            Vec::new(),
            ExternMeta {
                expand: Some(provider_id("git-aliases")),
                ..ExternMeta::default()
            },
            &g,
        );
        let switch = extern_(
            "git switch",
            vec![Slot::valued("branch", SlotKind::Optional)],
            vec![(0, words(&["main", "dev"]))],
            ExternMeta {
                aliases: vec!["sw".into()],
                ..ExternMeta::default()
            },
            &g,
        );
        let mut shelf = Shelf {
            specs: vec![plain, global, switch],
            ..Shelf::default()
        };
        shelf.expansions.insert("sw", vec!["stash".into()]);
        assert_eq!(shelf.offered("git -C repo switch m⌶"), ["main"]);
        assert_eq!(shelf.offered("git sw d⌶"), ["dev"]);
    }

    /// A source without a column offers its only column, the one named like the hole, or
    /// `value`, as a custom completer's records have.
    #[test]
    fn sources_without_a_column_offer_value() {
        let g = Arc::new(SeqGrammar::default());
        let bare = |provider: &str| {
            Domain::Table(TableDomain {
                column: None,
                ..table_column(provider, "", &[], &[])
            })
        };
        let tool = extern_(
            "tool",
            vec![
                flag("--mode", None, true),
                Slot::valued("branch", SlotKind::Optional),
            ],
            vec![(0, bare("modes")), (1, bare("refs"))],
            ExternMeta::default(),
            &g,
        );
        let shelf = Shelf {
            specs: vec![tool],
            ..Shelf::default()
        }
        .table(
            "modes",
            &["value", "description"],
            &[&["fast", "quick"], &["slow", "careful"]],
        )
        .table("refs", &["branch", "kind"], &[&["main", "branch"]]);
        assert_eq!(shelf.offered("tool --mode ⌶"), ["fast", "slow"]);
        assert_eq!(shelf.offered("tool ⌶"), ["main"]);
    }

    /// `find [...start: path, ...expr: find-expr]`: a word that is structure of the expression
    /// (`-type`) is no start path, and a word being typed that begins no option of the call
    /// begins the expression.
    #[test]
    fn words_rests_yield_to_structure() {
        let mut g = SeqGrammar::default();
        let start = hole(&mut g, Some("start"), Lexeme::Free, Some(Domain::Path));
        let SeqAtom::Hole(kind) = hole(
            &mut g,
            Some("type"),
            Lexeme::OneOf(vec!["f".into(), "d".into()]),
            None,
        ) else {
            unreachable!("a hole");
        };
        let ty = g.add_flag(SeqFlag {
            spelling: "-type".into(),
            value: Some(kind),
            description: None,
        });
        let rest = g.anonymous(SeqAtom::Group(vec![
            SeqAtom::star(start),
            SeqAtom::star(SeqAtom::Flag(ty)),
        ]));
        let g = Arc::new(g);
        let find = extern_(
            "find",
            vec![Slot::valued("start", SlotKind::Rest)],
            vec![(
                0,
                Domain::Sequence {
                    id: rest,
                    granularity: Granularity::Words,
                },
            )],
            ExternMeta::default(),
            &g,
        );
        let shelf = Shelf {
            specs: vec![find],
            ..Shelf::default()
        };
        assert_eq!(shelf.offered("find . -type ⌶"), ["d", "f"]);
        assert_eq!(shelf.offered("find -ty⌶"), ["-type"]);
    }
}
