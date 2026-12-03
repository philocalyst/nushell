//! Data-driven argv parsing profiles and single-pass argv scanner.
//!
//! Each CLI convention (`portable-v1`, `posix-v1`, `openssh-v1`, `ffmpeg-v1`, `single-dash-v1`,
//! `nushell-v1`) is a small const state table — never per-command branches. An `extern` needs no
//! profile: its spellings are inferred from its slots (exact spelling, then the longest declared
//! prefix family, then a cluster of one-letter options), `--` ends options unless it says
//! `@no-terminator`, and a command tail stops them unless it is lazy.

use crate::{
    earley::Granularity,
    grammar::{Alphabet, Input},
    spec::{Arity, Domain, SlotKind, Spec, Values},
};
use std::ops::Range;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Lexing {
    pub long_equals: bool,
    pub clusters: bool,
    pub terminator: bool,
    /// Negative numbers (`-5`) are values, not options (e.g. `nushell-v1`).
    pub numbers: bool,
    /// Negative numbers (`-10`) in option position are numeric options (e.g. `nice -10 git`).
    pub numbers_as_options: bool,
    /// `NAME=value` words before the first command/operand are assignments (`env`, `sudo`).
    pub assignments: bool,
    /// First non-dashed word is scanned as a bundled short-option cluster when all chars are known short options (`tar xvf`, `ps aux`).
    pub bundled_first: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Then {
    Positional(usize),
    Tail,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct State {
    pub name: &'static str,
    pub options: bool,
    pub terminator: Option<usize>,
    pub word: Then,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Profile {
    pub name: &'static str,
    pub lexing: Lexing,
    pub states: &'static [State],
}

const BASE_LEXING: Lexing = Lexing {
    long_equals: true,
    clusters: true,
    terminator: true,
    numbers: false,
    numbers_as_options: false,
    assignments: false,
    bundled_first: false,
};

/// GNU / portable default: `--opt=val`, short clusters `-abc`, `--`, intermixed options & args.
pub const PORTABLE: Profile = Profile {
    name: "portable-v1",
    lexing: BASE_LEXING,
    states: &[
        State {
            name: "options",
            options: true,
            terminator: Some(1),
            word: Then::Positional(0),
        },
        State {
            name: "operands",
            options: false,
            terminator: None,
            word: Then::Positional(1),
        },
    ],
};

/// POSIX strict: options stop at the first non-option word (`doas`, `timeout`, `watch`, `xargs`, `exec`).
pub const POSIX: Profile = Profile {
    name: "posix-v1",
    lexing: BASE_LEXING,
    states: &[
        State {
            name: "options",
            options: true,
            terminator: Some(1),
            word: Then::Positional(1),
        },
        State {
            name: "operands",
            options: false,
            terminator: None,
            word: Then::Positional(1),
        },
    ],
};

/// POSIX strict with `NAME=value` assignments before the command (`sudo`, `env`).
pub const POSIX_ASSIGN: Profile = Profile {
    name: "posix-assign-v1",
    lexing: Lexing {
        assignments: true,
        ..BASE_LEXING
    },
    states: POSIX.states,
};

/// POSIX strict where `-10` counts as a numeric option (`nice -10 git`).
pub const POSIX_NUMBERS: Profile = Profile {
    name: "posix-numbers-v1",
    lexing: Lexing {
        numbers_as_options: true,
        ..BASE_LEXING
    },
    states: POSIX.states,
};

/// Bundled-first-word options (`tar czf`, `ps aux`, `ar rcs`).
pub const BUNDLED: Profile = Profile {
    name: "bundled-v1",
    lexing: Lexing {
        bundled_first: true,
        ..BASE_LEXING
    },
    states: PORTABLE.states,
};

/// OpenSSH: options before and after destination; `--` or first plain word after destination starts
/// the remote script tail.
pub const OPENSSH: Profile = Profile {
    name: "openssh-v1",
    lexing: Lexing {
        long_equals: false,
        ..BASE_LEXING
    },
    states: &[
        State {
            name: "before-dest",
            options: true,
            terminator: Some(1),
            word: Then::Positional(2),
        },
        State {
            name: "literal-dest",
            options: false,
            terminator: None,
            word: Then::Positional(3),
        },
        State {
            name: "after-dest",
            options: true,
            terminator: Some(3),
            word: Then::Tail,
        },
        State {
            name: "tail",
            options: false,
            terminator: None,
            word: Then::Tail,
        },
    ],
};

/// FFmpeg / `find`-style single-dash long options (`-filter_complex`, `-exec`), no clusters, no `--`.
pub const FFMPEG: Profile = Profile {
    name: "ffmpeg-v1",
    lexing: Lexing {
        long_equals: false,
        clusters: false,
        terminator: false,
        ..BASE_LEXING
    },
    states: &[State {
        name: "options",
        options: true,
        terminator: None,
        word: Then::Positional(0),
    }],
};

pub const SINGLE_DASH: Profile = Profile {
    name: "single-dash-v1",
    ..FFMPEG
};

/// Nushell native calls: `--opt=val`, short clusters, negative numbers are values.
pub const NUSHELL: Profile = Profile {
    name: "nushell-v1",
    lexing: Lexing {
        numbers: true,
        ..BASE_LEXING
    },
    states: PORTABLE.states,
};

impl Profile {
    /// The profile a spec is scanned with: its own, or for an `extern` the portable one with the
    /// terminator and first-word bundles it declares.
    pub fn of(spec: &Spec) -> Self {
        if !spec.is_inferred() {
            return *spec.profile();
        }
        Self {
            lexing: Lexing {
                terminator: !spec.meta().no_terminator,
                bundled_first: spec.meta().bundle,
                ..PORTABLE.lexing
            },
            ..PORTABLE
        }
    }

    pub fn is_number(&self, s: &str) -> bool {
        self.lexing.numbers
            && s.strip_prefix('-')
                .is_some_and(|r| r.starts_with(|c: char| c.is_ascii_digit()))
    }

    pub fn is_number_option(&self, s: &str) -> bool {
        self.lexing.numbers_as_options
            && s.strip_prefix('-')
                .is_some_and(|r| !r.is_empty() && r.bytes().all(|b| b.is_ascii_digit()))
    }
}

pub fn profile(name: &str) -> Option<&'static Profile> {
    [
        &PORTABLE,
        &POSIX,
        &POSIX_ASSIGN,
        &POSIX_NUMBERS,
        &BUNDLED,
        &OPENSSH,
        &FFMPEG,
        &SINGLE_DASH,
        &NUSHELL,
    ]
    .into_iter()
    .find(|p| p.name == name)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Kind {
    Terminator,
    Option { slot: usize },
    Attached { slot: usize },
    Operand { slot: usize },
    Positional { slot: Option<usize> },
    Assignment,
    NumberOption,
    Tail { slot: usize },
    Body { slot: usize },
    Ends { slot: usize },
    Name,
    Unknown,
    Spread,
    Unproved,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Event {
    pub atom: usize,
    pub sub: Range<usize>,
    pub kind: Kind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Scan {
    pub from: usize,
    pub events: Vec<Event>,
    pub pending: Option<usize>,
    pub options_allowed_at_hole: bool,
}

impl Scan {
    /// Scan `words` starting at `from` with active cursor atom `hole`.
    /// Each word is `Some(text)` if statically known, `None` if dynamic, or `spread` flagged via `spreads`.
    pub fn of(
        spec: &Spec,
        words: &[Option<&str>],
        spreads: &[bool],
        from: usize,
        hole: usize,
    ) -> Self {
        let prof = &Profile::of(spec);
        let is_rest = |s: usize| spec.slots()[s].kind == SlotKind::Rest;
        // Positionals before a literal `--` in the signature, and after it.
        let (mut positionals, after_terminator): (Vec<usize>, Vec<usize>) = spec
            .positionals()
            .partition(|&s| !spec.slots()[s].post_terminator);
        let mut rest_slot = positionals.last().copied().filter(|&s| is_rest(s));

        let (mut state, mut pos) = (0usize, 0usize);
        // Words still owed to an option's value: a number of them, or (`None`) every word up to
        // the next option.
        let mut owed: Option<(usize, Option<usize>)> = None;
        let owe = |slot: usize| match spec.slots()[slot].values {
            Values::One => (slot, Some(1)),
            Values::Words(n) => (slot, Some(n.max(1))),
            Values::UntilOption => (slot, None),
        };
        let (mut unproved, mut tail, mut body) = (false, None::<usize>, None::<(usize, usize)>);
        let mut events = Vec::new();
        let mut options_allowed_at_hole = false;

        for atom in from..words.len() {
            let typing = atom == hole;
            let said = words[atom];
            let whole = 0..said.map_or(0, str::len);
            let mut push = |kind, sub: Range<usize>| events.push(Event { atom, sub, kind });

            if let Some(slot) = tail {
                // A lazy command still lets the call's known options bind among its words.
                let lazy = matches!(spec.domain(slot), Some(Domain::Command { lazy: true, .. }));
                if lazy && let Some((opt, left)) = owed {
                    owed = left.filter(|&n| n > 1).map(|n| (opt, Some(n - 1)));
                    push(Kind::Operand { slot: opt }, whole);
                    continue;
                }
                let known = (said.filter(|w| lazy && !typing && starts_option(spec, w)))
                    .and_then(|w| spelled(spec, prof, w));
                if let Some((parts, pend)) = known {
                    owed = pend.map(owe);
                    for (k, sub) in parts {
                        push(k, sub);
                    }
                } else {
                    push(Kind::Tail { slot }, whole);
                }
                continue;
            }
            if unproved {
                push(Kind::Unproved, whole);
                continue;
            }
            if spreads.get(atom).copied().unwrap_or(false) {
                unproved = true;
                push(Kind::Spread, whole);
                continue;
            }
            if let Some((slot, start)) = body {
                if let Some(Domain::Command { until, .. }) = spec.domain(slot) {
                    let body_words = &words[start..atom];
                    if !typing && said.is_some_and(|w| until.iter().any(|t| t.ends(w, body_words)))
                    {
                        body = None;
                        push(Kind::Ends { slot }, whole);
                    } else {
                        push(Kind::Body { slot }, whole);
                    }
                    continue;
                }
                body = None;
            }
            match owed {
                // `--files a b -x`: an option ends the words it takes.
                Some((_, None))
                    if said.is_some_and(|w| starts_option(spec, w) || is_leader(spec, w)) =>
                {
                    owed = None
                }
                Some((slot, None)) => {
                    push(Kind::Operand { slot }, whole);
                    continue;
                }
                Some((slot, Some(left))) => {
                    owed = (left > 1).then_some((slot, Some(left - 1)));
                    if matches!(spec.domain(slot), Some(Domain::Command { until, .. }) if !until.is_empty())
                    {
                        body = Some((slot, atom));
                        push(Kind::Body { slot }, whole);
                    } else {
                        push(Kind::Operand { slot }, whole);
                    }
                    continue;
                }
                None => {}
            }
            let st = prof.states[state];
            if typing {
                options_allowed_at_hole = st.options;
            }
            let positional = positionals.get(pos).or(rest_slot.as_ref());
            match said {
                Some("--") if prof.lexing.terminator && !typing && st.terminator.is_some() => {
                    state = st.terminator.unwrap_or(state);
                    if !after_terminator.is_empty() {
                        positionals = after_terminator.clone();
                        rest_slot = positionals.last().copied().filter(|&s| is_rest(s));
                        pos = 0;
                    }
                    push(Kind::Terminator, whole);
                }
                // `env -i - A=1 cmd`: lone `-` resets environment without ending option/assignment phase.
                Some("-") if prof.lexing.assignments && st.options && !typing => {
                    push(Kind::Terminator, whole);
                }
                // Typing `-` (or `+` where options begin so) at option position is starting an
                // option name, not a command/operand.
                Some(lead) if st.options && typing && is_leader(spec, lead) => {
                    push(Kind::Name, whole);
                }
                Some(opt) if st.options && prof.is_number_option(opt) => {
                    push(Kind::NumberOption, whole);
                }
                // A word starting like a non-dashed option (`/MIR`) that names none is an operand
                // (`/usr/bin`) unless it is being typed toward one.
                Some(opt)
                    if st.options
                        && starts_option(spec, opt)
                        && !prof.is_number(opt)
                        && (opt.starts_with('-')
                            || spelled(spec, prof, opt).is_some()
                            || (typing && spellings(spec).any(|sp| sp.starts_with(opt)))) =>
                {
                    match spelled(spec, prof, opt) {
                        Some((parts, pend)) => {
                            owed = pend.map(owe);
                            for (k, sub) in parts {
                                push(k, sub);
                            }
                        }
                        // A word being typed that begins no option of the call may begin a
                        // words sequence of the rest (`ffmpeg -i in.mkv -c:⌶`).
                        None if typing
                            && (spellings(spec).any(|sp| sp.starts_with(opt))
                                || !positional.is_some_and(|&s| reads_sequence(spec, s))) =>
                        {
                            push(Kind::Name, whole)
                        }
                        None if typing => {
                            let slot = *positional.expect("a words sequence");
                            tail = Some(slot);
                            push(Kind::Tail { slot }, whole);
                        }
                        None => match positional.filter(|&&s| starts_argv_tail(spec, s, opt)) {
                            Some(&slot) => {
                                tail = Some(slot);
                                push(Kind::Tail { slot }, whole);
                            }
                            None => {
                                unproved = true;
                                push(Kind::Unknown, whole);
                            }
                        },
                    }
                }
                Some(word) if prof.lexing.assignments && is_assignment(word) => {
                    // `NAME=value` ends options (so `-foo` after it belongs to the command)
                    // without consuming a positional slot.
                    if let Some(next) = st.terminator {
                        state = next;
                    }
                    push(Kind::Assignment, whole);
                }
                Some(word)
                    if prof.lexing.bundled_first
                        && atom == from
                        && !typing
                        && !word.is_empty()
                        && !word.starts_with('-')
                        && let Some((parts, pend)) = spelled_cluster(spec, word, 0) =>
                {
                    owed = pend.map(owe);
                    for (k, sub) in parts {
                        push(k, sub);
                    }
                }
                _ => match (st.word, typed_positional(spec, &positionals, pos, said)) {
                    (Then::Tail, _) => match rest_slot {
                        Some(slot) => {
                            tail = Some(slot);
                            push(Kind::Tail { slot }, whole);
                        }
                        None => push(Kind::Positional { slot: None }, whole),
                    },
                    (Then::Positional(_), Some(&slot)) if reads_words(spec, slot) => {
                        tail = Some(slot);
                        push(Kind::Tail { slot }, whole);
                    }
                    (Then::Positional(next), Some(&slot)) => {
                        // An optional positional the word did not fit is passed over.
                        pos = positionals.iter().position(|&s| s == slot).unwrap_or(pos);
                        pos += usize::from(!is_rest(slot));
                        state = next;
                        push(Kind::Positional { slot: Some(slot) }, whole);
                    }
                    (Then::Positional(next), None) => {
                        state = next;
                        push(Kind::Positional { slot: None }, whole);
                    }
                },
            }
        }
        Self {
            from,
            events,
            pending: owed.map(|(slot, _)| slot),
            options_allowed_at_hole,
        }
    }

    pub fn of_atom(&self, atom: usize) -> impl Iterator<Item = &Event> + '_ {
        self.events.iter().filter(move |e| e.atom == atom)
    }

    pub fn at(&self, atom: usize, byte_in_atom: usize) -> Option<&Event> {
        self.of_atom(atom)
            .filter(|e| e.sub.start <= byte_in_atom && byte_in_atom <= e.sub.end)
            .last()
    }

    pub fn tail_start(&self) -> Option<usize> {
        self.events
            .iter()
            .find(|e| matches!(e.kind, Kind::Tail { .. }))
            .map(|e| e.atom)
    }
}

pub fn is_dashed(s: &str) -> bool {
    s.len() > 1 && s.starts_with('-')
}

/// How an option of `spec` may be spelled: its names and the literal a glued spelling begins
/// with (`-I` of `-I<dir>`, `+` of `+<toolchain>`).
pub fn spellings(spec: &Spec) -> impl Iterator<Item = &str> + '_ {
    (spec.slots().iter())
        .filter(|slot| slot.kind == SlotKind::Option)
        .flat_map(|slot| {
            let lead = slot
                .glued
                .and_then(|id| spec.sequences().leading_literal(id));
            [Some(slot.name.as_str()), slot.short.as_deref(), lead]
        })
        .flatten()
}

/// Whether an option of `spec` may begin with `c`: `-`, or for an `extern` the punctuation
/// another declared spelling begins with (`+sb`, `/MIR`, `+<toolchain>`).
fn leads_options(spec: &Spec, c: char) -> bool {
    c == '-'
        || (spec.is_inferred()
            && !c.is_alphanumeric()
            && spellings(spec).any(|sp| sp.starts_with(c)))
}

/// Whether `word` is spelled like an option of `spec`: a dashed word, or one beginning with what
/// another of its declared spellings begins with.
pub fn starts_option(spec: &Spec, word: &str) -> bool {
    let mut chars = word.chars();
    chars.next().is_some_and(|c| leads_options(spec, c)) && chars.next().is_some()
}

/// Whether `word` is only what begins an option of `spec` (`-`, `+`).
pub fn is_leader(spec: &Spec, word: &str) -> bool {
    let mut chars = word.chars();
    chars.next().is_some_and(|c| leads_options(spec, c)) && chars.next().is_none()
}

pub fn spelling_of(s: &str) -> &str {
    match s.split_once('=') {
        Some((name, _)) if s.starts_with("--") => name,
        _ => s,
    }
}

type Spelled = (Vec<(Kind, Range<usize>)>, Option<usize>);

/// The positional `word` goes to: the next one, unless it is an optional one written with a type
/// the word does not fit, followed by a tail (`nice adjustment?: int ...command`), which is then
/// passed over.
fn typed_positional<'p>(
    spec: &Spec,
    positionals: &'p [usize],
    pos: usize,
    word: Option<&str>,
) -> Option<&'p usize> {
    let rest = positionals
        .last()
        .filter(|&&s| spec.slots()[s].kind == SlotKind::Rest);
    let mut at = pos;
    while spec.is_inferred()
        && let (Some(&slot), Some(word)) = (positionals.get(at), word)
        && spec.slots()[slot].kind == SlotKind::Optional
        && (positionals.get(at + 1)).is_some_and(|&next| reads_words(spec, next))
        && !fits_type(spec, slot, word)
    {
        at += 1;
    }
    positionals.get(at).or(rest)
}

/// Whether `word` is of the type `slot` is written with, where the type says.
fn fits_type(spec: &Spec, slot: usize, word: &str) -> bool {
    match spec.domain(slot) {
        Some(Domain::Words(items)) => items.iter().any(|i| i.value == word),
        Some(Domain::Sequence {
            id,
            granularity: Granularity::Chars,
        }) => (spec.sequences().parse(*id, Input::Chars(word), None)).is_ok_and(|p| p.complete),
        _ => true,
    }
}

/// An `extern`'s option spelled with holes glued on (`-I<dir>`, `-std=<std>`): the one whose
/// leading literal is the longest prefix of `s`.
fn spelled_glued(spec: &Spec, s: &str) -> Option<Spelled> {
    let (slot, lead) = (spec.slots().iter().enumerate())
        .filter_map(|(i, slot)| Some((i, spec.sequences().leading_literal(slot.glued?)?)))
        .filter(|(_, lead)| s.starts_with(lead))
        .max_by_key(|(_, lead)| lead.len())?;
    // What follows the spelling, even nothing yet, is the glued part (`-c:` awaits a stream).
    let parts = vec![
        (Kind::Option { slot }, 0..lead.len()),
        (Kind::Attached { slot }, lead.len()..s.len()),
    ];
    let waits = (spec.slots()[slot].arity == Arity::Value).then_some(slot);
    Some((parts, waits))
}

/// An `extern`'s long option named by a unique prefix (`@prefix`).
fn spelled_prefix(spec: &Spec, s: &str) -> Option<Spelled> {
    let name = spelling_of(s);
    let mut matching = (0..spec.slots().len()).filter(|&i| {
        let slot = &spec.slots()[i];
        slot.kind == SlotKind::Option && slot.name.starts_with("--") && slot.name.starts_with(name)
    });
    let slot = match (matching.next(), matching.next()) {
        (Some(only), None) if name.len() > 2 => only,
        _ => return None,
    };
    let arity = spec.slots()[slot].arity;
    let mut parts = vec![(Kind::Option { slot }, 0..name.len())];
    if name.len() < s.len() {
        if arity == Arity::Switch {
            return None;
        }
        parts.push((Kind::Attached { slot }, name.len() + 1..s.len()));
        return Some((parts, None));
    }
    Some((parts, (arity == Arity::Value).then_some(slot)))
}

fn spelled(spec: &Spec, prof: &Profile, s: &str) -> Option<Spelled> {
    let takes = |slot: usize| spec.slots()[slot].arity;
    // `--name=value`; an unknown name may still be a prefix or a glued spelling (`--foo=<x>`).
    if prof.lexing.long_equals
        && s.starts_with("--")
        && let Some((name, _)) = s.split_once('=')
        && let Some(slot) = spec
            .option(name)
            .filter(|&s| spec.slots()[s].glued.is_none())
    {
        return (takes(slot) != Arity::Switch).then(|| {
            (
                vec![
                    (Kind::Option { slot }, 0..name.len()),
                    (Kind::Attached { slot }, name.len() + 1..s.len()),
                ],
                None,
            )
        });
    }
    if let Some(slot) = spec.option(s) {
        let waits = (takes(slot) == Arity::Value).then_some(slot);
        return Some((vec![(Kind::Option { slot }, 0..s.len())], waits));
    }
    if spec.is_inferred() {
        if let Some(found) = spelled_glued(spec, s) {
            return Some(found);
        }
        if spec.meta().prefix_match
            && s.starts_with("--")
            && let Some(found) = spelled_prefix(spec, s)
        {
            return Some(found);
        }
    }
    if !prof.lexing.clusters || s.starts_with("--") {
        return None;
    }
    spelled_cluster(spec, s, 1)
}

fn spelled_cluster(spec: &Spec, s: &str, skip_bytes: usize) -> Option<Spelled> {
    let takes = |slot: usize| spec.slots()[slot].arity;
    let mut out = Vec::new();
    for (rel, ch) in s[skip_bytes..].char_indices() {
        let at = skip_bytes + rel;
        let end = at + ch.len_utf8();
        let mut buf = [0u8; 5];
        buf[0] = b'-';
        let len = ch.encode_utf8(&mut buf[1..]).len() + 1;
        let short = std::str::from_utf8(&buf[..len]).ok()?;
        let slot = spec.option(short)?;
        let start = if at == skip_bytes { 0 } else { at };
        out.push((Kind::Option { slot }, start..end));
        if takes(slot) == Arity::Switch {
            continue;
        }
        if end < s.len() {
            out.push((Kind::Attached { slot }, end..s.len()));
            return Some((out, None));
        }
        let waits = (takes(slot) == Arity::Value).then_some(slot);
        return Some((out, waits));
    }
    (!out.is_empty()).then_some((out, None))
}

pub fn is_assignment(word: &str) -> bool {
    word.split_once('=').is_some_and(|(name, _)| {
        !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    })
}

fn reads_words(spec: &Spec, slot: usize) -> bool {
    if spec.slots()[slot].kind != SlotKind::Rest {
        return false;
    }
    match spec.domain(slot) {
        Some(Domain::Command { .. } | Domain::Script { .. }) => true,
        Some(Domain::Grammar { grammar, .. }) => grammar.alphabet() == Alphabet::Argv,
        Some(Domain::Sequence { granularity, .. }) => *granularity == Granularity::Words,
        _ => false,
    }
}

/// Whether rest `slot` reads its words with a sequence.
fn reads_sequence(spec: &Spec, slot: usize) -> bool {
    spec.slots()[slot].kind == SlotKind::Rest
        && matches!(
            spec.domain(slot),
            Some(Domain::Sequence {
                granularity: Granularity::Words,
                ..
            })
        )
}

fn starts_argv_tail(spec: &Spec, slot: usize, word: &str) -> bool {
    if spec.slots()[slot].kind != SlotKind::Rest {
        return false;
    }
    match spec.domain(slot) {
        Some(Domain::Grammar { grammar, .. }) => {
            grammar.alphabet() == Alphabet::Argv && grammar.can_start(word)
        }
        // `find . -name x`: a sequence of words may begin with a dashed word of its own.
        Some(Domain::Sequence {
            id,
            granularity: Granularity::Words,
        }) => (spec
            .sequences()
            .parse(*id, Input::Words(&[Some(word)]), None))
        .is_ok_and(|p| p.viable),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        earley::{Hole, Lexeme, SeqAtom, SeqGrammar},
        spec::{ExternMeta, Slot, Terminator},
    };
    use std::sync::Arc;

    /// Each event as `atom:kind(slot name)[sub]`.
    fn events(spec: &Spec, line: &[&str], hole: usize) -> Vec<String> {
        let words: Vec<Option<&str>> = line.iter().map(|w| Some(*w)).collect();
        let scan = Scan::of(spec, &words, &vec![false; words.len()], 1, hole);
        let name = |slot: usize| spec.slots()[slot].name.clone();
        (scan.events.iter())
            .map(|e| {
                let kind = match e.kind {
                    Kind::Option { slot } => format!("opt({})", name(slot)),
                    Kind::Attached { slot } => format!("att({})", name(slot)),
                    Kind::Operand { slot } => format!("val({})", name(slot)),
                    Kind::Positional { slot: Some(slot) } => format!("pos({})", name(slot)),
                    Kind::Tail { slot } => format!("tail({})", name(slot)),
                    other => format!("{other:?}"),
                };
                format!("{}:{kind}{:?}", e.atom, e.sub)
            })
            .collect()
    }

    fn compiler() -> Spec {
        let mut g = SeqGrammar::default();
        let dir = g.add_hole(Hole::new(Some("dir"), Lexeme::Free));
        let std = g.add_hole(Hole::new(
            Some("std"),
            Lexeme::OneOf(vec!["c11".into(), "c17".into()]),
        ));
        let include = g.anonymous(SeqAtom::Group(vec![SeqAtom::lit("-I"), SeqAtom::Hole(dir)]));
        let standard = g.anonymous(SeqAtom::Group(vec![
            SeqAtom::lit("-std="),
            SeqAtom::Hole(std),
        ]));
        let glued = |name: &str, rule| Slot {
            glued: Some(rule),
            ..Slot::option(name, None, false)
        };
        let slots = vec![
            Slot {
                once: false,
                ..glued("-I", include)
            },
            glued("-std", standard),
            Slot::option("--verbose", Some("-v".into()), false),
            Slot {
                values: Values::UntilOption,
                ..Slot::option("--files", None, true)
            },
            Slot {
                values: Values::Words(2),
                ..Slot::option("--arg", None, true)
            },
            Slot::valued("source", SlotKind::Required),
            Slot {
                post_terminator: true,
                ..Slot::valued("args", SlotKind::Rest)
            },
        ];
        let meta = ExternMeta {
            prefix_match: true,
            ..ExternMeta::default()
        };
        Spec::of_extern(vec!["cc".into()], slots, meta, Arc::new(g))
    }

    #[test]
    fn extern_spellings_are_inferred_from_slots() {
        let spec = compiler();
        let line = [
            "cc", "-Iinc", "-std=c11", "--verb", "--files", "a", "b", "-v", "--arg", "k", "v",
            "x.c", "--", "-z",
        ];
        assert_eq!(
            events(&spec, &line, 13),
            [
                "1:opt(-I)0..2",
                "1:att(-I)2..5",
                "2:opt(-std)0..5",
                "2:att(-std)5..8",
                "3:opt(--verbose)0..6",
                "4:opt(--files)0..7",
                "5:val(--files)0..1",
                "6:val(--files)0..1",
                "7:opt(--verbose)0..2",
                "8:opt(--arg)0..5",
                "9:val(--arg)0..1",
                "10:val(--arg)0..1",
                "11:pos(source)0..3",
                "12:Terminator0..2",
                "13:pos(args)0..2",
            ]
        );
    }

    /// `--out=x` by a unique prefix and `--sysroot=<dir>` by its glued spelling are options.
    #[test]
    fn equals_forms_reach_prefixes_and_glued_spellings() {
        let mut g = SeqGrammar::default();
        let dir = g.add_hole(Hole::new(Some("dir"), Lexeme::Free));
        let root = g.anonymous(SeqAtom::Group(vec![
            SeqAtom::lit("--sysroot="),
            SeqAtom::Hole(dir),
        ]));
        let slots = vec![
            Slot::option("--output", None, true),
            Slot {
                glued: Some(root),
                ..Slot::option("--sysroot", None, false)
            },
        ];
        let meta = ExternMeta {
            prefix_match: true,
            ..ExternMeta::default()
        };
        let spec = Spec::of_extern(vec!["cc".into()], slots, meta, Arc::new(g));
        assert_eq!(
            events(&spec, &["cc", "--out=x", "--sysroot=/s"], 2),
            [
                "1:opt(--output)0..5",
                "1:att(--output)6..7",
                "2:opt(--sysroot)0..10",
                "2:att(--sysroot)10..12",
            ]
        );
    }

    fn wrapper(lazy: bool) -> Spec {
        let mut g = SeqGrammar::default();
        let int = g.add_hole(Hole::new(None, Lexeme::Int));
        let int = g.anonymous(SeqAtom::Hole(int));
        let mut slots = vec![
            Slot::option("-u", None, true),
            Slot::valued("adjustment", SlotKind::Optional),
            Slot::valued("command", SlotKind::Rest),
        ];
        slots[1].once = true;
        let mut spec = Spec::of_extern(
            vec!["nice".into()],
            slots,
            ExternMeta::default(),
            Arc::new(g),
        );
        spec.bind(
            1,
            Domain::Sequence {
                id: int,
                granularity: Granularity::Chars,
            },
        );
        let until: Vec<Terminator> = Vec::new();
        spec.bind(
            2,
            Domain::Command {
                until,
                lazy,
                repeat: false,
            },
        );
        spec
    }

    /// A typed optional positional before a tail binds only a word of its type.
    #[test]
    fn typed_optionals_before_a_tail_bind_only_their_type() {
        let spec = wrapper(false);
        assert_eq!(
            events(&spec, &["nice", "git", "log"], 2),
            ["1:tail(command)0..3", "2:tail(command)0..3",]
        );
        assert_eq!(
            events(&spec, &["nice", "10", "git"], 2),
            ["1:pos(adjustment)0..2", "2:tail(command)0..3",]
        );
    }

    #[test]
    fn lazy_commands_let_known_options_bind() {
        let line = ["nice", "ls", "-u", "bob", "-l"];
        assert_eq!(
            events(&wrapper(true), &line, 4),
            [
                "1:tail(command)0..2",
                "2:opt(-u)0..2",
                "3:val(-u)0..3",
                "4:tail(command)0..2",
            ]
        );
        assert_eq!(events(&wrapper(false), &line, 4)[1], "2:tail(command)0..2");
    }
}
