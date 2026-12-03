//! World-scoped relations, inventory, and the unified declarative completion router.
//!
//! One router produces a structured [`Answer`] used both for live completions and for
//! `completion why` / `completion preview` / `completion check`.

use crate::{
    earley::{Granularity, Input},
    scan::{Kind, Scan, is_leader, spelling_of, starts_option},
    script::{Quoting, encode_for_quoting, split_simple_command},
    spec::{Domain, RouteKey, RuleKind, SlotKind, Spec, TableDomain, TableSource},
    table::Table,
    values::{Call, Given, slot_given, superseded_switches, switch_given, values_of},
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fmt,
    ops::Range,
    sync::{Arc, PoisonError, RwLock},
};

pub const MAX_ROWS: usize = 4096;
pub const MAX_VALUES: usize = 1024;
pub const MAX_WORD: usize = 256;
/// The most options a typed name may mean for their values to be offered with it.
const MAX_JOINED_OPTIONS: usize = 3;
pub(crate) const MAX_DEPTH: usize = 8;

// --- Relations, Worlds & Inventory ---

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelationError {
    Revision,
    Keys,
    Rows,
    Row(usize),
    Duplicate(usize),
}

impl fmt::Display for RelationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Revision => f.write_str("relation revision must be a non-empty word"),
            Self::Keys => f.write_str("relation keys must be distinct non-empty words"),
            Self::Rows => write!(f, "relation exceeds {MAX_ROWS} rows"),
            Self::Row(r) => write!(f, "invalid row {r}"),
            Self::Duplicate(r) => write!(f, "duplicate key at row {r}"),
        }
    }
}

impl std::error::Error for RelationError {}

fn is_word(s: &str) -> bool {
    !s.is_empty() && s.len() <= MAX_WORD && !s.chars().any(char::is_control)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Relation {
    revision: String,
    keys: Vec<String>,
    rows: BTreeMap<Vec<String>, Vec<String>>,
}

impl Relation {
    pub fn new(
        revision: impl Into<String>,
        keys: Vec<String>,
        rows: impl IntoIterator<Item = (Vec<String>, Vec<String>)>,
    ) -> Result<Self, RelationError> {
        let revision = revision.into();
        if !is_word(&revision) {
            return Err(RelationError::Revision);
        }
        let distinct = keys
            .iter()
            .enumerate()
            .all(|(i, k)| is_word(k) && !keys[..i].contains(k));
        if keys.len() > crate::spec::MAX_INPUTS || !distinct {
            return Err(RelationError::Keys);
        }
        let mut map = BTreeMap::new();
        for (i, (k, vs)) in rows.into_iter().enumerate() {
            if i == MAX_ROWS {
                return Err(RelationError::Rows);
            }
            if k.len() != keys.len()
                || vs.len() > MAX_VALUES
                || !k.iter().all(|s| is_word(s))
                || !vs.iter().all(|s| is_word(s))
            {
                return Err(RelationError::Row(i));
            }
            if map.insert(k, vs).is_some() {
                return Err(RelationError::Duplicate(i));
            }
        }
        Ok(Self {
            revision,
            keys,
            rows: map,
        })
    }

    pub fn revision(&self) -> &str {
        &self.revision
    }

    pub fn keys(&self) -> &[String] {
        &self.keys
    }

    pub fn row(&self, key: &[&str]) -> Option<&[String]> {
        let k: Vec<String> = key.iter().map(|s| (*s).to_owned()).collect();
        self.rows.get(&k).map(Vec::as_slice)
    }

    pub fn rows(&self) -> impl Iterator<Item = (&[String], &[String])> {
        self.rows.iter().map(|(k, v)| (k.as_slice(), v.as_slice()))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum World {
    #[default]
    Local,
    Named(String),
}

impl fmt::Display for World {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Local => f.write_str("local"),
            Self::Named(n) => f.write_str(n),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Found<'a> {
    Known(&'a Relation),
    Missing,
    Denied,
    Unavailable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Admission {
    Known(World),
    Denied,
    Unresolved,
    Ambiguous(Vec<World>),
}

#[derive(Debug, Default, Clone)]
pub struct Published {
    pub generation: u64,
    pub relations: HashMap<(World, String), Arc<Relation>>,
    pub admissions: HashMap<String, Admission>,
}

/// Thread-safe shared inventory of published relations and admitted worlds.
#[derive(Default, Clone)]
pub struct Inventory(Arc<RwLock<Published>>);

impl fmt::Debug for Inventory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Inventory").finish_non_exhaustive()
    }
}

impl Inventory {
    pub fn publish(&self, world: World, name: String, relation: Relation) -> u64 {
        let mut guard = self.0.write().unwrap_or_else(PoisonError::into_inner);
        guard.relations.insert((world, name), Arc::new(relation));
        guard.generation += 1;
        guard.generation
    }

    pub fn admit(&self, destination: String, admission: Admission) -> u64 {
        let mut guard = self.0.write().unwrap_or_else(PoisonError::into_inner);
        guard.admissions.insert(destination, admission);
        guard.generation += 1;
        guard.generation
    }

    pub fn withdraw(&self, world: &World, name: &str) -> bool {
        let mut guard = self.0.write().unwrap_or_else(PoisonError::into_inner);
        let removed = guard
            .relations
            .remove(&(world.clone(), name.to_owned()))
            .is_some();
        if removed {
            guard.generation += 1;
        }
        removed
    }

    pub fn snapshot(&self) -> Published {
        self.0
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    pub fn generation(&self) -> u64 {
        self.0
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .generation
    }
}

pub trait Catalog {
    fn family(&self, head: &str) -> Vec<&Spec>;
    fn relation(&self, world: &World, name: &str) -> Found<'_>;
    fn world(&self, destination: &str) -> Admission;
    /// Supply built-in host system values (`users`, `groups`, `processes`, `pids`, `signals`,
    /// `env`, `env-assign`, `hosts`) without adding OS dependencies to `nu-completion`.
    fn system(&self, _kind: &str, _world: &World) -> Option<Vec<(String, Option<String>)>> {
        None
    }
    /// Run the provider `name` (a `def` whose pipeline ends in a table) in the local world, with
    /// its parameters bound by name, and what it is `asked`. Each parameter has every value the
    /// line gives it, in written order: a list parameter takes them all, a scalar the last.
    fn provide_table(
        &self,
        _name: &str,
        _params: &[(String, Vec<String>)],
        _asked: &Asked<'_>,
    ) -> Option<Provided> {
        None
    }
    /// Whether the provider `name` matches what is typed itself (it is handed the typed text,
    /// as `token`): its rows are offered as they come, and it is asked even for a word that
    /// begins like an option.
    fn narrows(&self, _name: &str) -> bool {
        false
    }
    /// The words an unknown subcommand `word` stands for, by the expanding provider `provider`
    /// (`@expand git-aliases`: `co` → `checkout`).
    fn expand(&self, _provider: &str, _word: &str) -> Option<Vec<String>> {
        None
    }
    /// The rows the provider `name` gave already when asked with no parameters in the directory
    /// `cwd` (the working directory if `None`), if they are still fresh, without running it or
    /// counting as a use: what a value written elsewhere on the line is checked against.
    fn kept_table(&self, _name: &str, _cwd: Option<&str>) -> Option<Arc<Table>> {
        None
    }
}

/// How fresh a provider's answer is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Freshness {
    #[default]
    Fresh,
    /// Past its time to live; shown while a refresh runs.
    Stale,
    /// Being run again in the background.
    Refreshing,
    /// Never kept: run for every request (`@refresh live`).
    Live,
}

impl fmt::Display for Freshness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Fresh => "fresh",
            Self::Stale => "stale",
            Self::Refreshing => "refreshing",
            Self::Live => "live",
        })
    }
}

/// A table a provider answered with.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Provided {
    pub table: Arc<Table>,
    pub freshness: Freshness,
}

/// What a provider is asked besides its inputs: what is typed and the call it is typed in.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Asked<'a> {
    /// The text typed before the cursor in the part of the word being completed.
    pub typed: &'a str,
    /// The words of the call up to the cursor, the last one the word being completed as typed
    /// so far.
    pub words: Vec<&'a str>,
    /// Where the part of the word being completed is in the line.
    pub span: Range<usize>,
    /// The directory the call runs in when it names one (`git -C dir`), as written.
    pub cwd: Option<&'a str>,
}

impl<'a> Asked<'a> {
    /// What is asked at `hole`, where `typed` is typed in `range` of the word.
    pub(crate) fn at(atoms: &[Atom<'a>], hole: usize, range: Range<usize>, typed: &'a str) -> Self {
        let mut words: Vec<&'a str> = atoms[..hole].iter().map(|a| a.text.unwrap_or("")).collect();
        let word = atoms[hole].text.unwrap_or("");
        let end = (range.start + typed.len()).min(word.len());
        words.push(word.get(..word.floor_char_boundary(end)).unwrap_or(""));
        Self {
            typed,
            words,
            span: sub_range(&atoms[hole], range),
            cwd: None,
        }
    }
}

#[derive(Debug, Default, Clone, Copy)]
pub struct Unpublished;

impl Catalog for Unpublished {
    fn family(&self, _: &str) -> Vec<&Spec> {
        Vec::new()
    }
    fn relation(&self, _: &World, _: &str) -> Found<'_> {
        Found::Missing
    }
    fn world(&self, _: &str) -> Admission {
        Admission::Unresolved
    }
}

// --- Input Atom & Output Answer ---

/// One word of a call passed to [`Router::answer`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Atom<'a> {
    /// Decoded literal text, or `None` for dynamic expressions / spreads.
    pub text: Option<&'a str>,
    /// True if this atom is a `...spread`.
    pub spread: bool,
    /// Document byte range of this atom (empty range at cursor for a trailing gap).
    pub span: Range<usize>,
    /// Inner writable range (excluding surrounding quotes) when uniformly quoted or bare.
    pub inner: Option<Range<usize>>,
    /// Quote style of this atom for safe sub-word editing.
    pub quoting: Quoting,
}

impl<'a> Atom<'a> {
    pub fn bare(text: &'a str, span: Range<usize>) -> Self {
        Self {
            text: Some(text),
            spread: false,
            inner: Some(span.clone()),
            span,
            quoting: Quoting::Bare,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Part {
    Call,
    Dispatch,
    OptionName,
    Positional,
    Value,
    Capture(String),
    Terminator,
}

impl fmt::Display for Part {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Call => f.write_str("call"),
            Self::Dispatch => f.write_str("dispatch"),
            Self::OptionName => f.write_str("option-name"),
            Self::Positional => f.write_str("positional"),
            Self::Value => f.write_str("value"),
            Self::Capture(c) => f.write_str(c),
            Self::Terminator => f.write_str("terminator"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Owner {
    pub key: Vec<String>,
    pub part: Part,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Offer {
    pub value: String,
    pub insert: String,
    pub replace: Range<usize>,
    pub description: Option<String>,
    pub kind: Part,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Note {
    Blocked {
        candidate: String,
        rule: RuleKind,
        other: String,
        /// The rule as written (`(--create | --extract | --list)`), when known.
        label: Option<String>,
    },
    AlreadyGiven(String),
    MissingObligation(RuleKind, Vec<String>),
    Spent {
        candidate: String,
    },
    /// The section answers for reading `index` (from 1) of `of` same-named readings the line
    /// still allows.
    Reading {
        index: usize,
        of: usize,
    },
    /// A flag-keyed section the line opened (`iptables -m state`).
    Opened(String),
    /// Offers from `source.column`, narrowed to `rows` rows by these column values.
    Joined {
        source: String,
        column: String,
        filters: Vec<(String, String)>,
        rows: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Witness {
    pub relation: String,
    pub status: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Deferred {
    Paths {
        dirs: bool,
        replace: Range<usize>,
        cwd: Option<String>,
    },
    Fallback,
    CommandLine {
        from_atom: usize,
        byte_start: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Offered,
    Text,
    Deferred(Deferred),
    Empty(&'static str),
    Opaque(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Section {
    pub owner: Owner,
    pub replace: Option<Range<usize>>,
    pub witness: Option<Witness>,
    pub notes: Vec<Note>,
    pub offers: Vec<Offer>,
    pub verdict: Verdict,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Answer {
    pub sections: Vec<Section>,
}

impl Answer {
    pub fn is_owned(&self) -> bool {
        !self.sections.is_empty()
    }

    pub fn offers(&self) -> impl Iterator<Item = (&Owner, &Offer)> {
        self.sections
            .iter()
            .flat_map(|s| s.offers.iter().map(move |o| (&s.owner, o)))
    }

    pub fn deferred(&self) -> Option<&Deferred> {
        self.sections.iter().find_map(|s| match &s.verdict {
            Verdict::Deferred(d) => Some(d),
            _ => None,
        })
    }

    /// Format structured evidence lines for `completion why` and `completion preview`.
    pub fn lines(&self, text: &str) -> Vec<String> {
        use std::fmt::Write as _;
        let mut out = Vec::new();
        for s in &self.sections {
            let key = s.owner.key.join("/");
            let mut head = format!("owner={key}/{}", s.owner.part);
            if let Some(r) = &s.replace {
                let _ = write!(head, " range={}..{}", r.start, r.end);
            }
            match &s.verdict {
                Verdict::Text => head.push_str(" result=text"),
                Verdict::Deferred(Deferred::Paths { dirs: true, .. }) => {
                    head.push_str(" defer=dir")
                }
                Verdict::Deferred(Deferred::Paths { dirs: false, .. }) => {
                    head.push_str(" defer=path")
                }
                Verdict::Deferred(Deferred::Fallback) => head.push_str(" defer=fallback"),
                Verdict::Deferred(Deferred::CommandLine { .. }) => {
                    head.push_str(" defer=command-line")
                }
                Verdict::Empty(why) => {
                    let _ = write!(head, " result=empty reason={why}");
                }
                Verdict::Opaque(why) => {
                    let _ = write!(head, " result=opaque reason={why}");
                }
                Verdict::Offered => {}
            }
            out.push(head);
            if let Some(w) = &s.witness {
                out.push(format!(
                    "witness relation={} status={}",
                    w.relation, w.status
                ));
            }
            for note in &s.notes {
                match note {
                    Note::Blocked {
                        candidate,
                        rule,
                        other,
                        label,
                    } => {
                        let mut line = format!("blocked={candidate} rule={rule}({other})");
                        if let Some(label) = label {
                            let _ = write!(line, " by={label}");
                        }
                        out.push(line);
                    }
                    Note::AlreadyGiven(c) => out.push(format!("already-given={c}")),
                    Note::MissingObligation(r, g) => {
                        out.push(format!("pending={r}({})", g.join(",")));
                    }
                    Note::Spent { candidate } => out.push(format!("spent={candidate}")),
                    Note::Reading { index, of } => out.push(format!("reading={index}/{of}")),
                    Note::Opened(section) => out.push(format!("section={section}")),
                    Note::Joined {
                        source,
                        column,
                        filters,
                        rows,
                    } => {
                        let filters: Vec<String> =
                            (filters.iter()).map(|(k, v)| format!("{k}={v}")).collect();
                        out.push(format!(
                            "join={source}.{column} where {} rows={rows}",
                            filters.join(",")
                        ));
                    }
                }
            }
            for offer in &s.offers {
                let mut edited = text.to_owned();
                if offer.replace.start <= offer.replace.end && offer.replace.end <= edited.len() {
                    edited.replace_range(offer.replace.clone(), &offer.insert);
                }
                out.push(format!("offer={} edited={:?}", offer.value, edited));
            }
        }
        out
    }
}

// --- Router ---

/// What a call inherits from the routes it is under: the directory one names (`git -C dir`)
/// and the values their options give (`databricks --profile p`), by key.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct Inherited<'a> {
    pub(crate) cwd: Option<&'a str>,
    pub(crate) values: &'a [(String, String)],
}

pub struct Router<'a> {
    pub catalog: &'a dyn Catalog,
    pub world: &'a World,
}

impl<'a> Router<'a> {
    /// Route a call represented by `atoms` with the cursor inside atom `hole` at decoded offset
    /// `typed_in_hole`.
    pub fn answer(
        &self,
        atoms: &[Atom<'_>],
        hole: usize,
        typed_in_hole: usize,
        fits: &dyn Fn(&str, &str) -> bool,
    ) -> Answer {
        let mut sections = Vec::new();
        self.route_call(atoms, 0, hole, typed_in_hole, fits, 0, &mut sections);
        Answer { sections }
    }

    /// Answer a single known spec directly (used for native Nushell commands lowered via `spec_of`).
    pub fn answer_spec(
        &self,
        spec: &Spec,
        atoms: &[Atom<'_>],
        from: usize,
        hole: usize,
        typed_in_hole: usize,
        fits: &dyn Fn(&str, &str) -> bool,
    ) -> Answer {
        let words: Vec<Option<&str>> = atoms.iter().map(|a| a.text).collect();
        let spreads: Vec<bool> = atoms.iter().map(|a| a.spread).collect();
        let scan = Scan::of(spec, &words, &spreads, from, hole);
        let mut sections = Vec::new();
        self.answer_site(
            spec,
            atoms,
            &words,
            &scan,
            hole,
            typed_in_hole,
            &BTreeSet::new(),
            Inherited::default(),
            fits,
            0,
            &mut sections,
        );
        Answer { sections }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn route_call(
        &self,
        atoms: &[Atom<'_>],
        base: usize,
        hole: usize,
        typed_in_hole: usize,
        fits: &dyn Fn(&str, &str) -> bool,
        depth: usize,
        sections: &mut Vec<Section>,
    ) {
        if depth >= MAX_DEPTH || hole <= base || hole >= atoms.len() {
            return;
        }
        let words: Vec<Option<&str>> = atoms.iter().map(|a| a.text).collect();
        let spreads: Vec<bool> = atoms.iter().map(|a| a.spread).collect();
        let route = match route(self.catalog, &words, &spreads, base, hole, true) {
            Routed::Unknown => return,
            Routed::Again { sub_start, end } => {
                let again: Vec<Atom<'_>> = (atoms[base..sub_start].iter().cloned())
                    .chain(atoms[end + 1..].iter().cloned())
                    .collect();
                let hole = hole - (end + 1) + (sub_start - base);
                self.route_call(&again, 0, hole, typed_in_hole, fits, depth + 1, sections);
                return;
            }
            Routed::Expanded { at, expansion } => {
                let alias = &atoms[at];
                let expanded: Vec<Atom<'_>> = (atoms[..at].iter().cloned())
                    .chain(expansion.iter().map(|w| Atom {
                        text: Some(w),
                        spread: false,
                        span: alias.span.clone(),
                        inner: None,
                        quoting: alias.quoting,
                    }))
                    .chain(atoms[at + 1..].iter().cloned())
                    .collect();
                let hole = hole + expansion.len() - 1;
                self.route_call(
                    &expanded,
                    base,
                    hole,
                    typed_in_hole,
                    fits,
                    depth + 1,
                    sections,
                );
                return;
            }
            Routed::Call(route) => route,
        };

        let hole_text = words[hole].unwrap_or("");
        let typed = &hole_text[..hole_text.floor_char_boundary(typed_in_hole.min(hole_text.len()))];
        let option_like = |word: &str| {
            (route.family.iter()).any(|s| starts_option(s, word) || is_leader(s, word))
                || word == "-"
        };
        if !route.root_claims_hole && !route.selectors.is_empty() && !option_like(typed) {
            let mut key = vec![route.head.to_owned()];
            for w in words.iter().take(hole).skip(route.sub_start).flatten() {
                key.push((*w).to_owned());
            }
            let replace = atoms[hole].span.clone();
            let mut section = Section {
                owner: Owner {
                    key,
                    part: Part::Dispatch,
                },
                replace: Some(replace.clone()),
                witness: None,
                notes: Vec::new(),
                offers: Vec::new(),
                verdict: Verdict::Offered,
            };
            for &sel in &route.selectors {
                if fits(typed, sel) {
                    section.offers.push(Offer {
                        value: sel.to_owned(),
                        insert: sel.to_owned(),
                        replace: replace.clone(),
                        description: None,
                        kind: Part::Dispatch,
                    });
                }
            }
            if !section.offers.is_empty() {
                sections.push(section);
            }
        }

        let inherited = Inherited {
            cwd: route.root_cwd,
            values: &route.ancestors,
        };
        let mut answers = Vec::with_capacity(route.readings.len());
        for reading in &route.readings {
            let (spec, scan) = (&reading.spec, &reading.scan);
            let call = Call {
                spec,
                atoms,
                words: &words,
                scan,
                hole,
                fits,
                inherited,
                depth,
            };
            let alive = ruled_out(&call, self.catalog).is_none();
            let mut own = Vec::new();
            self.answer_site(
                spec,
                atoms,
                &words,
                scan,
                hole,
                typed_in_hole,
                &route.selectors,
                inherited,
                fits,
                depth,
                &mut own,
            );
            harvest_section_values(
                spec,
                &route.keyed,
                atoms,
                scan,
                hole,
                typed_in_hole,
                fits,
                &mut own,
            );
            for section in &mut own {
                section
                    .notes
                    .extend(reading.opened.iter().map(|s| Note::Opened(route_label(s))));
            }
            answers.push((own, alive));
        }
        merge_readings(answers, sections);
    }

    #[allow(clippy::too_many_arguments)]
    fn answer_site(
        &self,
        spec: &Spec,
        atoms: &[Atom<'_>],
        words: &[Option<&str>],
        scan: &Scan,
        hole: usize,
        typed_in_hole: usize,
        selectors: &BTreeSet<&str>,
        inherited: Inherited<'_>,
        fits: &dyn Fn(&str, &str) -> bool,
        depth: usize,
        sections: &mut Vec<Section>,
    ) {
        let value = words[hole].unwrap_or("");
        let at = typed_in_hole.min(value.len());
        let whole = 0..value.len();
        let ev = scan.at(hole, at).cloned();
        match ev.map(|e| (e.kind, e.sub)) {
            Some((Kind::Tail { slot }, _)) => {
                // `sudo`/`env`: if the cursor is right on the first word of the command tail and
                // typing `-`, offer wrapper options when options are still allowed.
                if is_leader(spec, value) && scan.options_allowed_at_hole {
                    self.answer_options(spec, atoms, scan, hole, at, fits, sections);
                } else {
                    self.answer_tail(
                        spec,
                        atoms,
                        words,
                        scan,
                        slot,
                        hole,
                        typed_in_hole,
                        inherited,
                        fits,
                        depth,
                        sections,
                    );
                }
            }
            Some((Kind::Body { slot }, _)) => {
                self.answer_body(
                    spec,
                    atoms,
                    words,
                    scan,
                    slot,
                    hole,
                    typed_in_hole,
                    fits,
                    depth,
                    sections,
                );
            }
            // `--arg name value`: the words an option takes, read by a words sequence.
            Some((Kind::Operand { slot }, _))
                if let Some(Domain::Sequence {
                    id,
                    granularity: Granularity::Words,
                }) = spec.domain(slot) =>
            {
                let cx = Call {
                    spec,
                    atoms,
                    words,
                    scan,
                    hole,
                    fits,
                    inherited,
                    depth,
                };
                let run = cx.operand_run(slot, hole);
                self.answer_words(&cx, slot, *id, run, typed_in_hole, sections);
            }
            Some((Kind::Operand { slot }, _)) => {
                self.answer_value(
                    spec,
                    atoms,
                    words,
                    scan,
                    slot,
                    whole,
                    Part::Value,
                    hole,
                    at,
                    &BTreeSet::new(),
                    inherited,
                    fits,
                    depth,
                    sections,
                );
            }
            // A glued spelling (`-c:v`, `-Iinclude`) is read whole by its own sequence.
            Some((Kind::Attached { slot }, _)) if let Some(rule) = spec.slots()[slot].glued => {
                let cx = Call {
                    spec,
                    atoms,
                    words,
                    scan,
                    hole,
                    fits,
                    inherited,
                    depth,
                };
                let glued = Domain::Sequence {
                    id: rule,
                    granularity: Granularity::Chars,
                };
                self.answer_extern_domain(&cx, slot, &glued, whole, at, &Part::Value, sections);
            }
            Some((Kind::Attached { slot }, sub)) => {
                self.answer_value(
                    spec,
                    atoms,
                    words,
                    scan,
                    slot,
                    sub,
                    Part::Value,
                    hole,
                    at,
                    &BTreeSet::new(),
                    inherited,
                    fits,
                    depth,
                    sections,
                );
            }
            Some((Kind::Positional { slot: Some(slot) }, _)) => {
                if is_leader(spec, value) && scan.options_allowed_at_hole {
                    self.answer_options(spec, atoms, scan, hole, at, fits, sections);
                } else {
                    self.answer_value(
                        spec,
                        atoms,
                        words,
                        scan,
                        slot,
                        whole,
                        Part::Positional,
                        hole,
                        at,
                        selectors,
                        inherited,
                        fits,
                        depth,
                        sections,
                    );
                }
            }
            Some((Kind::Option { .. } | Kind::Name, _)) => {
                self.answer_options(spec, atoms, scan, hole, at, fits, sections);
                self.answer_option_word_as_value(
                    spec, atoms, words, scan, hole, at, inherited, fits, depth, sections,
                );
            }
            Some((Kind::Unproved, _)) if starts_option(spec, value) => {
                self.answer_options(spec, atoms, scan, hole, at, fits, sections);
                self.answer_option_word_as_value(
                    spec, atoms, words, scan, hole, at, inherited, fits, depth, sections,
                );
            }
            Some((Kind::Unproved, _)) => {
                sections.push(Section {
                    owner: Owner {
                        key: spec.route().to_vec(),
                        part: Part::Call,
                    },
                    replace: None,
                    witness: None,
                    notes: Vec::new(),
                    offers: Vec::new(),
                    verdict: Verdict::Opaque("unproved-preceding-word".into()),
                });
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn answer_options(
        &self,
        spec: &Spec,
        atoms: &[Atom<'_>],
        scan: &Scan,
        hole: usize,
        at: usize,
        fits: &dyn Fn(&str, &str) -> bool,
        sections: &mut Vec<Section>,
    ) {
        let value = atoms[hole].text.unwrap_or("");
        let name_end = spelling_of(value).len();
        let typed = &value[..value.floor_char_boundary(at.min(name_end))];
        let replace = sub_range(&atoms[hole], 0..name_end);

        // Options already present before/around `hole` (excluding the option currently being edited).
        let written: Vec<usize> = scan
            .events
            .iter()
            .filter(|e| e.atom != hole)
            .filter_map(|e| match e.kind {
                Kind::Option { slot } => Some(slot),
                _ => None,
            })
            .collect();
        let standing = spec.standing(&written);

        let mut section = Section {
            owner: Owner {
                key: spec.route().to_vec(),
                part: Part::OptionName,
            },
            replace: Some(replace.clone()),
            witness: None,
            notes: standing
                .missing
                .iter()
                .map(|(r, g)| {
                    Note::MissingObligation(*r, g.iter().map(|s| (*s).to_owned()).collect())
                })
                .collect(),
            offers: Vec::new(),
            verdict: Verdict::Offered,
        };

        let mut offered_any = false;
        // The options offered that take a value, which a bare name may be written with.
        let mut valued: Vec<(usize, &str)> = Vec::new();
        for (idx, slot) in spec.slots().iter().enumerate() {
            if slot.kind != SlotKind::Option {
                continue;
            }
            let single_use = slot.once
                || spec.rules().iter().any(|r| {
                    matches!(r.kind, RuleKind::AtMostOne | RuleKind::ExactlyOne)
                        && r.group.contains(&idx)
                });
            if single_use && written.contains(&idx) {
                section.notes.push(Note::AlreadyGiven(slot.name.clone()));
                continue;
            }
            if let Some((rule, other)) = spec.blocked_by(&written, idx) {
                section.notes.push(Note::Blocked {
                    candidate: slot.name.clone(),
                    rule: rule.kind,
                    other: other.to_owned(),
                    label: rule.label.clone(),
                });
                continue;
            }
            // Match either long (`--foo`) or short (`-f`): a lone `-` starts either, so both are
            // offered; past it, the first spelling that fits, long before short. A glued
            // spelling is offered as what it begins with (`-I` of `-I<dir>`).
            let lead = (slot.glued).and_then(|id| spec.sequences().leading_literal(id));
            let spellings = [lead.or(Some(slot.name.as_str())), slot.short.as_deref()];
            let mut fitting = spellings.into_iter().flatten().filter(|s| {
                if typed.starts_with("--") {
                    s.starts_with("--") && fits(typed, s)
                } else {
                    (typed == "-" && s.starts_with('-')) || fits(typed, s)
                }
            });
            let chosen: Vec<&str> = match typed {
                "-" => fitting.collect(),
                _ => fitting.next().into_iter().collect(),
            };
            for spelling in chosen {
                if slot.takes_value() {
                    valued.push((idx, spelling));
                }
                offered_any = true;
                section.offers.push(Offer {
                    value: spelling.to_owned(),
                    insert: spelling.to_owned(),
                    replace: replace.clone(),
                    description: slot.description.clone(),
                    kind: Part::OptionName,
                });
            }
        }
        // A name typed far enough to say which option is meant offers its values written with
        // it (`--pre` → `--pretty=oneline`, `-X` → `-Xtheirs`), as long as few options are meant.
        let joined: Vec<(usize, &str, &str)> = (valued.into_iter())
            .filter_map(|(idx, spelling)| match spelling.starts_with("--") {
                true => (typed.len() > 2).then_some((idx, spelling, "=")),
                false => (spelling == typed).then_some((idx, spelling, "")),
            })
            .collect();
        if joined.len() <= MAX_JOINED_OPTIONS {
            for (idx, spelling, joiner) in joined {
                let described = spec.slots()[idx].description.clone();
                for (value, description) in self.option_values(spec, idx) {
                    let form = format!("{spelling}{joiner}{value}");
                    if fits(typed, &form) {
                        let description = description.or_else(|| described.clone());
                        push_offer(
                            &mut section,
                            &atoms[hole],
                            &(0..name_end),
                            &form,
                            description,
                            Part::OptionName,
                        );
                        offered_any = true;
                    }
                }
            }
        }
        if !offered_any && section.notes.is_empty() {
            section.verdict = Verdict::Empty("no-match");
        }
        sections.push(section);
    }

    /// The values option `slot` takes, where they are known without what is typed: a list of
    /// words or system values. Others, such as paths, are left to the value itself.
    fn option_values(&self, spec: &Spec, slot: usize) -> Vec<(String, Option<String>)> {
        match spec.domain(slot) {
            Some(Domain::Words(items)) => (items.iter())
                .map(|item| (item.value.clone(), item.description.clone()))
                .collect(),
            Some(Domain::System(kind)) => self.catalog.system(kind, self.world).unwrap_or_default(),
            _ => Vec::new(),
        }
    }

    /// A word written like an option that the next positional may also take, answered beside
    /// the options: where a provider handed the token answers it (it reads what is typed itself,
    /// so it may know options the spec doesn't, the flags of the command an alias stands for),
    /// or where the word begins with other punctuation than `-` (`/` of a path where `/MIR` is
    /// an option).
    #[allow(clippy::too_many_arguments)]
    fn answer_option_word_as_value(
        &self,
        spec: &Spec,
        atoms: &[Atom<'_>],
        words: &[Option<&str>],
        scan: &Scan,
        hole: usize,
        at: usize,
        inherited: Inherited<'_>,
        fits: &dyn Fn(&str, &str) -> bool,
        depth: usize,
        sections: &mut Vec<Section>,
    ) {
        let positionals: Vec<usize> = spec.positionals().collect();
        let taken = (scan.events.iter())
            .filter(|event| event.atom < hole)
            .filter(|event| matches!(event.kind, Kind::Positional { slot: Some(slot) } if spec.slots()[slot].kind != SlotKind::Rest))
            .count();
        let rest =
            (positionals.last().copied()).filter(|&slot| spec.slots()[slot].kind == SlotKind::Rest);
        let Some(slot) = positionals.get(taken).copied().or(rest) else {
            return;
        };
        let narrows = matches!(
            spec.domain(slot),
            Some(Domain::Table(TableDomain { source: TableSource::Provider(name), .. }))
                if self.catalog.narrows(name)
        );
        if narrows || !words[hole].is_some_and(|w| w.starts_with('-')) {
            let whole = 0..words[hole].map_or(0, str::len);
            self.answer_value(
                spec,
                atoms,
                words,
                scan,
                slot,
                whole,
                Part::Positional,
                hole,
                at,
                &BTreeSet::new(),
                inherited,
                fits,
                depth,
                sections,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn answer_value(
        &self,
        spec: &Spec,
        atoms: &[Atom<'_>],
        words: &[Option<&str>],
        scan: &Scan,
        slot: usize,
        range: Range<usize>,
        part: Part,
        hole: usize,
        at: usize,
        skip: &BTreeSet<&str>,
        inherited: Inherited<'_>,
        fits: &dyn Fn(&str, &str) -> bool,
        depth: usize,
        sections: &mut Vec<Section>,
    ) {
        let cx = Call {
            spec,
            atoms,
            words,
            scan,
            hole,
            fits,
            inherited,
            depth,
        };
        if let Some(domain) = spec.domain(slot)
            && self.answer_extern_domain(&cx, slot, domain, range.clone(), at, &part, sections)
        {
            return;
        }
        let Some(domain) = spec.domain(slot) else {
            sections.push(Section {
                owner: Owner {
                    key: spec.key(slot),
                    part,
                },
                replace: Some(sub_range(&atoms[hole], range)),
                witness: None,
                notes: Vec::new(),
                offers: Vec::new(),
                verdict: Verdict::Deferred(Deferred::Fallback),
            });
            return;
        };
        let value = words[hole].unwrap_or("");
        let typed = value
            .get(range.start..at.clamp(range.start, range.end))
            .unwrap_or("");
        let replace = sub_range(&atoms[hole], range.clone());
        let mut section = Section {
            owner: Owner {
                key: spec.key(slot),
                part: part.clone(),
            },
            replace: Some(replace.clone()),
            witness: None,
            notes: Vec::new(),
            offers: Vec::new(),
            verdict: Verdict::Offered,
        };

        match domain {
            Domain::Words(items) => {
                let given: BTreeSet<&str> = if spec.slots()[slot].once {
                    scan.events
                        .iter()
                        .filter(|e| {
                            e.atom < hole && e.kind == Kind::Positional { slot: Some(slot) }
                        })
                        .filter_map(|e| words[e.atom])
                        .collect()
                } else {
                    BTreeSet::new()
                };
                for item in items {
                    if !skip.contains(item.value.as_str())
                        && !given.contains(item.value.as_str())
                        && fits(typed, &item.value)
                    {
                        push_offer(
                            &mut section,
                            &atoms[hole],
                            &range,
                            &item.value,
                            item.description.clone(),
                            part.clone(),
                        );
                    }
                }
                if section.offers.is_empty() {
                    section.verdict = Verdict::Empty("no-match");
                }
            }
            Domain::Text => section.verdict = Verdict::Text,
            Domain::Fallback => section.verdict = Verdict::Deferred(Deferred::Fallback),
            Domain::Path | Domain::Dir => {
                let cwd = call_cwd(spec, words, scan, hole, inherited.cwd).map(str::to_owned);
                section.verdict = match self.world {
                    World::Local => Verdict::Deferred(Deferred::Paths {
                        dirs: matches!(domain, Domain::Dir),
                        replace,
                        cwd,
                    }),
                    World::Named(_) => Verdict::Opaque("remote-path".into()),
                };
            }
            Domain::System(kind) => {
                let Some(items) = self.catalog.system(kind, self.world) else {
                    section.verdict = Verdict::Opaque(format!("system-unavailable:{kind}"));
                    sections.push(section);
                    return;
                };
                let value = words[hole].unwrap_or("");
                let end = value.floor_char_boundary(at.clamp(range.start, range.end));
                let typed = value.get(range.start..end).unwrap_or("");
                let part = section.owner.part.clone();
                for (cand, desc) in items {
                    if !skip.contains(cand.as_str()) && fits(typed, &cand) {
                        push_offer(
                            &mut section,
                            &atoms[hole],
                            &range,
                            &cand,
                            desc,
                            part.clone(),
                        );
                    }
                }
                if section.offers.is_empty() {
                    section.verdict = Verdict::Empty("no-match");
                }
            }
            Domain::Command { .. } | Domain::Script { .. } => {
                section.verdict = Verdict::Opaque("word-view-in-scalar-slot".into());
            }
            Domain::Sequence { .. }
            | Domain::Table(_)
            | Domain::ArgvOf { .. }
            | Domain::Ledger { .. } => {
                section.verdict = Verdict::Opaque("word-view-in-scalar-slot".into());
            }
        }
        sections.push(section);
    }

    #[allow(clippy::too_many_arguments)]
    fn answer_tail(
        &self,
        spec: &Spec,
        atoms: &[Atom<'_>],
        words: &[Option<&str>],
        scan: &Scan,
        slot: usize,
        hole: usize,
        typed_in_hole: usize,
        inherited: Inherited<'_>,
        fits: &dyn Fn(&str, &str) -> bool,
        depth: usize,
        sections: &mut Vec<Section>,
    ) {
        let Some(start) = scan.tail_start() else {
            return;
        };
        let Some(domain) = spec.domain(slot) else {
            return;
        };
        match domain {
            Domain::Command { until, .. } => {
                // An `until` word ends a command line; the words after it are another.
                let ended = (start..hole).rev().find(|&i| {
                    words[i].is_some_and(|w| until.iter().any(|t| t.ends(w, &words[start..i])))
                });
                let start = ended.map_or(start, |end| end + 1);
                let mut inner = Vec::new();
                self.route_call(
                    atoms,
                    start,
                    hole,
                    typed_in_hole,
                    fits,
                    depth + 1,
                    &mut inner,
                );
                if inner.is_empty() {
                    sections.push(Section {
                        owner: Owner {
                            key: spec.key(slot),
                            part: Part::Positional,
                        },
                        replace: Some(atoms[hole].span.clone()),
                        witness: None,
                        notes: Vec::new(),
                        offers: Vec::new(),
                        verdict: Verdict::Deferred(Deferred::CommandLine {
                            from_atom: start,
                            byte_start: atoms[start].span.start,
                        }),
                    });
                } else {
                    sections.extend(inner);
                }
            }
            Domain::Script { world, .. } => {
                let target_world = match world {
                    Some(wslot) => {
                        let dest = bound_slot_value(words, scan, *wslot, hole)
                            .map(|dest| world_key(spec, *wslot, dest));
                        match dest.map(|d| self.catalog.world(d)) {
                            Some(Admission::Known(w)) => w,
                            Some(Admission::Denied) => {
                                sections.push(opaque(spec.key(slot), "world-denied"));
                                return;
                            }
                            Some(Admission::Ambiguous(_)) => {
                                sections.push(opaque(spec.key(slot), "world-ambiguous"));
                                return;
                            }
                            _ => {
                                sections.push(opaque(spec.key(slot), "world-unresolved"));
                                return;
                            }
                        }
                    }
                    None => self.world.clone(),
                };
                self.answer_script(
                    spec.key(slot),
                    &target_world,
                    atoms,
                    start,
                    hole,
                    typed_in_hole,
                    fits,
                    depth,
                    sections,
                );
            }
            Domain::Sequence {
                id,
                granularity: Granularity::Words,
            } => {
                let cx = Call {
                    spec,
                    atoms,
                    words,
                    scan,
                    hole,
                    fits,
                    inherited,
                    depth,
                };
                self.answer_words(&cx, slot, *id, start..words.len(), typed_in_hole, sections);
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn answer_body(
        &self,
        spec: &Spec,
        atoms: &[Atom<'_>],
        words: &[Option<&str>],
        scan: &Scan,
        slot: usize,
        hole: usize,
        typed_in_hole: usize,
        fits: &dyn Fn(&str, &str) -> bool,
        depth: usize,
        sections: &mut Vec<Section>,
    ) {
        let Some(Domain::Command { until, .. }) = spec.domain(slot) else {
            return;
        };
        let is_body = |i: usize| scan.of_atom(i).any(|e| e.kind == Kind::Body { slot });
        let start = (0..hole)
            .rev()
            .take_while(|&i| is_body(i))
            .last()
            .unwrap_or(hole);
        let end = (hole..atoms.len())
            .find(|&i| !is_body(i))
            .unwrap_or(atoms.len());
        let mut inner = Vec::new();
        self.route_call(
            &atoms[..end],
            start,
            hole,
            typed_in_hole,
            fits,
            depth + 1,
            &mut inner,
        );
        if inner.is_empty() {
            sections.push(Section {
                owner: Owner {
                    key: spec.key(slot),
                    part: Part::Value,
                },
                replace: Some(atoms[hole].span.clone()),
                witness: None,
                notes: Vec::new(),
                offers: Vec::new(),
                verdict: Verdict::Deferred(Deferred::CommandLine {
                    from_atom: start,
                    byte_start: atoms[start].span.start,
                }),
            });
        } else {
            sections.extend(inner);
        }
        // Offer valid body terminators (`;`, `+` after `{}`) once a command is present.
        if hole > start {
            let body_words = &words[start..hole];
            let value = words[hole].unwrap_or("");
            let typed = &value[..value.floor_char_boundary(typed_in_hole.min(value.len()))];
            let mut tsec = Section {
                owner: Owner {
                    key: spec.key(slot),
                    part: Part::Terminator,
                },
                replace: Some(atoms[hole].span.clone()),
                witness: None,
                notes: Vec::new(),
                offers: Vec::new(),
                verdict: Verdict::Offered,
            };
            for term in until.iter().filter(|t| t.may_follow(body_words)) {
                if fits(typed, &term.word) {
                    push_offer(
                        &mut tsec,
                        &atoms[hole],
                        &(0..value.len()),
                        &term.word,
                        None,
                        Part::Terminator,
                    );
                }
            }
            if !tsec.offers.is_empty() {
                sections.push(tsec);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn answer_script(
        &self,
        key: Vec<String>,
        target_world: &World,
        atoms: &[Atom<'_>],
        start: usize,
        hole: usize,
        typed_in_hole: usize,
        fits: &dyn Fn(&str, &str) -> bool,
        depth: usize,
        sections: &mut Vec<Section>,
    ) {
        // Join tail atoms with spaces, tracking each atom's offset into the script string.
        let mut text = String::new();
        let mut segs: Vec<(Range<usize>, usize)> = Vec::new();
        for (idx, atom) in atoms.iter().enumerate().skip(start) {
            if idx > start {
                text.push(' ');
            }
            let Some(s) = atom.text else {
                sections.push(opaque(key, "dynamic-script"));
                return;
            };
            let from = text.len();
            text.push_str(s);
            segs.push((from..text.len(), idx));
        }
        let Some((hole_seg, _)) = segs.iter().find(|(_, i)| *i == hole) else {
            return;
        };
        let cursor = hole_seg.start + typed_in_hole;
        let Ok(mut swords) = split_simple_command(&text) else {
            sections.push(opaque(key, "unproved-shell-fragment"));
            return;
        };
        let shole = match swords
            .iter()
            .position(|w| w.written.start <= cursor && cursor <= w.written.end)
        {
            Some(i) => i,
            None => {
                let pos = swords.iter().take_while(|w| w.written.end < cursor).count();
                swords.insert(
                    pos,
                    crate::script::ScriptWord {
                        said: String::new(),
                        written: cursor..cursor,
                        quoting: Quoting::Bare,
                        inner: Some(cursor..cursor),
                    },
                );
                pos
            }
        };
        let lift_range = |r: Range<usize>| -> Option<Range<usize>> {
            let (seg, atom_idx) = segs
                .iter()
                .find(|(s, _)| s.start <= r.start && r.end <= s.end)?;
            let rel = (r.start - seg.start)..(r.end - seg.start);
            Some(sub_range(&atoms[*atom_idx], rel))
        };
        let inner_atoms: Vec<Atom<'_>> = swords
            .iter()
            .map(|w| Atom {
                text: Some(w.said.as_str()),
                spread: false,
                span: lift_range(w.written.clone()).unwrap_or(atoms[hole].span.clone()),
                inner: w.inner.clone().and_then(lift_range),
                quoting: w.quoting,
            })
            .collect();
        let inner_typed = swords[shole]
            .inner
            .as_ref()
            .map_or(0, |inn| cursor.saturating_sub(inn.start));
        let sub_router = Router {
            catalog: self.catalog,
            world: target_world,
        };
        let before = sections.len();
        sub_router.route_call(
            &inner_atoms,
            0,
            shole,
            inner_typed,
            fits,
            depth + 1,
            sections,
        );
        if sections.len() == before {
            sections.push(Section {
                owner: Owner {
                    key,
                    part: Part::Positional,
                },
                replace: Some(atoms[hole].span.clone()),
                witness: None,
                notes: Vec::new(),
                offers: Vec::new(),
                verdict: Verdict::Deferred(Deferred::CommandLine {
                    from_atom: start,
                    byte_start: atoms[start].span.start,
                }),
            });
        }
    }
}

/// What names the world a destination written `dest` for `slot` points to: the host it binds,
/// when the slot reads a sequence with a hole named `host` (`bob@staging:22` is `staging`), else
/// the whole word.
fn world_key<'d>(spec: &Spec, slot: usize, dest: &'d str) -> &'d str {
    let Some(Domain::Sequence {
        id,
        granularity: Granularity::Chars,
    }) = spec.domain(slot)
    else {
        return dest;
    };
    let grammar = spec.sequences();
    let Ok(parse) = grammar.parse(*id, Input::Chars(dest), None) else {
        return dest;
    };
    (parse.readings.iter())
        .find_map(|reading| reading.keyed(grammar, "host").next())
        .and_then(|binding| dest.get(binding.range.clone()))
        .unwrap_or(dest)
}

fn opaque(key: Vec<String>, reason: &str) -> Section {
    Section {
        owner: Owner {
            key,
            part: Part::Positional,
        },
        replace: None,
        witness: None,
        notes: Vec::new(),
        offers: Vec::new(),
        verdict: Verdict::Opaque(reason.into()),
    }
}

pub(crate) fn sub_range(atom: &Atom<'_>, decoded: Range<usize>) -> Range<usize> {
    if let Some(inner) = &atom.inner {
        let start = (inner.start + decoded.start).min(inner.end);
        let end = (inner.start + decoded.end).min(inner.end);
        start..end
    } else {
        atom.span.clone()
    }
}

pub(crate) fn push_offer(
    section: &mut Section,
    atom: &Atom<'_>,
    decoded: &Range<usize>,
    candidate: &str,
    description: Option<String>,
    kind: Part,
) {
    // Requote a whole word cleanly in single or double quotes, replacing its outer quotes too.
    let requoted = |word: &str| {
        if !word.contains('\'') {
            format!("'{word}'")
        } else {
            format!("\"{}\"", word.replace('\\', "\\\\").replace('"', "\\\""))
        }
    };
    let (replace, insert) = match encode_for_quoting(candidate, atom.quoting) {
        Some(encoded) => (sub_range(atom, decoded.clone()), encoded),
        None if decoded.start == 0 && atom.text.is_some_and(|t| decoded.end == t.len()) => {
            (atom.span.clone(), requoted(candidate))
        }
        // A part of the word, as an item of a comma list (`bug,he`), that the word cannot hold
        // as it is quoted: the whole word is requoted with it in place.
        None => {
            let Some(text) = atom.text else { return };
            let (Some(before), Some(after)) = (text.get(..decoded.start), text.get(decoded.end..))
            else {
                return;
            };
            (
                atom.span.clone(),
                requoted(&format!("{before}{candidate}{after}")),
            )
        }
    };
    section.offers.push(Offer {
        value: candidate.to_owned(),
        insert,
        replace,
        description,
        kind,
    });
}

/// The directory a call runs in: the value of the last slot of `spec` that rebases the
/// directory (`-C: dir cwd`), else the one its parent call named.
pub(crate) fn call_cwd<'a>(
    spec: &Spec,
    words: &[Option<&'a str>],
    scan: &Scan,
    hole: usize,
    inherited: Option<&'a str>,
) -> Option<&'a str> {
    (spec.slots().iter().enumerate().rev())
        .find(|(_, slot)| slot.cwd)
        .and_then(|(slot, _)| bound_slot_value(words, scan, slot, hole))
        .or(inherited)
}

fn bound_slot_value<'a>(
    words: &[Option<&'a str>],
    scan: &Scan,
    slot: usize,
    hole: usize,
) -> Option<&'a str> {
    let mut found = None;
    for ev in &scan.events {
        if ev.atom == hole {
            continue;
        }
        let val = match ev.kind {
            Kind::Operand { slot: s } | Kind::Positional { slot: Some(s) } if s == slot => {
                words[ev.atom]
            }
            Kind::Attached { slot: s } if s == slot => {
                words[ev.atom].and_then(|w| w.get(ev.sub.clone()))
            }
            _ => continue,
        };
        if let Some(v) = val {
            found = Some(v);
        }
    }
    found
}

/// The values options of `spec` give before atom `upto`, by key (see [`switch_given`]).
fn given_by_options(
    spec: &Spec,
    words: &[Option<&str>],
    scan: &Scan,
    upto: usize,
) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let superseded = superseded_switches(spec, scan);
    for ev in scan.events.iter().filter(|ev| ev.atom < upto) {
        let (slot, value) = match ev.kind {
            Kind::Option { slot } if !spec.slots()[slot].takes_value() => {
                if !superseded.contains(&ev.atom) {
                    out.extend(switch_given(spec, slot));
                }
                continue;
            }
            Kind::Operand { slot } => (slot, words[ev.atom]),
            Kind::Attached { slot } => (slot, words[ev.atom].and_then(|w| w.get(ev.sub.clone()))),
            _ => continue,
        };
        if let Some(value) = value {
            out.extend(slot_given(&spec.slots()[slot], value));
        }
    }
    out
}

/// A route as written: its words, then its keys (`iptables -m state`).
fn route_label(spec: &Spec) -> String {
    let mut label = spec.route().join(" ");
    for key in &spec.meta().keys {
        match key {
            RouteKey::Flag { name, value } => {
                label.push(' ');
                label.push_str(name);
                if let Some(value) = value {
                    label.push(' ');
                    label.push_str(value);
                }
            }
            RouteKey::Hole(slot) => {
                let name = spec.slots().get(*slot).map_or("_", |s| s.name.as_str());
                label.push_str(" <");
                label.push_str(name);
                label.push('>');
            }
        }
    }
    label
}

/// The values the options named `name` are given on the line, the word at `hole` aside, in
/// order: a switch is given `""`.
fn given_to<'w>(
    spec: &Spec,
    words: &[Option<&'w str>],
    scan: &Scan,
    name: &str,
    hole: usize,
) -> Vec<&'w str> {
    let Some(slot) = spec.option(name) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for ev in scan.events.iter().filter(|ev| ev.atom != hole) {
        match ev.kind {
            Kind::Option { slot: s } if s == slot && !spec.slots()[slot].takes_value() => {
                out.push("")
            }
            Kind::Operand { slot: s } if s == slot => out.extend(words[ev.atom]),
            Kind::Attached { slot: s } if s == slot => {
                out.extend(words[ev.atom].and_then(|w| w.get(ev.sub.clone())));
            }
            _ => {}
        }
    }
    out
}

// --- Routing ---

/// Where the words of a call lead in its command's family, before anything is asked of the
/// word at `hole`.
pub(crate) enum Routed<'c, 'w> {
    /// The family has no command by the call's head.
    Unknown,
    /// `(command --until [";"] --repeat)`: word `end` ends a call of the command, and the
    /// words after it are a call of their own, given the options before `sub_start`.
    Again { sub_start: usize, end: usize },
    /// `@expand`: the unknown subcommand word `at` stands for `expansion`.
    Expanded { at: usize, expansion: Vec<String> },
    /// The call, by route.
    Call(Route<'c, 'w>),
}

/// The route a call takes: the readings of the longest route it gives in full before the
/// hole, and what the routes above it give.
pub(crate) struct Route<'c, 'w> {
    pub(crate) family: Vec<&'c Spec>,
    pub(crate) head: &'w str,
    /// Where subcommand words may begin, past the root's leading options.
    pub(crate) sub_start: usize,
    /// Whether the root's options take the word at the hole as a value.
    pub(crate) root_claims_hole: bool,
    /// Subcommand words that may be written at the hole.
    pub(crate) selectors: BTreeSet<&'c str>,
    /// Every same-named reading of the route, none if the call gives no route in full.
    pub(crate) readings: Vec<RouteReading<'c>>,
    /// The flag-keyed sections of the route.
    pub(crate) keyed: Vec<&'c Spec>,
    /// The directory the root's options name (`git -C dir`).
    pub(crate) root_cwd: Option<&'w str>,
    /// The values the options of the routes above the call give, by key.
    pub(crate) ancestors: Vec<(String, String)>,
    /// The atoms that name the route's words after its head.
    pub(crate) route_words: Vec<usize>,
    /// The options given before the route's words: by the spec of the route they belong to,
    /// its scan, and the atoms they are.
    pub(crate) leading: Vec<(&'c Spec, Scan, Range<usize>)>,
}

/// A reading of a route, with the sections the line opens in it, and its scan.
pub(crate) struct RouteReading<'c> {
    pub(crate) spec: Spec,
    pub(crate) opened: Vec<&'c Spec>,
    pub(crate) scan: Scan,
}

/// Route the call of `words` whose head is word `base`, up to word `hole`; `expand` lets
/// `@expand` providers name unknown subcommands (it runs them).
pub(crate) fn route<'c, 'w>(
    catalog: &'c dyn Catalog,
    words: &[Option<&'w str>],
    spreads: &[bool],
    base: usize,
    hole: usize,
    expand: bool,
) -> Routed<'c, 'w> {
    let Some(head) = words[base] else {
        return Routed::Unknown;
    };
    let family = catalog.family(head);
    if family.is_empty() {
        return Routed::Unknown;
    }
    // A section (`"iptables -m state"`) is keyed by a flag of a reading of the same route.
    let is_section = |s: &Spec| (s.meta().keys.iter()).any(|k| matches!(k, RouteKey::Flag { .. }));

    // Skip leading global options belonging to the root spec (`git -C /repo switch ...`,
    // `tmux -L sock kill-pane ...`, `virsh -c uri start ...`) to find where subcommand
    // routing begins!
    // Of several root readings (`ps` BSD and UNIX), the one whose leading options reach
    // furthest decides where subcommands begin.
    let mut root_spec = None;
    let mut sub_start = base + 1;
    let mut root_claims_hole = false;
    for root in (family.iter().copied()).filter(|s| s.route().len() == 1 && !is_section(s)) {
        let root_scan = Scan::of(root, words, spreads, base + 1, hole);
        root_claims_hole |= root_scan.pending.is_some()
            || root_scan.events.iter().any(|ev| {
                ev.atom == hole && matches!(ev.kind, Kind::Operand { .. } | Kind::Attached { .. })
            });
        // Advance past leading options & their operands that precede the first positional.
        let mut reach = base + 1;
        for ev in &root_scan.events {
            if ev.atom >= hole {
                break;
            }
            match ev.kind {
                Kind::Option { .. } | Kind::Attached { .. } | Kind::Operand { .. } => {
                    reach = reach.max(ev.atom + 1);
                }
                _ => break,
            }
        }
        if root_spec.is_none() || reach > sub_start {
            root_spec = Some((root, root_scan));
            sub_start = reach;
        }
    }
    // `(command --until [";"] --repeat)`: a line of several calls of the command (`tmux neww
    // ; splitw`); the words after the last `until` word before the hole are a call of their
    // own, given the options that lead the whole line (`tmux -L sock neww ; splitw`).
    let repeated = (family.iter())
        .flat_map(|s| (0..s.slots().len()).filter_map(|i| s.domain(i)))
        .find_map(|d| match d {
            Domain::Command {
                until,
                repeat: true,
                ..
            } => Some(until),
            _ => None,
        });
    if let Some(until) = repeated
        && let Some(end) = (sub_start..hole).rev().find(|&i| {
            words[i].is_some_and(|w| until.iter().any(|t| t.ends(w, &words[sub_start..i])))
        })
    {
        return Routed::Again { sub_start, end };
    }
    let mut root_cwd = None;
    // Values the options of the routes above the call give, for providers' parameters.
    let mut ancestors: Vec<(String, String)> = Vec::new();
    let mut leading = Vec::new();
    if let Some((root, root_scan)) = root_spec {
        root_cwd = (root.slots().iter().enumerate().rev())
            .find(|(_, sl)| sl.cwd)
            .and_then(|(s, _)| bound_slot_value(words, &root_scan, s, hole));
        ancestors.extend(given_by_options(root, words, &root_scan, sub_start));

        // `@expand`: an unknown subcommand word stands for the words a provider says; a
        // subcommand's `@alias` is known.
        let known = |word: &str| {
            family.iter().any(|s| {
                s.route().get(1).is_some_and(|w| w == word)
                    || (s.route().len() == 2 && s.meta().aliases.iter().any(|a| a == word))
            })
        };
        if expand
            && let Some(provider) = &root.meta().expand
            && sub_start < hole
            && let Some(word) = words[sub_start]
            && !known(word)
            && let Some(expansion) = catalog.expand(provider, word)
            && !expansion.is_empty()
        {
            return Routed::Expanded {
                at: sub_start,
                expansion,
            };
        }
        leading.push((root, root_scan, base + 1..sub_start));
    }

    // Past the options a call of `route` gives before its next word, from `from`: a
    // subcommand may follow its parent's options (`git config -f x.cfg get`).
    let parent_of = |route: &[String]| -> Option<&'c Spec> {
        (family.iter().copied()).find(|s| s.route() == route && !is_section(s))
    };
    let past_options = |route: &[String], from: usize| -> usize {
        let Some(parent) = parent_of(route) else {
            return from;
        };
        let mut next = from;
        for ev in &Scan::of(parent, words, spreads, from, hole).events {
            if ev.atom >= hole {
                break;
            }
            match ev.kind {
                Kind::Option { .. } | Kind::Attached { .. } | Kind::Operand { .. } => {
                    next = next.max(ev.atom + 1);
                }
                _ => break,
            }
        }
        next
    };
    // Whether `word` names word `k` of `spec`'s route: as spelled, by an alias of the
    // reading it ends (`@alias [neww]`), or by a prefix no sibling shares where the parent
    // allows them (`@prefix`).
    let names = |spec: &Spec, k: usize, word: &str| -> bool {
        let route = spec.route();
        if route[k] == word
            || (k + 1 == route.len() && spec.meta().aliases.iter().any(|a| a == word))
        {
            return true;
        }
        let prefixes = parent_of(&route[..k]).is_some_and(|p| p.meta().prefix_match);
        if !prefixes || word.is_empty() || !route[k].starts_with(word) {
            return false;
        }
        let siblings: BTreeSet<&str> = (family.iter())
            .filter(|s| s.route().len() > k && s.route()[..k] == route[..k])
            .map(|s| s.route()[k].as_str())
            .filter(|w| w.starts_with(word))
            .collect();
        siblings.len() == 1
    };
    // How many words of `spec`'s route the call gives before `hole` (with `head` as word 0),
    // and where the next one would be.
    let matched = |spec: &Spec| -> (usize, usize) {
        let r = spec.route();
        if r.is_empty() {
            return (0, sub_start);
        }
        let (mut m, mut next) = (1, sub_start);
        for k in 1..r.len() {
            if next < hole
                && words
                    .get(next)
                    .copied()
                    .flatten()
                    .is_some_and(|w| names(spec, k, w))
            {
                m += 1;
                next = past_options(&r[..=k], next + 1);
            } else {
                break;
            }
        }
        (m, next)
    };

    // Subcommand selectors valid right at `hole`.
    let mut selectors: BTreeSet<&'c str> = BTreeSet::new();
    if hole >= sub_start {
        for &spec in &family {
            let (m, next) = matched(spec);
            if spec.route().len() > m && next == hole {
                selectors.insert(spec.route()[m].as_str());
            }
        }
    }
    let mut route = Route {
        family: Vec::new(),
        head,
        sub_start,
        root_claims_hole,
        selectors,
        readings: Vec::new(),
        keyed: Vec::new(),
        root_cwd,
        ancestors: Vec::new(),
        route_words: Vec::new(),
        leading: Vec::new(),
    };

    // Every reading of the longest route the call gives in full before `hole`: same-named
    // externs are alternative readings, all kept until the line rules one out.
    let full = |s: &Spec| !is_section(s) && matched(s).0 == s.route().len();
    let Some(longest) = (family.iter())
        .filter(|s| full(s))
        .map(|s| s.route().len())
        .max()
    else {
        route.family = family;
        route.ancestors = ancestors;
        return Routed::Call(route);
    };
    let readings: Vec<&'c Spec> = (family.iter().copied())
        .filter(|s| full(s) && s.route().len() == longest)
        .collect();
    let words_of_route = readings[0].route();
    // Right after the last word of the route, which the parents' options may have moved.
    let scan_from = if words_of_route.len() == 1 {
        base + 1
    } else {
        let mut at = sub_start;
        for k in 1..words_of_route.len() - 1 {
            route.route_words.push(at);
            let next = past_options(&words_of_route[..=k], at + 1);
            if let Some(parent) = parent_of(&words_of_route[..=k]) {
                let scan = Scan::of(parent, words, spreads, at + 1, hole);
                ancestors.extend(given_by_options(parent, words, &scan, next));
                leading.push((parent, scan, at + 1..next));
            }
            at = next;
        }
        route.route_words.push(at);
        at + 1
    };
    route.keyed = (family.iter().copied())
        .filter(|s| is_section(s) && s.route() == words_of_route)
        .collect();
    route.readings = (readings.iter())
        .map(|reading| {
            let (spec, opened) =
                open_sections(reading, &route.keyed, words, spreads, scan_from, hole);
            let scan = Scan::of(&spec, words, spreads, scan_from, hole);
            RouteReading { spec, opened, scan }
        })
        .collect();
    if words_of_route.len() > 1 {
        route.leading = leading;
    }
    route.family = family;
    route.ancestors = ancestors;
    Routed::Call(route)
}

/// `reading` with the flag-keyed sections the line opens, and those sections. A section stays
/// open once its flag is given its value, its slots joining the reading's; for a flag that is
/// `@last-wins`, only the section of its last value is open. Opening a section may let a later
/// flag be read, so this repeats until nothing more opens.
fn open_sections<'s>(
    reading: &Spec,
    keyed: &[&'s Spec],
    words: &[Option<&str>],
    spreads: &[bool],
    from: usize,
    hole: usize,
) -> (Spec, Vec<&'s Spec>) {
    let mut opened: Vec<&Spec> = Vec::new();
    let mut spec = reading.clone();
    for _ in 0..=keyed.len() {
        let scan = Scan::of(&spec, words, spreads, from, hole);
        let now: Vec<&Spec> = (keyed.iter().copied())
            .filter(|section| {
                section.meta().keys.iter().all(|key| match key {
                    RouteKey::Flag { name, value } => {
                        let given = given_to(&spec, words, &scan, name, hole);
                        match value {
                            None => !given.is_empty(),
                            // `@last-wins [-m]` names the option however it is spelled.
                            Some(value)
                                if (reading.meta().last_wins.iter()).any(|w| {
                                    reading
                                        .option(w)
                                        .is_some_and(|s| reading.option(name) == Some(s))
                                }) =>
                            {
                                given.last() == Some(&value.as_str())
                            }
                            Some(value) => given.contains(&value.as_str()),
                        }
                    }
                    RouteKey::Hole(_) => true,
                })
            })
            .collect();
        if now.len() == opened.len() && now.iter().zip(&opened).all(|(a, b)| std::ptr::eq(*a, *b)) {
            break;
        }
        opened = now;
        spec = reading.with_sections(opened.iter().copied());
    }
    (spec, opened)
}

/// Why the line rules a reading out, if it does: a word it cannot read (an unknown option, a
/// word past its positionals, a value its sequence cannot read whole) or options its rules
/// forbid together, the word at the cursor aside.
pub(crate) fn ruled_out(call: &Call<'_, '_>, catalog: &dyn Catalog) -> Option<&'static str> {
    let (spec, words, scan, hole) = (call.spec, call.words, call.scan, call.hole);
    // What the reading gives, and where it runs: a written value is looked for among the rows
    // its joins with the rest of the line leave, as kept for that directory.
    let given = std::cell::OnceCell::new();
    let cwd = call_cwd(spec, words, scan, hole, call.inherited.cwd);
    for ev in scan.events.iter().filter(|ev| ev.atom != hole) {
        let (slot, text) = match ev.kind {
            Kind::Unknown => return Some("unknown-option"),
            Kind::Positional { slot: None } => return Some("extra-word"),
            Kind::Operand { slot } | Kind::Positional { slot: Some(slot) } => {
                (slot, words[ev.atom])
            }
            Kind::Attached { slot } => (slot, words[ev.atom].and_then(|w| w.get(ev.sub.clone()))),
            _ => continue,
        };
        if let (
            Some(Domain::Sequence {
                id,
                granularity: Granularity::Chars,
            }),
            Some(text),
        ) = (spec.domain(slot), text)
            && !(spec.sequences().parse(*id, Input::Chars(text), None)).is_ok_and(|p| p.complete)
        {
            return Some("unreadable-value");
        }
        if let (Some(Domain::Table(table)), Some(text)) = (spec.domain(slot), text)
            && !fits_table(
                table,
                text,
                catalog,
                cwd,
                given.get_or_init(|| call.declared()),
            )
        {
            return Some("unknown-value");
        }
    }
    let written: Vec<usize> = (scan.events.iter())
        .filter(|ev| ev.atom != hole)
        .filter_map(|ev| match ev.kind {
            Kind::Option { slot } => Some(slot),
            _ => None,
        })
        .collect();
    (!spec.standing(&written).broken.is_empty()).then_some("broken-rule")
}

/// Whether `text`, written for a slot that offers a column of `table`, can be one of its values:
/// checked only against a `const` table or rows the provider gave already in the directory
/// `cwd` ([`Catalog::kept_table`]), among the rows its fixed cells and its joins with what the
/// reading `given` leave; without a column (a custom completer's list), never.
fn fits_table(
    table: &TableDomain,
    text: &str,
    catalog: &dyn Catalog,
    cwd: Option<&str>,
    given: &Given,
) -> bool {
    let Some(column) = &table.column else {
        return true;
    };
    let rows = match &table.source {
        TableSource::Const(rows) => Arc::clone(rows),
        TableSource::Provider(name) if table.params.is_empty() => {
            match catalog.kept_table(name, cwd) {
                Some(rows) => rows,
                None => return true,
            }
        }
        TableSource::Provider(_) => return true,
    };
    if rows.column(column).is_none() {
        return true;
    }
    let joined = |row: &[String]| {
        (table.joins.iter()).all(|join| {
            let values = values_of(given, &join.key);
            join.column == *column
                || values.is_empty()
                || rows.column(&join.column).is_none()
                || rows
                    .cell(row, &join.column)
                    .is_some_and(|c| values.contains(&c))
        })
    };
    (rows.rows().iter())
        .filter(|row| (table.fixed.iter()).all(|(k, v)| rows.cell(row, k) == Some(v.as_str())))
        .filter(|row| joined(row))
        .any(|row| rows.cell(row, column) == Some(text))
}

/// Offer the values sections key a flag by where that flag's value is at the cursor (`-m ⌶`
/// offers `state` for `"iptables -m state"`).
#[allow(clippy::too_many_arguments)]
fn harvest_section_values(
    spec: &Spec,
    keyed: &[&Spec],
    atoms: &[Atom<'_>],
    scan: &Scan,
    hole: usize,
    typed_in_hole: usize,
    fits: &dyn Fn(&str, &str) -> bool,
    sections: &mut Vec<Section>,
) {
    let word = atoms[hole].text.unwrap_or("");
    let at = word.floor_char_boundary(typed_in_hole.min(word.len()));
    let Some(ev) = scan.at(hole, at) else { return };
    let (slot, range) = match ev.kind {
        Kind::Operand { slot } => (slot, 0..word.len()),
        Kind::Attached { slot } => (slot, ev.sub.clone()),
        _ => return,
    };
    let flag = &spec.slots()[slot];
    if flag.kind != SlotKind::Option {
        return;
    }
    let mut values: Vec<&str> = Vec::new();
    for section in keyed {
        for key in &section.meta().keys {
            if let RouteKey::Flag {
                name,
                value: Some(value),
            } = key
                && (*name == flag.name || flag.short.as_ref() == Some(name))
                && !values.contains(&value.as_str())
            {
                values.push(value);
            }
        }
    }
    let typed = word.get(range.start..at.max(range.start)).unwrap_or("");
    values.retain(|v| fits(typed, v));
    if values.is_empty() {
        return;
    }
    let key = spec.key(slot);
    let at_slot = sections
        .iter()
        .position(|s| s.owner.key == key && s.owner.part == Part::Value);
    let section = match at_slot {
        Some(i) => &mut sections[i],
        None => {
            sections.push(Section {
                owner: Owner {
                    key,
                    part: Part::Value,
                },
                replace: Some(sub_range(&atoms[hole], range.clone())),
                witness: None,
                notes: Vec::new(),
                offers: Vec::new(),
                verdict: Verdict::Offered,
            });
            sections.last_mut().expect("just pushed")
        }
    };
    for value in values {
        if !section.offers.iter().any(|o| o.value == value) {
            push_offer(section, &atoms[hole], &range, value, None, Part::Value);
        }
    }
    section.verdict = Verdict::Offered;
}

/// The sections of each reading, those of readings the line rules out left out (unless it rules
/// them all out), and a reading whose joins leave nothing at the cursor giving way to one that
/// offers. Where several readings remain, each section says whose it is; one the same as an
/// earlier reading's is said once.
fn merge_readings(answers: Vec<(Vec<Section>, bool)>, sections: &mut Vec<Section>) {
    let of = answers.len();
    let any_alive = answers.iter().any(|(_, alive)| *alive);
    let offers = |own: &[Section]| own.iter().any(|s| !s.offers.is_empty());
    let joined_away = |own: &[Section]| {
        !offers(own)
            && own
                .iter()
                .any(|s| s.verdict == Verdict::Empty("join-empty"))
    };
    let pool: Vec<(usize, Vec<Section>)> = (answers.into_iter().enumerate())
        .filter(|(_, (_, alive))| *alive || !any_alive)
        .map(|(i, (own, _))| (i, own))
        .collect();
    let some_offer = pool.iter().any(|(_, own)| offers(own));
    let pool: Vec<(usize, Vec<Section>)> = (pool.into_iter())
        .filter(|(_, own)| !(some_offer && joined_away(own)))
        .collect();
    let labelled = pool.len() > 1;
    for (index, own) in pool {
        for mut section in own {
            let same = |other: &Section| {
                other.owner == section.owner
                    && other.replace == section.replace
                    && other.offers == section.offers
                    && other.verdict == section.verdict
            };
            if sections.iter().any(same) {
                continue;
            }
            if labelled {
                section.notes.push(Note::Reading {
                    index: index + 1,
                    of,
                });
            }
            sections.push(section);
        }
    }
}
