//! The declarative completion router built directly over `nu-protocol` [`ExternDecl`]s.
//!
//! One [`Router`] constructs a [`RouteTree`] per family head and produces:
//! - a structured [`Answer`] used for live completions and `completion why` / `preview` / `inspect`;
//! - a syntax-only [`CallHelp`] used for status-line signature help (never running providers).

use crate::{
    call_view::{
        CallView, OptionArity, OptionView, PosKind, PosShape, RuleKind, RuleView,
        effective_placeholder, format_shape_label, is_sequence_shape, list_words,
        parse_terminators, shape_and_completion,
    },
    earley::{Compiled, Cursor, Expect, Granularity, Input},
    scan::{
        Kind, Scan, argv_of_words_command, cluster_mentions_option, is_leader, positionals_for,
        spelling_of, starts_option,
    },
    script::{Quoting, encode_for_quoting, split_simple_command},
    table::Table,
    values::{
        BoundVal, Call, Given, option_given, provider_params, superseded_switches, switch_given,
        values_for_join,
    },
};
use nu_protocol::{
    BuiltinTable, Completion, DeclId, Delegation, ElementKind, ExternDecl, RoutePart, Signature,
    SyntaxShape, TableRef, TableSource, TypeAliasId,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    ops::Range,
    sync::Arc,
};

/// The most options a typed name may mean for their values to be offered with it.
const MAX_JOINED_OPTIONS: usize = 3;
pub(crate) const MAX_DEPTH: usize = 8;

/// Where a command runs: here, or the remote world a destination was admitted as.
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

/// What a remote destination (`ssh prod`) was admitted as (`completion admit`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Admission {
    Known(World),
    Denied,
    Unresolved,
    Ambiguous(Vec<World>),
}

/// Host-supplied declarations, type aliases, providers, and system tables for [`Router`].
pub trait Catalog {
    /// All visible extern declarations in the family headed by `head`.
    fn family(&self, head: &str) -> Vec<Arc<ExternDecl>>;

    /// Resolve a `TypeAliasId` to its `(name, shape)`.
    fn resolve_type(&self, _id: TypeAliasId) -> Option<(String, SyntaxShape)> {
        None
    }

    /// Flag-keyed extern sections scoped to a word-level type (`"ff-output -f mp4"`).
    fn type_sections(&self, _id: TypeAliasId) -> Vec<Arc<ExternDecl>> {
        Vec::new()
    }

    /// The world a remote destination was admitted as.
    fn world(&self, _destination: &str) -> Admission {
        Admission::Unresolved
    }

    /// Built-in host system values (`users`, `groups`, `processes`, `signals`, `env`, `hosts`).
    fn system(
        &self,
        _table: BuiltinTable,
        _world: &World,
    ) -> Option<Vec<(String, Option<String>)>> {
        None
    }

    /// Commands available to run in `world` (`PATH` executables and visible known externs) that
    /// match `fits(typed, name)`, for resolving the first word of `string@command` / command-line
    /// delegations. Returning `None` leaves the slot as `Verdict::Deferred(Deferred::CommandLine)`.
    fn commands(
        &self,
        _world: &World,
        _typed: &str,
        _fits: &dyn Fn(&str, &str) -> bool,
    ) -> Option<Vec<(String, Option<String>)>> {
        None
    }

    /// The signature of a provider declaration, used for its name and parameter metadata.
    fn provider_signature(&self, _decl_id: DeclId) -> Option<Arc<Signature>> {
        None
    }

    /// Run provider `decl_id` in the local world with parameters bound by name and `asked`.
    fn provide_table(
        &self,
        _decl_id: DeclId,
        _params: &[(String, Vec<String>)],
        _asked: &Asked<'_>,
    ) -> Option<Provided> {
        None
    }

    /// True when bare provider `decl_id` returned a custom-completer envelope (`{builtin: ...}`,
    /// `{delegate: ...}`, `{completions: ..., options: ...}`, or `null`) rather than a table.
    fn is_custom_envelope(
        &self,
        _decl_id: DeclId,
        _params: &[(String, Vec<String>)],
        _asked: &Asked<'_>,
    ) -> bool {
        false
    }

    /// `@expand`: words an unknown subcommand `word` stands for (`co` -> `["checkout"]`).
    fn expand(&self, _provider: DeclId, _word: &str) -> Option<Vec<String>> {
        None
    }

    /// `@expand`: all expandable alias names and optional descriptions offered at dispatch (Gap 8).
    fn expand_names(&self, _provider: DeclId) -> Vec<(String, Option<String>)> {
        Vec::new()
    }

    /// Cached fresh rows for `decl_id` with no parameters in `cwd` (without running it).
    fn kept_table(&self, _decl_id: DeclId, _cwd: Option<&str>) -> Option<Arc<Table>> {
        None
    }
}

/// Whether provider `decl_id` declares `token` (matching what is typed itself).
pub(crate) fn provider_narrows(catalog: &dyn Catalog, decl_id: DeclId) -> bool {
    catalog.provider_signature(decl_id).is_some_and(|sig| {
        (sig.required_positional.iter())
            .chain(&sig.optional_positional)
            .any(|p| p.name == "token")
            || sig.named.iter().any(|f| f.long == "token")
    })
}

/// Display name of provider `decl_id`, for explanations and witnesses.
pub(crate) fn provider_name(catalog: &dyn Catalog, decl_id: DeclId) -> String {
    catalog
        .provider_signature(decl_id)
        .map(|sig| sig.name.clone())
        .unwrap_or_else(|| format!("decl#{}", decl_id.get()))
}

/// How fresh a provider's answer is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Freshness {
    #[default]
    Fresh,
    Stale,
    Refreshing,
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
    pub typed: &'a str,
    pub words: Vec<&'a str>,
    pub span: Range<usize>,
    pub cwd: Option<&'a str>,
}

impl<'a> Asked<'a> {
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

// --- Input Atom & Output Answer ---

/// One word of a call passed to [`Router::answer`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Atom<'a> {
    pub text: Option<&'a str>,
    pub spread: bool,
    pub span: Range<usize>,
    pub inner: Option<Range<usize>>,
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
    /// True when this offer is the short spelling (`-f`) of an option that also has a long name
    /// (`--foo`). The line editor hides redundant short siblings at bare `-` (matching
    /// `Source::Flags`) while keeping them when the user specifically types `-f`.
    pub short_of_long: bool,
    /// True when a provider declaring `token` already narrowed its own candidates.
    pub pre_filtered: bool,
    /// True when a bare whole-word `@provider` returned an already-quoted custom-completer string.
    pub raw_custom: bool,
    /// True when this offer is an empty-range sequence literal following an open/unmatched hole
    /// (kept only when no primary offers or deferred completions exist for the cursor).
    pub(crate) fallback_literal: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Note {
    Blocked {
        candidate: String,
        rule: RuleKind,
        other: String,
        label: Option<String>,
    },
    AlreadyGiven(String),
    MissingObligation(RuleKind, Vec<String>),
    Spent {
        candidate: String,
    },
    Reading {
        index: usize,
        of: usize,
    },
    Opened(String),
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
    Custom(DeclId),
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
    /// True when this section resolved the head word of a delegated command line
    /// (`string@command` / `string@(command ...)`).
    pub delegated: bool,
}

impl Section {
    pub(crate) fn new(
        key: Vec<String>,
        part: Part,
        replace: Option<Range<usize>>,
        verdict: Verdict,
    ) -> Self {
        Self {
            owner: Owner { key, part },
            replace,
            witness: None,
            notes: Vec::new(),
            offers: Vec::new(),
            verdict,
            delegated: false,
        }
    }

    pub(crate) fn opaque(key: Vec<String>, part: Part, reason: &str) -> Self {
        Self::new(key, part, None, Verdict::Opaque(reason.into()))
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Answer {
    pub sections: Vec<Section>,
}

impl Answer {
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
                Verdict::Deferred(Deferred::Custom(id)) => {
                    use std::fmt::Write as _;
                    let _ = write!(head, " defer=custom({})", id.get());
                }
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

// --- Syntax-only CallHelp for Status Line (Lead Req #1) ---

/// Summary of one positional slot in a reading's signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotSummary {
    pub name: String,
    pub shape: String,
    pub optional: bool,
    pub rest: bool,
    pub description: Option<String>,
}

/// The active slot directly under the cursor in one reading.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ActiveSlot {
    /// Cursor is at a flag's value (`-t <target-session>` or `--color=<when>`).
    FlagValue {
        spelling: String,
        shape: String,
        description: Option<String>,
        optional_attached: bool,
    },
    /// Cursor is at a positional slot.
    Positional(SlotSummary),
    /// Cursor is inside a sequence-typed slot or glued flag, showing what pieces are expected.
    Sequence {
        slot_name: String,
        expected: Vec<String>,
        description: Option<String>,
    },
    /// Cursor is at a subcommand dispatch position.
    Subcommand { choices: Vec<String> },
    /// Cursor is typing an option name (`-` or `--...`).
    OptionName,
    /// Cursor is inside a delegated command line (`sudo git ...`).
    Delegated,
    /// No further positional slot is declared by this reading.
    None,
}

/// Syntax-only help for one alive reading at the cursor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadingHelp {
    pub active: ActiveSlot,
    /// Remaining positional slots after `active` (excluding already-satisfied ones).
    pub remaining: Vec<SlotSummary>,
    pub description: String,
}

/// Syntax-only signature help at the cursor derived directly from [`ExternDecl`] readings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallHelp {
    pub route: Vec<String>,
    pub readings: Vec<ReadingHelp>,
}

/// Wrapper that exposes only syntax (`family`, `resolve_type`, `type_sections`) so status-line
/// inspection and highlighting can never run providers or touch system/world state.
#[derive(Clone, Copy)]
pub(crate) struct SyntaxOnlyCatalog<'c>(pub(crate) &'c dyn Catalog);

impl Catalog for SyntaxOnlyCatalog<'_> {
    fn family(&self, head: &str) -> Vec<Arc<ExternDecl>> {
        self.0.family(head)
    }
    fn resolve_type(&self, id: TypeAliasId) -> Option<(String, SyntaxShape)> {
        self.0.resolve_type(id)
    }
    fn type_sections(&self, id: TypeAliasId) -> Vec<Arc<ExternDecl>> {
        self.0.type_sections(id)
    }
}

// --- Router ---

#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct Inherited<'a> {
    pub(crate) cwd: Option<&'a str>,
    pub(crate) values: &'a [BoundVal],
}

pub struct Router<'a> {
    pub catalog: &'a dyn Catalog,
    pub world: &'a World,
}

impl<'a> Router<'a> {
    /// Route a call represented by `atoms` with cursor inside atom `hole` at decoded offset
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
        let has_primary = sections.iter().any(|sec| {
            sec.delegated
                || matches!(sec.verdict, Verdict::Deferred(_))
                || sec.offers.iter().any(|o| !o.fallback_literal)
        });
        if has_primary {
            for sec in &mut sections {
                sec.offers.retain(|o| !o.fallback_literal);
            }
            sections
                .retain(|sec| !sec.offers.is_empty() || !matches!(sec.verdict, Verdict::Offered));
        }
        Answer { sections }
    }

    /// Syntax-only signature help at the cursor, derived directly from [`ExternDecl`] readings.
    /// Never runs providers or shell hooks.
    pub fn describe_at(
        &self,
        atoms: &[Atom<'_>],
        hole: usize,
        typed_in_hole: usize,
    ) -> Option<CallHelp> {
        let syntax = SyntaxOnlyCatalog(self.catalog);
        describe_call(&syntax, atoms, 0, hole, typed_in_hole, 0)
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
            route
                .readings
                .iter()
                .any(|r| starts_option(&r.view, word) || is_leader(&r.view, word))
                || word == "-"
        };
        let selector_names: BTreeSet<String> =
            route.selectors.iter().map(|(s, _)| s.clone()).collect();
        if !route.node_claims_hole && !route.selectors.is_empty() && !option_like(typed) {
            let replace = atoms[hole].span.clone();
            let mut section = Section::new(
                route.route_key.clone(),
                Part::Dispatch,
                Some(replace.clone()),
                Verdict::Offered,
            );
            for (sel, desc) in &route.selectors {
                if fits(typed, sel) {
                    section.offers.push(Offer {
                        value: sel.clone(),
                        insert: sel.clone(),
                        replace: replace.clone(),
                        description: desc.clone(),
                        kind: Part::Dispatch,
                        short_of_long: false,
                        pre_filtered: false,
                        raw_custom: false,
                        fallback_literal: false,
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
        let check_alive = route.readings.len() > 1;
        let mut answers = Vec::with_capacity(route.readings.len());
        for reading in &route.readings {
            let (view, scan) = (&reading.view, &reading.scan);
            let call = Call {
                view,
                atoms,
                words: &words,
                scan,
                hole,
                fits,
                inherited,
                depth,
            };
            let alive = !check_alive || ruled_out(&call, self.catalog).is_none();
            let mut own = Vec::new();
            self.answer_site(&call, typed_in_hole, &selector_names, &mut own);
            harvest_section_values(
                view,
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

    fn answer_options_and_value(&self, cx: &Call<'_, '_>, at: usize, sections: &mut Vec<Section>) {
        self.answer_options(cx, at, sections);
        self.answer_option_word_as_value(cx, at, sections);
    }

    fn answer_site(
        &self,
        cx: &Call<'_, '_>,
        typed_in_hole: usize,
        selectors: &BTreeSet<String>,
        sections: &mut Vec<Section>,
    ) {
        let (view, atoms, words, scan, hole) = (cx.view, cx.atoms, cx.words, cx.scan, cx.hole);
        let value = words[hole].unwrap_or("");
        let at = typed_in_hole.min(value.len());
        let whole = 0..value.len();
        let ev = scan.at(hole, at).cloned();
        match ev.map(|e| (e.kind, e.sub)) {
            Some((Kind::Tail { slot }, _)) => {
                if is_leader(view, value) && scan.options_allowed_at_hole {
                    self.answer_options_and_value(cx, at, sections);
                } else {
                    self.answer_tail(cx, slot, typed_in_hole, sections);
                }
            }
            Some((Kind::Body { slot }, _)) => self.answer_body(cx, slot, typed_in_hole, sections),
            Some((Kind::Operand { slot }, _))
                if let Some(holes) = view.options[slot].word_holes() =>
            {
                let run = cx.operand_run(slot, hole);
                let key = view.option_key(slot);
                self.answer_words(cx, &key, holes, run, typed_in_hole, sections);
            }
            Some((Kind::Attached { slot }, _)) if view.options[slot].is_glued() => {
                self.answer_glued(cx, slot, at, sections);
            }
            Some((Kind::Operand { slot }, _)) | Some((Kind::Attached { slot }, _)) => {
                let range = match scan.at(hole, at).map(|e| (&e.kind, &e.sub)) {
                    Some((Kind::Attached { .. }, sub)) => sub.clone(),
                    _ => whole,
                };
                let key = view.option_key(slot);
                let opt = &view.options[slot];
                let bind_key = opt.bind_key();
                if let Some(shape) = opt.value_shape() {
                    self.answer_shape(
                        cx,
                        &key,
                        shape,
                        None,
                        Some(&bind_key),
                        range,
                        at,
                        Part::Value,
                        &BTreeSet::new(),
                        sections,
                    );
                } else {
                    sections.push(Section::new(
                        key,
                        Part::Value,
                        Some(sub_range(&atoms[hole], range)),
                        Verdict::Deferred(Deferred::Fallback),
                    ));
                }
            }
            Some((Kind::Positional { slot: Some(slot) }, _)) => {
                if is_leader(view, value) && scan.options_allowed_at_hole {
                    self.answer_options_and_value(cx, at, sections);
                } else {
                    // A word that could be an optional positional could as well be any one after
                    // it, up to and including the first that must be written:
                    // `(revision)? file` offers revisions and files alike. A rest after it is
                    // only reached once the optional ones are filled, as Nushell reads them.
                    let after_term = scan
                        .events
                        .iter()
                        .any(|e| e.atom < hole && e.kind == Kind::Terminator);
                    let active = positionals_for(view, after_term);
                    let mut slots = vec![slot];
                    if let Some(mut idx) = active.iter().position(|&p| p == slot) {
                        while view.positionals[active[idx]].kind == PosKind::Optional
                            && let Some(&next) = active.get(idx + 1)
                            && view.positionals[next].kind != PosKind::Rest
                        {
                            slots.push(next);
                            idx += 1;
                        }
                    }
                    for slot in slots {
                        let pos = &view.positionals[slot];
                        let key = view.positional_key(slot);
                        match &pos.shape {
                            PosShape::Literal(word) => {
                                let typed = value.get(..at).unwrap_or("");
                                let mut sec = Section::new(
                                    key,
                                    Part::Positional,
                                    Some(sub_range(&atoms[hole], whole.clone())),
                                    Verdict::Offered,
                                );
                                if !selectors.contains(word) && (cx.fits)(typed, word) {
                                    push_offer(
                                        &mut sec,
                                        &atoms[hole],
                                        &whole,
                                        word,
                                        pos.description.clone(),
                                        Part::Positional,
                                    );
                                }
                                if sec.offers.is_empty() {
                                    sec.verdict = Verdict::Empty("no-match");
                                }
                                sections.push(sec);
                            }
                            PosShape::Single(shape) => {
                                self.answer_shape(
                                    cx,
                                    &key,
                                    shape,
                                    Some(&pos.name),
                                    Some(pos.bind_key()),
                                    whole.clone(),
                                    at,
                                    Part::Positional,
                                    selectors,
                                    sections,
                                );
                            }
                            PosShape::Words(holes) => {
                                self.answer_words(
                                    cx,
                                    &key,
                                    holes,
                                    hole..words.len(),
                                    typed_in_hole,
                                    sections,
                                );
                            }
                        }
                    }
                }
            }
            Some((Kind::Positional { slot: None }, _)) => {
                // A truly bare `extern foo []` (no options, no positionals, no subcommands) or
                // a command-wide `@complete` defers to fallback/files (stray_paths.rs); an extern
                // that declared specific flags/positionals owns the call and does not fall back.
                if (view.is_bare_empty() && selectors.is_empty()) || view.has_command_wide {
                    sections.push(Section::new(
                        view.route.clone(),
                        Part::Positional,
                        Some(sub_range(&atoms[hole], whole)),
                        Verdict::Deferred(Deferred::Fallback),
                    ));
                }
            }
            Some((Kind::Option { .. } | Kind::Name, _)) => {
                self.answer_options_and_value(cx, at, sections);
            }
            Some((Kind::Unproved, _)) if starts_option(view, value) => {
                self.answer_options_and_value(cx, at, sections);
            }
            Some((Kind::Unproved, _)) => {
                sections.push(Section::opaque(
                    view.route.clone(),
                    Part::Call,
                    "unproved-preceding-word",
                ));
            }
            _ => {}
        }
    }

    fn answer_options(&self, cx: &Call<'_, '_>, at: usize, sections: &mut Vec<Section>) {
        let (view, atoms, scan, hole, fits) = (cx.view, cx.atoms, cx.scan, cx.hole, cx.fits);
        let value = atoms[hole].text.unwrap_or("");
        let name_end = spelling_of(value).len();
        let typed = &value[..value.floor_char_boundary(at.min(name_end))];
        let replace = sub_range(&atoms[hole], 0..name_end);

        let written: Vec<usize> = scan
            .events
            .iter()
            .filter(|e| e.atom != hole)
            .filter_map(|e| match e.kind {
                Kind::Option { slot } => Some(slot),
                _ => None,
            })
            .collect();
        let standing = view.standing(&written);
        let is_single_use = |idx: usize| {
            view.options[idx].once
                || view.rules.iter().any(|r| {
                    matches!(r.kind, RuleKind::AtMostOne | RuleKind::ExactlyOne)
                        && r.group.contains(&idx)
                })
        };

        let mut section = Section::new(
            view.route.clone(),
            Part::OptionName,
            Some(replace.clone()),
            Verdict::Offered,
        );
        section.notes = standing
            .missing
            .iter()
            .map(|(r, g)| Note::MissingObligation(*r, g.iter().map(|s| (*s).to_owned()).collect()))
            .collect();

        let mut offered_any = false;
        let mut valued: Vec<(usize, &str)> = Vec::new();
        let mut glued_at_leader: Vec<usize> = Vec::new();

        for (idx, opt) in view.options.iter().enumerate() {
            if is_single_use(idx) && written.contains(&idx) {
                section.notes.push(Note::AlreadyGiven(opt.name.clone()));
                continue;
            }
            if let Some((rule, other)) = view.blocked_by(&written, idx) {
                section.notes.push(Note::Blocked {
                    candidate: opt.name.clone(),
                    rule: rule.kind,
                    other: other.to_owned(),
                    label: rule.label.clone(),
                });
                continue;
            }
            // Gap J: when typing exactly the leading literal of a glued option (`+` of
            // `+<toolchain>`, `-I` of `-I<dir>`), complete its glued hole directly!
            if opt.is_glued() && !typed.is_empty() && typed == opt.leading {
                glued_at_leader.push(idx);
                continue;
            }
            let has_long = opt.leading.starts_with("--");
            let short_typed = typed.len() > 1 && typed.starts_with('-') && !typed.starts_with("--");
            let prefer_short =
                short_typed && opt.short.as_deref().is_some_and(|s| s.starts_with(typed));
            let spellings = if prefer_short {
                [opt.short.as_deref(), Some(opt.leading.as_str())]
            } else {
                [Some(opt.leading.as_str()), opt.short.as_deref()]
            };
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
                if opt.takes_value() {
                    valued.push((idx, spelling));
                }
                let short_of_long = has_long && opt.short.as_deref() == Some(spelling);
                offered_any = true;
                section.offers.push(Offer {
                    value: spelling.to_owned(),
                    insert: spelling.to_owned(),
                    replace: replace.clone(),
                    description: opt.description.clone(),
                    kind: Part::OptionName,
                    short_of_long,
                    pre_filtered: false,
                    raw_custom: false,
                    fallback_literal: false,
                });
            }
        }

        let joined: Vec<(usize, &str, &str)> = (valued.into_iter())
            .filter_map(|(idx, spelling)| match spelling.starts_with("--") {
                true => (typed.len() > 2).then_some((idx, spelling, "=")),
                false => (spelling == typed).then_some((idx, spelling, "")),
            })
            .collect();
        if joined.len() <= MAX_JOINED_OPTIONS {
            for (idx, spelling, joiner) in joined {
                let described = view.options[idx].description.clone();
                for (val, description) in self.option_values(view, idx) {
                    let form = format!("{spelling}{joiner}{val}");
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

        // Emit glued hole offers for options whose leading literal is already typed in full (Gap J).
        for idx in glued_at_leader {
            self.answer_glued(cx, idx, at, sections);
        }

        // Extend a valid multi-letter short switch cluster (`pm -Sy⌶` -> `-Syu`, `-Syy`).
        if !offered_any
            && typed.len() > 2
            && typed.starts_with('-')
            && !typed.starts_with("--")
            && !typed.contains('=')
        {
            let hole_events: Vec<_> = scan.of_atom(hole).collect();
            if !hole_events.is_empty()
                && hole_events.iter().all(|ev| {
                    matches!(ev.kind, Kind::Option { slot } if view.options[slot].arity == OptionArity::Switch)
                })
            {
                let mut cluster_written = written.clone();
                for ev in &hole_events {
                    if let Kind::Option { slot } = ev.kind {
                        cluster_written.push(slot);
                    }
                }
                for (idx, opt) in view.options.iter().enumerate() {
                    if opt.arity != OptionArity::Switch {
                        continue;
                    }
                    let Some(letter) = opt
                        .short_letter()
                        .or_else(|| opt.leading.strip_prefix('-'))
                        .filter(|s| s.chars().count() == 1)
                    else {
                        continue;
                    };
                    if (is_single_use(idx) && cluster_written.contains(&idx))
                        || view.blocked_by(&cluster_written, idx).is_some()
                    {
                        continue;
                    }
                    let form = format!("{typed}{letter}");
                    push_offer(
                        &mut section,
                        &atoms[hole],
                        &(0..name_end),
                        &form,
                        opt.description.clone(),
                        Part::OptionName,
                    );
                    offered_any = true;
                }
            }
        }

        if offered_any || !section.notes.is_empty() || sections.is_empty() {
            if !offered_any && section.notes.is_empty() {
                section.verdict = Verdict::Empty("no-match");
            }
            sections.push(section);
        }
    }

    fn option_values(&self, view: &CallView, opt_idx: usize) -> Vec<(String, Option<String>)> {
        let Some(shape) = view.options[opt_idx].value_shape() else {
            return Vec::new();
        };
        let (base, completion) = shape_and_completion(self.catalog, shape);
        match (completion, base) {
            (Some(Completion::List(words)), _) => {
                list_words(&words).into_iter().map(|w| (w, None)).collect()
            }
            (Some(Completion::Table(source)), _) => match &source.table {
                TableRef::Builtin(BuiltinTable::Cwd | BuiltinTable::None) => Vec::new(),
                TableRef::Builtin(table) => {
                    self.catalog.system(*table, self.world).unwrap_or_default()
                }
                _ => Vec::new(),
            },
            (None, SyntaxShape::Boolean) => {
                vec![("true".into(), None), ("false".into(), None)]
            }
            _ => Vec::new(),
        }
    }

    fn answer_option_word_as_value(
        &self,
        cx: &Call<'_, '_>,
        at: usize,
        sections: &mut Vec<Section>,
    ) {
        let (view, atoms, words, scan, hole, fits) =
            (cx.view, cx.atoms, cx.words, cx.scan, cx.hole, cx.fits);
        let after_term = scan
            .events
            .iter()
            .any(|e| e.atom < hole && e.kind == Kind::Terminator);
        let positionals = positionals_for(view, after_term);
        let taken = (scan.events.iter())
            .filter(|event| event.atom < hole)
            .filter(|event| {
                matches!(
                    event.kind,
                    Kind::Positional { slot: Some(slot) }
                        if view.positionals[slot].kind != PosKind::Rest
                            && positionals.contains(&slot)
                )
            })
            .count();
        let rest = positionals
            .last()
            .copied()
            .filter(|&p| view.positionals[p].kind == PosKind::Rest);
        let Some(slot) = positionals.get(taken).copied().or(rest) else {
            return;
        };

        let pos = &view.positionals[slot];
        let hole_word = words[hole].unwrap_or("");

        // Gap 7: at bare `-` (or any `-...` word), a word-level sequence rest (e.g. `find-expr`)
        // offers its flags and `-`-prefixed literals with descriptions, without delegating a
        // trailing `...command` (so `sudo --back` stays on `sudo`'s options).
        if let PosShape::Words(holes) = &pos.shape {
            let run_start = scan.tail_start().unwrap_or(hole);
            let Some(rel_hole) = hole.checked_sub(run_start) else {
                return;
            };
            let inline = !(holes.len() == 1
                && matches!(holes[0].shape.strip_completion(), SyntaxShape::TypeRef(_)));
            let compiled = Compiled::for_words(self.catalog, holes, &cx.view.join_keys, inline);
            let tail: Vec<Option<&str>> = words[run_start..words.len()].to_vec();
            let cursor = Cursor {
                at: rel_hole,
                offset: at,
                fits,
            };
            let Ok(parse) = compiled.parse(Input::Words(&tail), Some(cursor)) else {
                return;
            };
            let mut sec = Section::new(
                view.positional_key(slot),
                Part::OptionName,
                None,
                Verdict::Offered,
            );
            for cand in &parse.candidates {
                let range = cand.replace.clone();
                let typed = hole_word
                    .get(range.start..at.max(range.start))
                    .unwrap_or("");
                match &cand.expect {
                    Expect::Flag(flag) => {
                        let flag = compiled.flag(*flag);
                        push_offer(
                            &mut sec,
                            &atoms[hole],
                            &range,
                            &flag.spelling,
                            flag.description.clone(),
                            Part::OptionName,
                        );
                    }
                    Expect::Literal(text)
                        if text.starts_with('-') && typed != text && fits(typed, text) =>
                    {
                        push_offer(&mut sec, &atoms[hole], &range, text, None, Part::Value);
                    }
                    _ => {}
                }
            }
            if !sec.offers.is_empty() {
                sec.replace = sec.offers.first().map(|o| o.replace.clone());
                sections.push(sec);
            }
            return;
        }

        if let Some(command) = argv_of_words_command(view, self.catalog, slot) {
            let start = scan.tail_start().unwrap_or(hole);
            self.answer_argv_of_words(cx, &command, start, at, sections);
            return;
        }

        let rest_started = pos.kind == PosKind::Rest
            && scan
                .events
                .iter()
                .any(|ev| ev.atom < hole && ev.kind == Kind::Positional { slot: Some(slot) });
        let takes_dashes = match &pos.shape {
            PosShape::Literal(w) => w.starts_with('-'),
            PosShape::Single(shape) => match shape_and_completion(self.catalog, shape).1 {
                Some(Completion::Command(decl_id)) => {
                    rest_started || provider_narrows(self.catalog, decl_id)
                }
                Some(Completion::Table(source)) => match source.table {
                    TableRef::Provider(decl_id) => provider_narrows(self.catalog, decl_id),
                    _ => false,
                },
                Some(Completion::List(words)) => {
                    list_words(&words).iter().any(|w| w.starts_with('-'))
                }
                _ => false,
            },
            PosShape::Words(_) => true,
        };
        if takes_dashes || !hole_word.starts_with('-') {
            let whole = 0..hole_word.len();
            let key = view.positional_key(slot);
            match &pos.shape {
                PosShape::Single(shape) => {
                    self.answer_shape(
                        cx,
                        &key,
                        shape,
                        Some(&pos.name),
                        Some(pos.bind_key()),
                        whole,
                        at,
                        Part::Positional,
                        &BTreeSet::new(),
                        sections,
                    );
                }
                PosShape::Literal(w) => {
                    let typed = hole_word.get(..at).unwrap_or("");
                    if fits(typed, w) {
                        let mut sec = Section::new(
                            key,
                            Part::Positional,
                            Some(sub_range(&atoms[hole], whole.clone())),
                            Verdict::Offered,
                        );
                        push_offer(
                            &mut sec,
                            &atoms[hole],
                            &whole,
                            w,
                            pos.description.clone(),
                            Part::Positional,
                        );
                        sections.push(sec);
                    }
                }
                PosShape::Words(_) => {}
            }
        }
    }

    fn answer_tail(
        &self,
        cx: &Call<'_, '_>,
        slot: usize,
        typed_in_hole: usize,
        sections: &mut Vec<Section>,
    ) {
        let (view, atoms, words, scan, hole, fits, depth) = (
            cx.view, cx.atoms, cx.words, cx.scan, cx.hole, cx.fits, cx.depth,
        );
        let Some(start) = scan.tail_start() else {
            return;
        };
        let pos = &view.positionals[slot];
        let key = view.positional_key(slot);
        match &pos.shape {
            PosShape::Words(holes) => {
                self.answer_words(cx, &key, holes, start..words.len(), typed_in_hole, sections);
            }
            PosShape::Single(shape) => match shape_and_completion(self.catalog, shape).1 {
                Some(Completion::Delegation(Delegation::Command { until, .. })) => {
                    let terms = parse_terminators(&until);
                    let ended = (start..hole).rev().find(|&i| {
                        words[i].is_some_and(|w| terms.iter().any(|t| t.ends(w, &words[start..i])))
                    });
                    let start = ended.map_or(start, |end| end + 1);
                    self.answer_delegated_command(
                        key,
                        Part::Positional,
                        atoms,
                        start,
                        hole,
                        typed_in_hole,
                        fits,
                        depth,
                        sections,
                    );
                }
                Some(Completion::Delegation(Delegation::Remote { destination })) => {
                    let target_world = match destination
                        .as_ref()
                        .and_then(|d| view.positional_by_name(&d.item))
                    {
                        Some(wslot) => {
                            let dest = bound_positional_value(words, scan, wslot, hole)
                                .map(|dest| world_key(self.catalog, view, wslot, dest));
                            match dest.map(|d| self.catalog.world(d)) {
                                Some(Admission::Known(w)) => w,
                                Some(Admission::Denied) => {
                                    sections.push(Section::opaque(
                                        key,
                                        Part::Positional,
                                        "world-denied",
                                    ));
                                    return;
                                }
                                Some(Admission::Ambiguous(_)) => {
                                    sections.push(Section::opaque(
                                        key,
                                        Part::Positional,
                                        "world-ambiguous",
                                    ));
                                    return;
                                }
                                _ => {
                                    if view.has_command_wide {
                                        sections.push(Section::new(
                                            key,
                                            Part::Positional,
                                            Some(atoms[hole].span.clone()),
                                            Verdict::Deferred(Deferred::Fallback),
                                        ));
                                    } else {
                                        sections.push(Section::opaque(
                                            key,
                                            Part::Positional,
                                            "world-unresolved",
                                        ));
                                    }
                                    return;
                                }
                            }
                        }
                        None => self.world.clone(),
                    };
                    self.answer_script(
                        key,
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
                Some(Completion::Delegation(Delegation::Script { .. })) => {
                    self.answer_script(
                        key,
                        self.world,
                        atoms,
                        start,
                        hole,
                        typed_in_hole,
                        fits,
                        depth,
                        sections,
                    );
                }
                Some(Completion::Delegation(Delegation::ArgvOf {
                    command,
                    split: None,
                })) => {
                    self.answer_argv_of_words(cx, &command.item, start, typed_in_hole, sections);
                }
                _ => {}
            },
            PosShape::Literal(_) => {}
        }
    }

    /// Build synthetic call atoms by prepending `command`'s whitespace-separated words before `rest`.
    fn answer_argv_of_words(
        &self,
        cx: &Call<'_, '_>,
        command: &str,
        start: usize,
        typed_in_hole: usize,
        sections: &mut Vec<Section>,
    ) {
        let Some(offset) = cx.hole.checked_sub(start) else {
            return;
        };
        let (synthetic, prefix) = argv_of_atoms(command, &cx.atoms[start..]);
        if prefix == 0 {
            return;
        }
        self.route_call(
            &synthetic,
            0,
            prefix + offset,
            typed_in_hole,
            cx.fits,
            cx.depth + 1,
            sections,
        );
    }

    fn answer_body(
        &self,
        cx: &Call<'_, '_>,
        slot: usize,
        typed_in_hole: usize,
        sections: &mut Vec<Section>,
    ) {
        let (view, atoms, words, scan, hole, fits, depth) = (
            cx.view, cx.atoms, cx.words, cx.scan, cx.hole, cx.fits, cx.depth,
        );
        let Some(shape) = view.options[slot].value_shape() else {
            return;
        };
        let Some(Completion::Delegation(Delegation::Command {
            until, placeholder, ..
        })) = shape_and_completion(self.catalog, shape).1
        else {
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
        let key = view.option_key(slot);
        self.answer_delegated_command(
            key.clone(),
            Part::Value,
            &atoms[..end],
            start,
            hole,
            typed_in_hole,
            fits,
            depth,
            sections,
        );
        if hole > start {
            let value = words[hole].unwrap_or("");
            let typed = &value[..value.floor_char_boundary(typed_in_hole.min(value.len()))];
            push_body_terminators(
                key,
                &until,
                placeholder.as_deref(),
                &words[start..hole],
                &atoms[hole],
                0..value.len(),
                typed,
                fits,
                sections,
            );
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
        let mut text = String::new();
        let mut segs: Vec<(Range<usize>, usize)> = Vec::new();
        for (idx, atom) in atoms.iter().enumerate().skip(start) {
            if idx > start {
                text.push(' ');
            }
            let Some(s) = atom.text else {
                sections.push(Section::opaque(key, Part::Positional, "dynamic-script"));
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
            sections.push(Section::opaque(
                key,
                Part::Positional,
                "unproved-shell-fragment",
            ));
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
        if shole == 0 {
            let value = inner_atoms[0].text.unwrap_or("");
            let typed = &value[..value.floor_char_boundary(inner_typed.min(value.len()))];
            let mut sec = Section::new(
                key.clone(),
                Part::Positional,
                Some(inner_atoms[0].span.clone()),
                Verdict::Offered,
            );
            if sub_router.offer_command_head(&mut sec, &inner_atoms[0], 0..value.len(), typed, fits)
            {
                sections.push(sec);
                return;
            }
        }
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
            sections.push(Section::new(
                key,
                Part::Positional,
                Some(atoms[hole].span.clone()),
                Verdict::Deferred(Deferred::CommandLine {
                    from_atom: start,
                    byte_start: atoms[start].span.start,
                }),
            ));
        }
    }

    /// Resolve the first word of a delegated command line (`hole == start`) via `Catalog::commands`.
    /// Returns `false` when the catalog leaves command-head resolution deferred or when `typed` is
    /// path-like (`./script`, `/bin/ls`).
    pub(crate) fn offer_command_head(
        &self,
        section: &mut Section,
        atom: &Atom<'_>,
        range: Range<usize>,
        typed: &str,
        fits: &dyn Fn(&str, &str) -> bool,
    ) -> bool {
        if typed.starts_with(['.', '~', '/']) || typed.contains(std::path::is_separator) {
            return false;
        }
        let Some(commands) = self.catalog.commands(self.world, typed, fits) else {
            return false;
        };
        section.delegated = true;
        let mut seen = BTreeSet::new();
        for (name, desc) in commands {
            if fits(typed, &name) && seen.insert(name.clone()) {
                push_offer(section, atom, &range, &name, desc, Part::Dispatch);
            }
        }
        section.verdict = if section.offers.is_empty() {
            Verdict::Empty("no-match")
        } else {
            Verdict::Offered
        };
        true
    }

    /// Route a delegated command slice `atoms[start..]` with cursor at `hole`, resolving its first
    /// word via [`Self::offer_command_head`] when `hole == start`.
    #[allow(clippy::too_many_arguments)]
    fn answer_delegated_command(
        &self,
        key: Vec<String>,
        part: Part,
        atoms: &[Atom<'_>],
        start: usize,
        hole: usize,
        typed_in_hole: usize,
        fits: &dyn Fn(&str, &str) -> bool,
        depth: usize,
        sections: &mut Vec<Section>,
    ) {
        if hole == start {
            let value = atoms[hole].text.unwrap_or("");
            let typed = &value[..value.floor_char_boundary(typed_in_hole.min(value.len()))];
            let mut sec = Section::new(
                key.clone(),
                part.clone(),
                Some(atoms[hole].span.clone()),
                Verdict::Offered,
            );
            if self.offer_command_head(&mut sec, &atoms[hole], 0..value.len(), typed, fits) {
                sections.push(sec);
                return;
            }
        }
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
            sections.push(Section::new(
                key,
                part,
                Some(atoms[hole].span.clone()),
                Verdict::Deferred(Deferred::CommandLine {
                    from_atom: start,
                    byte_start: atoms[start].span.start,
                }),
            ));
        } else {
            sections.extend(inner);
        }
    }
}

fn world_key<'d>(catalog: &dyn Catalog, view: &CallView, pos_idx: usize, dest: &'d str) -> &'d str {
    let PosShape::Single(shape) = &view.positionals[pos_idx].shape else {
        return dest;
    };
    if !is_sequence_shape(catalog, shape) {
        return dest;
    }
    let compiled = Compiled::for_shape(
        catalog,
        shape,
        Some(&view.positionals[pos_idx].name),
        &view.join_keys,
        true,
        Granularity::Chars,
    );
    let Ok(parse) = compiled.parse(Input::Chars(dest), None) else {
        return dest;
    };
    (parse.readings.iter())
        .find_map(|reading| reading.keyed(&compiled, "host").next())
        .and_then(|binding| dest.get(binding.range.clone()))
        .unwrap_or(dest)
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

#[allow(clippy::too_many_arguments)]
pub(crate) fn push_body_terminators(
    key: Vec<String>,
    until: &[String],
    placeholder: Option<&str>,
    body_words: &[Option<&str>],
    atom: &Atom<'_>,
    range: Range<usize>,
    typed: &str,
    fits: &dyn Fn(&str, &str) -> bool,
    sections: &mut Vec<Section>,
) {
    let terms = parse_terminators(until);
    let ph = effective_placeholder(until, placeholder);
    let has_placeholder = ph.as_deref().is_some_and(|p| body_words.contains(&Some(p)));
    let mut tsec = Section::new(
        key,
        Part::Terminator,
        Some(sub_range(atom, range.clone())),
        Verdict::Offered,
    );
    let push_ph = |tsec: &mut Section| {
        if let Some(ph) = &ph
            && fits(typed, ph)
        {
            let desc = (ph == "{}").then(|| "matched path placeholder".to_owned());
            push_offer(tsec, atom, &range, ph, desc, Part::Value);
        }
    };
    let push_terms = |tsec: &mut Section| {
        for term in terms.iter().filter(|t| t.may_follow(body_words)) {
            if fits(typed, &term.word) {
                push_offer(tsec, atom, &range, &term.word, None, Part::Terminator);
            }
        }
    };
    if has_placeholder {
        push_terms(&mut tsec);
        push_ph(&mut tsec);
    } else {
        push_ph(&mut tsec);
        push_terms(&mut tsec);
    }
    if !tsec.offers.is_empty() {
        sections.push(tsec);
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
        short_of_long: false,
        pre_filtered: false,
        raw_custom: false,
        fallback_literal: false,
    });
}

/// The directory a call runs in: the last `cwd`-annotated option/positional, else inherited.
pub(crate) fn call_cwd<'a>(
    view: &CallView,
    words: &[Option<&'a str>],
    scan: &Scan,
    hole: usize,
    inherited: Option<&'a str>,
) -> Option<&'a str> {
    (view.options.iter().enumerate().rev())
        .find(|(_, opt)| opt.cwd)
        .and_then(|(idx, _)| bound_option_value(words, scan, idx, hole))
        .or_else(|| {
            (view.positionals.iter().enumerate().rev())
                .find(|(_, pos)| pos.cwd)
                .and_then(|(idx, _)| bound_positional_value(words, scan, idx, hole))
        })
        .or(inherited)
}

fn bound_option_value<'a>(
    words: &[Option<&'a str>],
    scan: &Scan,
    opt_idx: usize,
    hole: usize,
) -> Option<&'a str> {
    let mut found = None;
    for ev in &scan.events {
        if ev.atom == hole {
            continue;
        }
        let val = match ev.kind {
            Kind::Operand { slot } if slot == opt_idx => words[ev.atom],
            Kind::Attached { slot } if slot == opt_idx => {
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

fn bound_positional_value<'a>(
    words: &[Option<&'a str>],
    scan: &Scan,
    pos_idx: usize,
    hole: usize,
) -> Option<&'a str> {
    let mut found = None;
    for ev in &scan.events {
        if ev.atom == hole {
            continue;
        }
        if let Kind::Positional { slot: Some(s) } = ev.kind
            && s == pos_idx
            && let Some(v) = words[ev.atom]
        {
            found = Some(v);
        }
    }
    found
}

fn given_by_options(view: &CallView, words: &[Option<&str>], scan: &Scan, upto: usize) -> Given {
    let mut out = Given::new();
    let superseded = superseded_switches(view, scan);
    for ev in scan.events.iter().filter(|ev| ev.atom < upto) {
        let (slot, value) = match ev.kind {
            Kind::Option { slot }
                if !view.options[slot].takes_value() && !view.options[slot].is_glued() =>
            {
                if !superseded.contains(&ev.atom) {
                    out.push(switch_given(view, slot));
                }
                continue;
            }
            Kind::Operand { slot } => (slot, words[ev.atom]),
            Kind::Attached { slot } if !view.options[slot].is_glued() => {
                (slot, words[ev.atom].and_then(|w| w.get(ev.sub.clone())))
            }
            _ => continue,
        };
        if let Some(value) = value {
            out.push(option_given(&view.options[slot], value));
        }
    }
    out
}

fn route_label(decl: &ExternDecl) -> String {
    let mut label = String::new();
    for (i, part) in decl.route.iter().enumerate() {
        if i > 0 {
            label.push(' ');
        }
        match part {
            RoutePart::Word(w) => label.push_str(&w.item),
            RoutePart::Type(_) => label.push_str("<type>"),
            RoutePart::Flag { flag, value } => {
                label.push_str(&flag.item);
                if let Some(v) = value {
                    label.push(' ');
                    label.push_str(&v.item);
                }
            }
            RoutePart::Hole { hole: h, .. } => {
                let name = h.name.as_ref().map_or("_", |n| n.item.as_str());
                label.push('<');
                label.push_str(name);
                label.push('>');
            }
            RoutePart::Terminator(_) => label.push_str("--"),
        }
    }
    label
}

fn given_to<'w>(
    view: &CallView,
    words: &[Option<&'w str>],
    scan: &Scan,
    name: &str,
    hole: usize,
) -> Vec<&'w str> {
    let Some(slot) = view.option_any(name) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for ev in scan.events.iter().filter(|ev| ev.atom != hole) {
        match ev.kind {
            Kind::Option { slot: s } if s == slot && !view.options[slot].takes_value() => {
                out.push("");
            }
            Kind::Operand { slot: s } if s == slot => out.extend(words[ev.atom]),
            Kind::Attached { slot: s } if s == slot => {
                out.extend(words[ev.atom].and_then(|w| w.get(ev.sub.clone())));
            }
            // Gap 4: a short cluster like `-Syu` mentions `-S` before `"pm -S"` opens.
            Kind::Unknown
                if !view.options[slot].takes_value()
                    && words[ev.atom].is_some_and(|w| cluster_mentions_option(view, w, slot)) =>
            {
                out.push("");
            }
            _ => {}
        }
    }
    out
}

// --- RouteTree & Routing ---

struct RouteNode {
    word: String,
    decls: Vec<Arc<ExternDecl>>,
    sections: Vec<Arc<ExternDecl>>,
    children: BTreeMap<String, RouteNode>,
    aliases: Vec<String>,
    prefix: bool,
    expand: Option<DeclId>,
}

impl RouteNode {
    fn new(word: String) -> Self {
        Self {
            word,
            decls: Vec::new(),
            sections: Vec::new(),
            children: BTreeMap::new(),
            aliases: Vec::new(),
            prefix: false,
            expand: None,
        }
    }

    fn description(&self) -> Option<String> {
        self.decls
            .iter()
            .find_map(|d| (!d.description().is_empty()).then(|| d.description().to_owned()))
    }

    fn match_child(&self, word: &str) -> Option<&RouteNode> {
        if let Some(exact) = self.children.get(word) {
            return Some(exact);
        }
        if let Some(aliased) = self
            .children
            .values()
            .find(|child| child.aliases.iter().any(|a| a == word))
        {
            return Some(aliased);
        }
        if self.prefix && !word.is_empty() {
            let mut matches = self.children.values().filter(|child| {
                child.word.starts_with(word) || child.aliases.iter().any(|a| a.starts_with(word))
            });
            if let (Some(only), None) = (matches.next(), matches.next()) {
                return Some(only);
            }
        }
        None
    }
}

struct RouteTree {
    root: RouteNode,
}

impl RouteTree {
    fn build(head: &str, family: &[Arc<ExternDecl>]) -> Self {
        let mut root = RouteNode::new(head.to_owned());
        for decl in family {
            if matches!(decl.route.first(), Some(RoutePart::Type(_))) {
                continue;
            }
            let words: Vec<String> = decl
                .route
                .iter()
                .filter_map(|part| match part {
                    RoutePart::Word(w) => Some(w.item.clone()),
                    _ => None,
                })
                .collect();
            let mut node = &mut root;
            for w in words.iter().skip(1) {
                node = node
                    .children
                    .entry(w.clone())
                    .or_insert_with(|| RouteNode::new(w.clone()));
            }
            if decl.is_section() {
                node.sections.push(Arc::clone(decl));
            } else {
                node.prefix |= decl.prefix;
                if decl.expand.is_some() {
                    node.expand = decl.expand.as_ref().map(|e| e.item);
                }
                for alias in &decl.aliases {
                    if !node.aliases.contains(&alias.item) {
                        node.aliases.push(alias.item.clone());
                    }
                }
                node.decls.push(Arc::clone(decl));
            }
        }
        Self { root }
    }
}

pub(crate) enum Routed<'w> {
    Unknown,
    Again { sub_start: usize, end: usize },
    Expanded { at: usize, expansion: Vec<String> },
    Call(Route<'w>),
}

pub(crate) struct Route<'w> {
    pub(crate) route_key: Vec<String>,
    pub(crate) node_claims_hole: bool,
    pub(crate) selectors: Vec<(String, Option<String>)>,
    pub(crate) readings: Vec<RouteReading>,
    pub(crate) keyed: Vec<Arc<ExternDecl>>,
    pub(crate) root_cwd: Option<&'w str>,
    pub(crate) ancestors: Given,
    pub(crate) route_words: Vec<usize>,
    pub(crate) leading: Vec<(CallView, Scan, Range<usize>)>,
}

pub(crate) struct RouteReading {
    pub(crate) view: CallView,
    pub(crate) opened: Vec<Arc<ExternDecl>>,
    pub(crate) scan: Scan,
}

/// Find `--until ... --repeat` terminators anywhere in `family` (`tmux neww ; splitw`).
fn family_repeat_until(catalog: &dyn Catalog, family: &[Arc<ExternDecl>]) -> Option<Vec<String>> {
    for decl in family {
        for reading in &decl.readings {
            let mut found = None;
            for el in &reading.elements {
                el.visit(&mut |e| {
                    if found.is_some() {
                        return;
                    }
                    if let ElementKind::Hole(h) = &e.kind
                        && h.rest
                        && let Some(Completion::Delegation(Delegation::Command {
                            until,
                            repeat: true,
                            ..
                        })) = shape_and_completion(catalog, &h.shape).1
                        && !until.is_empty()
                    {
                        found = Some(until);
                    }
                });
            }
            if found.is_some() {
                return found;
            }
        }
    }
    None
}

/// Route the call of `words` whose head is word `base`, up to word `hole`.
pub(crate) fn route<'w>(
    catalog: &dyn Catalog,
    words: &[Option<&'w str>],
    spreads: &[bool],
    base: usize,
    hole: usize,
    expand: bool,
) -> Routed<'w> {
    let Some(head) = words[base] else {
        return Routed::Unknown;
    };
    let family = catalog.family(head);
    if family.is_empty() {
        return Routed::Unknown;
    }

    let tree = RouteTree::build(head, &family);
    let mut node = &tree.root;
    let mut route_key = vec![head.to_owned()];
    let mut scan_from = base + 1;
    let mut inherited_globals: Vec<OptionView> = Vec::new();
    let mut inherited_global_rules: Vec<RuleView> = Vec::new();
    let mut ancestors: Given = Vec::new();
    let mut root_cwd: Option<&'w str> = None;
    let mut leading: Vec<(CallView, Scan, Range<usize>)> = Vec::new();
    let mut route_words: Vec<usize> = Vec::new();
    let mut at_root = true;

    loop {
        // Build views for all readings at this node (with currently inherited globals).
        let mut node_views: Vec<CallView> = Vec::new();
        for decl in &node.decls {
            for reading in &decl.readings {
                node_views.extend(CallView::variants_of(
                    catalog,
                    &route_key,
                    decl,
                    reading,
                    &inherited_globals,
                    &inherited_global_rules,
                ));
            }
        }

        // Scan each reading from `scan_from` to measure leading option reach & whether any
        // reading claims the cursor as a flag's value (Gap B + Gap F at every depth!).
        let mut node_claims_hole = false;
        let mut best_parent: Option<(CallView, Scan, usize)> = None;
        let mut max_reach = scan_from;
        for view in &node_views {
            let scan = Scan::of(view, catalog, words, spreads, scan_from, hole);
            let reach = options_reach(&scan, scan_from, hole);
            if reach >= hole
                && (scan.pending.is_some()
                    || scan.events.iter().any(|ev| {
                        ev.atom == hole
                            && matches!(ev.kind, Kind::Operand { .. } | Kind::Attached { .. })
                    }))
            {
                node_claims_hole = true;
            }
            if best_parent.is_none() || reach > max_reach {
                max_reach = reach;
                best_parent = Some((view.clone(), scan, reach));
            }
        }

        // Check `(command --until [";"] --repeat)` right after root's leading options.
        if at_root && let Some(until) = family_repeat_until(catalog, &family) {
            let terms = parse_terminators(&until);
            if let Some(end) = (max_reach..hole).rev().find(|&i| {
                words[i].is_some_and(|w| terms.iter().any(|t| t.ends(w, &words[max_reach..i])))
            }) {
                return Routed::Again {
                    sub_start: max_reach,
                    end,
                };
            }
        }

        // Check `@expand` before descending if the next word is unknown to this node's children.
        if expand
            && !node_claims_hole
            && let Some(provider) = node.expand
            && max_reach < hole
            && let Some(word) = words[max_reach]
            && node.match_child(word).is_none()
            && let Some(expansion) = catalog.expand(provider, word)
            && !expansion.is_empty()
        {
            return Routed::Expanded {
                at: max_reach,
                expansion,
            };
        }

        // Try descending into a child subcommand at `max_reach`.
        if !node_claims_hole
            && max_reach < hole
            && let Some(word) = words[max_reach]
            && let Some(child) = node.match_child(word)
        {
            if let Some((parent_view, parent_scan, reach)) = best_parent {
                if root_cwd.is_none() {
                    root_cwd = call_cwd(&parent_view, words, &parent_scan, hole, None);
                }
                ancestors.extend(given_by_options(&parent_view, words, &parent_scan, reach));
                if scan_from < reach {
                    leading.push((parent_view, parent_scan, scan_from..reach));
                }
            }
            // Collect `@global` flags from this node to inherit to descendants (Gap 3 & Gap H).
            for decl in &node.decls {
                if !decl.global.is_any() {
                    continue;
                }
                for reading in &decl.readings {
                    let (g_opts, g_rules) = CallView::global_options_of(catalog, decl, reading);
                    let offset = inherited_globals.len();
                    for mut opt in g_opts {
                        if let Some(base_neg) = opt.negated_of {
                            opt.negated_of = Some(base_neg + offset);
                        }
                        inherited_globals.push(opt);
                    }
                    for mut rule in g_rules {
                        for idx in &mut rule.group {
                            *idx += offset;
                        }
                        for idx in &mut rule.needs {
                            *idx += offset;
                        }
                        inherited_global_rules.push(rule);
                    }
                }
            }
            route_words.push(max_reach);
            route_key.push(child.word.clone());
            scan_from = max_reach + 1;
            node = child;
            at_root = false;
            continue;
        }

        // Stopped at `node`: gather child selectors + `@expand` names if cursor is at dispatch.
        let mut selectors: Vec<(String, Option<String>)> = Vec::new();
        if !node_claims_hole && max_reach == hole {
            let mut seen_sel = BTreeSet::new();
            for child in node.children.values() {
                if seen_sel.insert(child.word.clone()) {
                    selectors.push((child.word.clone(), child.description()));
                }
            }
            // Gap 8: offer `@expand` names at dispatch.
            if expand && let Some(provider) = node.expand {
                for (name, desc) in catalog.expand_names(provider) {
                    if seen_sel.insert(name.clone()) {
                        selectors.push((name, desc));
                    }
                }
            }
        }

        // Open flag-keyed sections for each reading of `node`.
        let readings: Vec<RouteReading> = node_views
            .into_iter()
            .map(|view| {
                let (view, opened) = open_sections(
                    &view,
                    &node.sections,
                    catalog,
                    words,
                    spreads,
                    scan_from,
                    hole,
                );
                let scan = Scan::of(&view, catalog, words, spreads, scan_from, hole);
                RouteReading { view, opened, scan }
            })
            .collect();

        return Routed::Call(Route {
            route_key,
            node_claims_hole,
            selectors,
            readings,
            keyed: node.sections.clone(),
            root_cwd,
            ancestors,
            route_words,
            leading,
        });
    }
}

fn options_reach(scan: &Scan, from: usize, hole: usize) -> usize {
    (scan.events.iter())
        .take_while(|ev| {
            ev.atom < hole
                && matches!(
                    ev.kind,
                    Kind::Option { .. } | Kind::Attached { .. } | Kind::Operand { .. }
                )
        })
        .fold(from, |reach, ev| reach.max(ev.atom + 1))
}

pub fn open_sections(
    reading: &CallView,
    keyed: &[Arc<ExternDecl>],
    catalog: &dyn Catalog,
    words: &[Option<&str>],
    spreads: &[bool],
    from: usize,
    hole: usize,
) -> (CallView, Vec<Arc<ExternDecl>>) {
    if keyed.is_empty() {
        return (reading.clone(), Vec::new());
    }
    let mut opened: Vec<Arc<ExternDecl>> = Vec::new();
    let mut view = reading.clone();
    for _ in 0..=keyed.len() {
        let scan = Scan::of(&view, catalog, words, spreads, from, hole);
        let now: Vec<Arc<ExternDecl>> = (keyed.iter())
            .filter(|section| {
                section.route.iter().all(|part| match part {
                    RoutePart::Flag { flag, value } => {
                        let given = given_to(&view, words, &scan, &flag.item, hole);
                        match value {
                            None => {
                                !given.is_empty()
                                    || view.option_any(&flag.item).is_some_and(|slot| {
                                        words.get(hole).copied().flatten().is_some_and(|w| {
                                            scan.of_atom(hole).any(|ev| {
                                                matches!(ev.kind, Kind::Name | Kind::Option { .. })
                                            }) && cluster_mentions_option(&view, w, slot)
                                        })
                                    })
                            }
                            Some(value)
                                if (reading.last_wins.iter()).any(|w| {
                                    reading
                                        .option_any(w)
                                        .is_some_and(|s| reading.option_any(&flag.item) == Some(s))
                                }) =>
                            {
                                given.last() == Some(&value.item.as_str())
                            }
                            Some(value) => given.contains(&value.item.as_str()),
                        }
                    }
                    _ => true,
                })
            })
            .cloned()
            .collect();
        if now.len() == opened.len() && now.iter().zip(&opened).all(|(a, b)| Arc::ptr_eq(a, b)) {
            break;
        }
        opened = now;
        view = reading.with_sections(catalog, &opened);
    }
    (view, opened)
}

/// Why the line rules a reading out, if it does (the word at the cursor aside).
pub(crate) fn ruled_out(call: &Call<'_, '_>, catalog: &dyn Catalog) -> Option<&'static str> {
    let (view, words, scan, hole) = (call.view, call.words, call.scan, call.hole);
    let given = std::cell::OnceCell::new();
    let cwd = call_cwd(view, words, scan, hole, call.inherited.cwd);
    for ev in scan.events.iter().filter(|ev| ev.atom != hole) {
        match ev.kind {
            Kind::Unknown => return Some("unknown-option"),
            Kind::Positional { slot: None } => return Some("extra-word"),
            Kind::Operand { slot } | Kind::Attached { slot } => {
                if view.options[slot].is_glued() && matches!(ev.kind, Kind::Attached { .. }) {
                    continue;
                }
                let text = match ev.kind {
                    Kind::Attached { .. } => words[ev.atom].and_then(|w| w.get(ev.sub.clone())),
                    _ => words[ev.atom],
                };
                let (Some(shape), Some(text)) = (view.options[slot].value_shape(), text) else {
                    continue;
                };
                if let Some(reason) = value_ruled_out(
                    catalog,
                    view,
                    shape,
                    None,
                    Some(&view.options[slot].bind_key()),
                    text,
                    cwd,
                    &given,
                    call,
                ) {
                    return Some(reason);
                }
            }
            Kind::Positional { slot: Some(slot) } => {
                let Some(text) = words[ev.atom] else { continue };
                let pos = &view.positionals[slot];
                match &pos.shape {
                    PosShape::Literal(expected) if text != expected => {
                        return Some("unreadable-value");
                    }
                    PosShape::Single(shape) => {
                        if let Some(reason) = value_ruled_out(
                            catalog,
                            view,
                            shape,
                            Some(&pos.name),
                            Some(pos.bind_key()),
                            text,
                            cwd,
                            &given,
                            call,
                        ) {
                            return Some(reason);
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    let written: Vec<usize> = (scan.events.iter())
        .filter(|ev| ev.atom != hole)
        .filter_map(|ev| match ev.kind {
            Kind::Option { slot } => Some(slot),
            _ => None,
        })
        .collect();
    (!view.standing(&written).broken.is_empty()).then_some("broken-rule")
}

#[allow(clippy::too_many_arguments)]
fn value_ruled_out(
    catalog: &dyn Catalog,
    view: &CallView,
    shape: &SyntaxShape,
    slot_name: Option<&str>,
    bind_key: Option<&str>,
    text: &str,
    cwd: Option<&str>,
    given: &std::cell::OnceCell<Given>,
    call: &Call<'_, '_>,
) -> Option<&'static str> {
    if is_sequence_shape(catalog, shape) {
        let compiled = Compiled::for_shape(
            catalog,
            shape,
            slot_name,
            &view.join_keys,
            true,
            Granularity::Chars,
        );
        if !compiled
            .parse(Input::Chars(text), None)
            .is_ok_and(|p| p.complete)
        {
            return Some("unreadable-value");
        }
        return None;
    }
    if let Some(Completion::Table(source)) = shape_and_completion(catalog, shape).1
        && !fits_table_source(
            &source,
            bind_key,
            &view.join_keys,
            text,
            catalog,
            cwd,
            given.get_or_init(|| call.declared(catalog)),
        )
    {
        return Some("unknown-value");
    }
    None
}

fn fits_table_source(
    source: &TableSource,
    own_key: Option<&str>,
    scope_keys: &[String],
    text: &str,
    catalog: &dyn Catalog,
    cwd: Option<&str>,
    given: &Given,
) -> bool {
    let Some(column) = source.column.as_ref().map(|c| c.item.as_str()) else {
        return true;
    };
    let rows = match &source.table {
        TableRef::Const(val) => match Table::from_value(val) {
            Some(t) => Arc::new(t),
            None => return true,
        },
        TableRef::Provider(decl_id) if provider_params(catalog, *decl_id).is_empty() => {
            match catalog.kept_table(*decl_id, cwd) {
                Some(rows) => rows,
                None => return true,
            }
        }
        TableRef::Provider(_) | TableRef::Builtin(_) => return true,
    };
    if rows.column(column).is_none() {
        return true;
    }
    let own = own_key.map(|k| k.trim_start_matches(['-', '+', '/']));
    let joins: Vec<&str> = scope_keys
        .iter()
        .map(String::as_str)
        .filter(|&k| Some(k) != own && k != column)
        .collect();
    let joined = |row: &[String]| {
        joins.iter().all(|&join_key| {
            let values = values_for_join(given, join_key);
            join_key == column
                || values.is_empty()
                || rows.column(join_key).is_none()
                || rows
                    .cell(row, join_key)
                    .is_some_and(|c| values.contains(&c))
        })
    };
    (rows.rows().iter())
        .filter(|row| {
            source
                .fixed
                .iter()
                .all(|f| rows.cell(row, &f.column.item) == Some(f.value.item.as_str()))
        })
        .filter(|row| joined(row))
        .any(|row| rows.cell(row, column) == Some(text))
}

#[allow(clippy::too_many_arguments)]
fn harvest_section_values(
    view: &CallView,
    keyed: &[Arc<ExternDecl>],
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
    let flag = &view.options[slot];
    let mut values: Vec<&str> = Vec::new();
    for section in keyed {
        for part in &section.route {
            if let RoutePart::Flag {
                flag: fname,
                value: Some(value),
            } = part
                && (fname.item == flag.leading
                    || fname.item == flag.name
                    || flag.short.as_deref() == Some(fname.item.as_str()))
                && !values.contains(&value.item.as_str())
            {
                values.push(&value.item);
            }
        }
    }
    let typed = word.get(range.start..at.max(range.start)).unwrap_or("");
    values.retain(|v| fits(typed, v));
    if values.is_empty() {
        return;
    }
    let key = view.option_key(slot);
    let at_slot = sections
        .iter()
        .position(|s| s.owner.key == key && s.owner.part == Part::Value);
    let section = match at_slot {
        Some(i) => &mut sections[i],
        None => {
            sections.push(Section::new(
                key,
                Part::Value,
                Some(sub_range(&atoms[hole], range.clone())),
                Verdict::Offered,
            ));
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

// --- Syntax-only CallHelp implementation (Lead Req #1) ---

fn describe_call(
    catalog: &SyntaxOnlyCatalog<'_>,
    atoms: &[Atom<'_>],
    base: usize,
    hole: usize,
    typed_in_hole: usize,
    depth: usize,
) -> Option<CallHelp> {
    if depth >= MAX_DEPTH || hole <= base || hole >= atoms.len() {
        return None;
    }
    let words: Vec<Option<&str>> = atoms.iter().map(|a| a.text).collect();
    let spreads: Vec<bool> = atoms.iter().map(|a| a.spread).collect();
    let route = match route(catalog, &words, &spreads, base, hole, false) {
        Routed::Unknown | Routed::Expanded { .. } => return None,
        Routed::Again { sub_start, end } => {
            let again: Vec<Atom<'_>> = (atoms[base..sub_start].iter().cloned())
                .chain(atoms[end + 1..].iter().cloned())
                .collect();
            let hole = hole - (end + 1) + (sub_start - base);
            return describe_call(catalog, &again, 0, hole, typed_in_hole, depth + 1);
        }
        Routed::Call(r) => r,
    };

    let fits_all = |_: &str, _: &str| true;
    let inherited = Inherited {
        cwd: route.root_cwd,
        values: &route.ancestors,
    };

    let check_alive = route.readings.len() > 1;
    let mut evaluated: Vec<(ReadingHelp, bool)> = Vec::new();
    for reading in &route.readings {
        let (view, scan) = (&reading.view, &reading.scan);
        let call = Call {
            view,
            atoms,
            words: &words,
            scan,
            hole,
            fits: &fits_all,
            inherited,
            depth,
        };
        let alive = !check_alive || ruled_out(&call, catalog).is_none();

        // Check if cursor is inside a delegated command tail (`sudo git ...`) or body (`-exec rm ...`):
        // if so, recurse so the status line describes the inner command!
        let value = words[hole].unwrap_or("");
        let at = typed_in_hole.min(value.len());
        if let Some(ev) = scan.at(hole, at) {
            match ev.kind {
                Kind::Tail { slot }
                    if !(is_leader(view, value) && scan.options_allowed_at_hole) =>
                {
                    if let Some(start) = scan.tail_start() {
                        let pos = &view.positionals[slot];
                        match &pos.shape {
                            PosShape::Single(shape) => match shape_and_completion(catalog, shape).1
                            {
                                Some(Completion::Delegation(Delegation::Command { .. }))
                                    if hole > start =>
                                {
                                    if let Some(inner) = describe_call(
                                        catalog,
                                        atoms,
                                        start,
                                        hole,
                                        typed_in_hole,
                                        depth + 1,
                                    ) {
                                        return Some(inner);
                                    }
                                }
                                Some(Completion::Delegation(Delegation::ArgvOf {
                                    command,
                                    split: None,
                                })) => {
                                    let (synthetic, prefix) =
                                        argv_of_atoms(&command.item, &atoms[start..]);
                                    if prefix > 0
                                        && let Some(offset) = hole.checked_sub(start)
                                        && let Some(inner) = describe_call(
                                            catalog,
                                            &synthetic,
                                            0,
                                            prefix + offset,
                                            typed_in_hole,
                                            depth + 1,
                                        )
                                    {
                                        return Some(inner);
                                    }
                                }
                                _ => {}
                            },
                            PosShape::Words(holes) if hole > start => {
                                if let Some(delegated) = delegated_command_in_words(
                                    catalog,
                                    holes,
                                    &view.join_keys,
                                    &words,
                                    start,
                                    hole,
                                    at,
                                    &pos.name,
                                ) {
                                    return Some(describe_delegated_body(
                                        catalog,
                                        view,
                                        atoms,
                                        &words,
                                        delegated.cmd_start,
                                        hole,
                                        typed_in_hole,
                                        depth,
                                        delegated.slot_name,
                                        &delegated.until,
                                        delegated.placeholder.as_deref(),
                                        delegated.description,
                                    ));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                Kind::Body { slot } => {
                    let opt = &view.options[slot];
                    let is_body = |i: usize| scan.of_atom(i).any(|e| e.kind == Kind::Body { slot });
                    let start = (0..hole)
                        .rev()
                        .take_while(|&i| is_body(i))
                        .last()
                        .unwrap_or(hole);
                    let end = (hole..atoms.len())
                        .find(|&i| !is_body(i))
                        .unwrap_or(atoms.len());
                    let (until, placeholder) = opt
                        .value_shape()
                        .and_then(|shape| match shape_and_completion(catalog, shape).1 {
                            Some(Completion::Delegation(Delegation::Command {
                                until,
                                placeholder,
                                ..
                            })) => Some((until, placeholder)),
                            _ => None,
                        })
                        .unwrap_or_default();
                    return Some(describe_delegated_body(
                        catalog,
                        view,
                        &atoms[..end],
                        &words[..end],
                        start,
                        hole,
                        typed_in_hole,
                        depth,
                        opt.name.clone(),
                        &until,
                        placeholder.as_deref(),
                        opt.description.clone(),
                    ));
                }
                _ => {}
            }
        }

        let help = describe_reading(catalog, view, &words, scan, hole, at, &route.selectors);
        evaluated.push((help, alive));
    }

    let any_alive = evaluated.iter().any(|(_, alive)| *alive);
    let mut readings: Vec<ReadingHelp> = evaluated
        .into_iter()
        .filter(|(_, alive)| *alive || !any_alive)
        .map(|(h, _)| h)
        .collect();
    readings.dedup();
    // Prefer readings that actively expect a slot at the cursor over flag-only / exhausted ones
    // (e.g., `extern tool [(--help | --version)]` alongside `extern tool [file: path]`), while
    // preserving relative order among readings with active slots.
    if readings
        .iter()
        .any(|r| !matches!(r.active, ActiveSlot::None))
    {
        readings.retain(|r| !matches!(r.active, ActiveSlot::None));
    }
    if readings.is_empty() && !route.selectors.is_empty() {
        readings.push(ReadingHelp {
            active: ActiveSlot::Subcommand {
                choices: route.selectors.iter().map(|(s, _)| s.clone()).collect(),
            },
            remaining: Vec::new(),
            description: String::new(),
        });
    }
    Some(CallHelp {
        route: route.route_key,
        readings,
    })
}

fn describe_reading(
    catalog: &SyntaxOnlyCatalog<'_>,
    view: &CallView,
    words: &[Option<&str>],
    scan: &Scan,
    hole: usize,
    at: usize,
    selectors: &[(String, Option<String>)],
) -> ReadingHelp {
    let summarize = |p: &crate::call_view::PositionalView| -> SlotSummary {
        let shape = match &p.shape {
            PosShape::Single(s) => format_shape_label(catalog, s),
            PosShape::Literal(w) => format!("\"{w}\""),
            PosShape::Words(holes) => holes
                .iter()
                .map(|h| format_shape_label(catalog, &h.shape))
                .collect::<Vec<_>>()
                .join(" "),
        };
        SlotSummary {
            name: p.name.clone(),
            shape,
            optional: p.kind == PosKind::Optional,
            rest: p.kind == PosKind::Rest,
            description: p.description.clone(),
        }
    };

    let after_term = scan
        .events
        .iter()
        .any(|e| e.atom < hole && e.kind == Kind::Terminator);
    let side_positionals = positionals_for(view, after_term);
    let taken_count = scan
        .events
        .iter()
        .filter(|e| e.atom < hole)
        .filter(|e| {
            matches!(
                e.kind,
                Kind::Positional { slot: Some(s) }
                    if view.positionals[s].kind != PosKind::Rest
                        && side_positionals.contains(&s)
            )
        })
        .count();

    let remaining_from = |from_pos_idx: Option<usize>| -> Vec<SlotSummary> {
        let start = match from_pos_idx {
            Some(idx) => side_positionals
                .iter()
                .position(|&p| p == idx)
                .map_or(side_positionals.len(), |i| i + 1),
            None => taken_count.min(side_positionals.len()),
        };
        side_positionals[start..]
            .iter()
            .map(|&p| summarize(&view.positionals[p]))
            .collect()
    };

    let value = words[hole].unwrap_or("");
    let ev = scan.at(hole, at);

    let (active, remaining) = match ev.map(|e| (e.kind, e.sub.clone())) {
        Some((Kind::Operand { slot }, sub)) | Some((Kind::Attached { slot }, sub)) => {
            let opt = &view.options[slot];
            if opt.is_glued() {
                let expected = expected_in_glued(catalog, opt, &view.join_keys, value, at);
                (
                    ActiveSlot::Sequence {
                        slot_name: opt.name.clone(),
                        expected,
                        description: opt.description.clone(),
                    },
                    remaining_from(None),
                )
            } else {
                let is_attached = matches!(ev.map(|e| e.kind), Some(Kind::Attached { .. }));
                let val_text = if is_attached {
                    value.get(sub.start..).unwrap_or("")
                } else {
                    value
                };
                let val_at = if is_attached {
                    at.saturating_sub(sub.start)
                } else {
                    at
                };
                let seq_expected = match &opt.flag.value {
                    nu_protocol::FlagValue::Value(ty) | nu_protocol::FlagValue::Variadic(ty)
                        if !val_text.is_empty() && is_sequence_shape(catalog, &ty.item) =>
                    {
                        let exp =
                            expected_in_shape(catalog, &ty.item, &view.join_keys, val_text, val_at);
                        (!exp.is_empty()).then_some(exp)
                    }
                    _ => None,
                };
                if let Some(expected) = seq_expected {
                    (
                        ActiveSlot::Sequence {
                            slot_name: opt.name.clone(),
                            expected,
                            description: opt.description.clone(),
                        },
                        remaining_from(None),
                    )
                } else {
                    let shape = match &opt.flag.value {
                        nu_protocol::FlagValue::Value(ty)
                        | nu_protocol::FlagValue::Variadic(ty) => {
                            format_shape_label(catalog, &ty.item)
                        }
                        nu_protocol::FlagValue::Words(holes) => holes
                            .iter()
                            .map(|h| {
                                let n = h.name.as_ref().map_or("_", |x| x.item.as_str());
                                format!("{n}: {}", format_shape_label(catalog, &h.shape))
                            })
                            .collect::<Vec<_>>()
                            .join(", "),
                        _ => String::new(),
                    };
                    (
                        ActiveSlot::FlagValue {
                            spelling: opt.name.clone(),
                            shape,
                            description: opt.description.clone(),
                            optional_attached: opt.flag.optional_attached.is_some(),
                        },
                        remaining_from(None),
                    )
                }
            }
        }
        Some((Kind::Positional { slot: Some(slot) }, _)) => {
            if is_leader(view, value) && scan.options_allowed_at_hole {
                (ActiveSlot::OptionName, remaining_from(None))
            } else if !selectors.is_empty() && value.is_empty() && taken_count == 0 {
                (
                    ActiveSlot::Subcommand {
                        choices: selectors.iter().map(|(s, _)| s.clone()).collect(),
                    },
                    remaining_from(Some(slot)),
                )
            } else {
                let pos = &view.positionals[slot];
                let rem = remaining_from(Some(slot));
                let seq_expected = match &pos.shape {
                    PosShape::Single(shape)
                        if !value.is_empty() && is_sequence_shape(catalog, shape) =>
                    {
                        let exp = expected_in_shape(catalog, shape, &view.join_keys, value, at);
                        (!exp.is_empty()).then_some(exp)
                    }
                    _ => None,
                };
                if let Some(expected) = seq_expected {
                    (
                        ActiveSlot::Sequence {
                            slot_name: pos.name.clone(),
                            expected,
                            description: pos.description.clone(),
                        },
                        rem,
                    )
                } else {
                    (ActiveSlot::Positional(summarize(pos)), rem)
                }
            }
        }
        Some((Kind::Tail { slot }, _)) => {
            let pos = &view.positionals[slot];
            match &pos.shape {
                PosShape::Words(holes) => {
                    let start = scan.tail_start().unwrap_or(hole);
                    let expected = expected_in_words(
                        catalog,
                        holes,
                        &view.join_keys,
                        &words[start..],
                        hole - start,
                        at,
                    );
                    (
                        ActiveSlot::Sequence {
                            slot_name: pos.name.clone(),
                            expected,
                            description: pos.description.clone(),
                        },
                        Vec::new(),
                    )
                }
                PosShape::Single(shape)
                    if matches!(
                        shape_and_completion(catalog, shape).1,
                        Some(Completion::Delegation(
                            Delegation::Command { .. }
                                | Delegation::Script { .. }
                                | Delegation::Remote { .. }
                        ))
                    ) =>
                {
                    if scan.tail_start().is_some_and(|start| hole > start) {
                        (ActiveSlot::Delegated, Vec::new())
                    } else {
                        (ActiveSlot::Positional(summarize(pos)), Vec::new())
                    }
                }
                PosShape::Single(shape)
                    if !value.is_empty() && is_sequence_shape(catalog, shape) =>
                {
                    let expected = expected_in_shape(catalog, shape, &view.join_keys, value, at);
                    if !expected.is_empty() {
                        (
                            ActiveSlot::Sequence {
                                slot_name: pos.name.clone(),
                                expected,
                                description: pos.description.clone(),
                            },
                            Vec::new(),
                        )
                    } else {
                        (ActiveSlot::Positional(summarize(pos)), Vec::new())
                    }
                }
                _ => (ActiveSlot::Positional(summarize(pos)), Vec::new()),
            }
        }
        Some((Kind::Body { .. }, _)) => (ActiveSlot::Delegated, Vec::new()),
        Some((Kind::Option { .. } | Kind::Name, _)) => {
            (ActiveSlot::OptionName, remaining_from(None))
        }
        _ => {
            if !selectors.is_empty() {
                let choices: Vec<String> = selectors
                    .iter()
                    .filter(|(s, _)| value.is_empty() || s.starts_with(value))
                    .map(|(s, _)| s.clone())
                    .collect();
                if !choices.is_empty() {
                    (ActiveSlot::Subcommand { choices }, remaining_from(None))
                } else {
                    (ActiveSlot::None, Vec::new())
                }
            } else {
                (ActiveSlot::None, Vec::new())
            }
        }
    };

    ReadingHelp {
        active,
        remaining,
        description: view.description.clone(),
    }
}

fn expected_in_parse(
    catalog: &SyntaxOnlyCatalog<'_>,
    compiled: &Compiled,
    input: Input<'_>,
    at: usize,
    offset: usize,
) -> Vec<String> {
    let fits = |typed: &str, cand: &str| cand.starts_with(typed);
    let cursor = Cursor {
        at,
        offset,
        fits: &fits,
    };
    let Ok(parse) = compiled.parse(input, Some(cursor)) else {
        return Vec::new();
    };
    describe_candidates(catalog, compiled, &parse)
}

fn expected_in_shape(
    catalog: &SyntaxOnlyCatalog<'_>,
    shape: &SyntaxShape,
    scope_keys: &[String],
    word: &str,
    at: usize,
) -> Vec<String> {
    let compiled = Compiled::for_shape(catalog, shape, None, scope_keys, true, Granularity::Chars);
    let at = word.floor_char_boundary(at.min(word.len()));
    expected_in_parse(catalog, &compiled, Input::Chars(word), at, 0)
}

fn expected_in_glued(
    catalog: &SyntaxOnlyCatalog<'_>,
    opt: &OptionView,
    scope_keys: &[String],
    word: &str,
    at: usize,
) -> Vec<String> {
    let compiled = Compiled::for_glued(catalog, &opt.flag, scope_keys, true);
    let at = word.floor_char_boundary(at.min(word.len()));
    expected_in_parse(catalog, &compiled, Input::Chars(word), at, 0)
}

struct DelegatedWordCommand {
    cmd_start: usize,
    slot_name: String,
    until: Vec<String>,
    placeholder: Option<String>,
    description: Option<String>,
}

#[allow(clippy::too_many_arguments)]
fn delegated_command_in_words(
    catalog: &SyntaxOnlyCatalog<'_>,
    holes: &[nu_protocol::Hole],
    scope_keys: &[String],
    words: &[Option<&str>],
    start: usize,
    hole: usize,
    at: usize,
    fallback_slot: &str,
) -> Option<DelegatedWordCommand> {
    let tail = words.get(start..)?;
    let rel_hole = hole.checked_sub(start)?;
    let compiled = Compiled::for_words(catalog, holes, scope_keys, true);
    let fits = |typed: &str, cand: &str| cand.starts_with(typed);
    let cursor = Cursor {
        at: rel_hole,
        offset: at,
        fits: &fits,
    };
    let parse = compiled.parse(Input::Words(tail), Some(cursor)).ok()?;
    for cand in &parse.candidates {
        if let Expect::Hole(hid) = cand.expect
            && let Some(Completion::Delegation(Delegation::Command {
                until, placeholder, ..
            })) = shape_and_completion(catalog, &compiled.hole(hid).shape).1
        {
            let mut cmd_start = start + crate::values::command_start(cand, hid, rel_hole);
            if !until.is_empty() {
                let terms = parse_terminators(&until);
                if let Some(ended) = (cmd_start..hole).rev().find(|&i| {
                    words[i].is_some_and(|w| terms.iter().any(|t| t.ends(w, &words[cmd_start..i])))
                }) {
                    cmd_start = ended + 1;
                }
            }
            let preceding_flag = cmd_start
                .checked_sub(1)
                .filter(|&i| i >= start)
                .and_then(|i| words.get(i).copied().flatten())
                .filter(|w| w.starts_with('-'));
            let description = preceding_flag
                .and_then(|flag| compiled.flag_description(flag))
                .map(str::to_owned);
            let slot_name = preceding_flag
                .map(str::to_owned)
                .or_else(|| compiled.hole(hid).name.clone())
                .unwrap_or_else(|| fallback_slot.to_owned());
            return Some(DelegatedWordCommand {
                cmd_start,
                slot_name,
                until,
                placeholder,
                description,
            });
        }
    }
    None
}

fn describe_body_expectations(
    until: &[String],
    placeholder: Option<&str>,
    body_words: &[Option<&str>],
) -> Vec<String> {
    let terms = parse_terminators(until);
    let ph = effective_placeholder(until, placeholder);
    let has_ph = ph.as_deref().is_some_and(|p| body_words.contains(&Some(p)));
    let mut out = Vec::new();
    let push_ph = |out: &mut Vec<String>| {
        if let Some(p) = &ph
            && !out.contains(p)
        {
            out.push(p.clone());
        }
    };
    let push_terms = |out: &mut Vec<String>| {
        for term in terms.iter().filter(|t| t.may_follow(body_words)) {
            if !out.contains(&term.word) {
                out.push(term.word.clone());
            }
        }
    };
    if has_ph {
        push_terms(&mut out);
        push_ph(&mut out);
    } else {
        push_ph(&mut out);
        push_terms(&mut out);
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn describe_delegated_body(
    catalog: &SyntaxOnlyCatalog<'_>,
    view: &CallView,
    atoms: &[Atom<'_>],
    words: &[Option<&str>],
    cmd_start: usize,
    hole: usize,
    typed_in_hole: usize,
    depth: usize,
    slot_name: String,
    until: &[String],
    placeholder: Option<&str>,
    description: Option<String>,
) -> CallHelp {
    if hole <= cmd_start {
        return CallHelp {
            route: view.route.clone(),
            readings: vec![ReadingHelp {
                active: ActiveSlot::Sequence {
                    slot_name,
                    expected: vec!["<command>".to_owned()],
                    description,
                },
                remaining: Vec::new(),
                description: view.description.clone(),
            }],
        };
    }
    let body_expected = describe_body_expectations(until, placeholder, &words[cmd_start..hole]);
    let body_reading = (!body_expected.is_empty()).then(|| ReadingHelp {
        active: ActiveSlot::Sequence {
            slot_name,
            expected: body_expected,
            description,
        },
        remaining: Vec::new(),
        description: view.description.clone(),
    });
    if let Some(mut inner) =
        describe_call(catalog, atoms, cmd_start, hole, typed_in_hole, depth + 1)
    {
        if let Some(body) = body_reading
            && !inner.readings.contains(&body)
        {
            inner.readings.push(body);
        }
        return inner;
    }
    let reading = body_reading.unwrap_or_else(|| ReadingHelp {
        active: ActiveSlot::Delegated,
        remaining: Vec::new(),
        description: view.description.clone(),
    });
    CallHelp {
        route: view.route.clone(),
        readings: vec![reading],
    }
}

fn expected_in_words(
    catalog: &SyntaxOnlyCatalog<'_>,
    holes: &[nu_protocol::Hole],
    scope_keys: &[String],
    tail: &[Option<&str>],
    cursor_word: usize,
    offset: usize,
) -> Vec<String> {
    let compiled = Compiled::for_words(catalog, holes, scope_keys, true);
    expected_in_parse(catalog, &compiled, Input::Words(tail), cursor_word, offset)
}

/// Prepend `command`'s whitespace-separated words before `rest`, returning the combined call
/// atoms and the number of prepended words.
fn argv_of_atoms<'a>(command: &'a str, rest: &[Atom<'a>]) -> (Vec<Atom<'a>>, usize) {
    let mut synthetic: Vec<Atom<'a>> = command
        .split_whitespace()
        .map(|word| Atom::bare(word, 0..0))
        .collect();
    let prefix = synthetic.len();
    synthetic.extend(rest.iter().cloned());
    (synthetic, prefix)
}

fn describe_candidates(
    catalog: &SyntaxOnlyCatalog<'_>,
    compiled: &Compiled,
    parse: &crate::earley::Parse,
) -> Vec<String> {
    let mut out = Vec::new();
    for cand in &parse.candidates {
        let label = match &cand.expect {
            Expect::Literal(lit) => format!("\"{lit}\""),
            Expect::Flag(fid) => compiled.flag(*fid).spelling.clone(),
            Expect::Hole(hid) => {
                let h = compiled.hole(*hid);
                let shape = format_shape_label(catalog, &h.shape);
                match h.name.as_deref() {
                    Some(name) if name != shape && !shape.is_empty() => {
                        format!("<{name}: {shape}>")
                    }
                    Some(name) => format!("<{name}>"),
                    None => format!("<{shape}>"),
                }
            }
        };
        if !out.contains(&label) {
            out.push(label);
        }
    }
    out
}
