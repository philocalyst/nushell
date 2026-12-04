//! Completion specifications: the slots, domains and rules of one reading of a command, as an
//! `extern` written in the completion language is lowered (by `nu-parser`) for the router.

use crate::{
    earley::{Granularity, SeqGrammar, SeqId},
    table::Table,
};
use std::{fmt, ops::Range, sync::Arc};

pub const MAX_INPUTS: usize = 8;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Code {
    Syntax,
    Grammar,
    Import,
    Binding,
    Duplicate,
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Syntax => "CPL001",
            Self::Grammar => "CPL002",
            Self::Import => "CPL003",
            Self::Binding => "CPL004",
            Self::Duplicate => "CPL005",
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: Code,
    pub at: Range<usize>,
    pub message: String,
}

impl Diagnostic {
    pub fn new(code: Code, at: Range<usize>, message: impl Into<String>) -> Self {
        Self {
            code,
            at,
            message: message.into(),
        }
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for Diagnostic {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SlotKind {
    Option,
    Required,
    Optional,
    Rest,
    Field,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Arity {
    Switch,
    Value,
    OptionalAttached,
}

/// How many words an option's value takes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Values {
    /// One word (or the rest of the option's word).
    #[default]
    One,
    /// A fixed number of words (`--arg: [name: T, value: U]`).
    Words(usize),
    /// Every word up to the next option (`--files: ...path`).
    UntilOption,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Slot {
    pub name: String,
    pub short: Option<String>,
    pub kind: SlotKind,
    pub arity: Arity,
    pub description: Option<String>,
    /// Offered and bound once: an option given already is not offered again, a word given to a
    /// positional is not offered again. Options of an `extern` are once unless written `-I*`.
    pub once: bool,
    /// True if this slot rebases subsequent `path`/`dir` completions (e.g. `-C: dir cwd`).
    pub cwd: bool,
    /// How many words the option's value takes.
    pub values: Values,
    /// An option spelled with holes glued to it (`-I<dir>`, `-std=<std>`, `"-c:<stream>"`): the
    /// rule of [`Spec::sequences`] its whole word reads.
    pub glued: Option<SeqId>,
    /// A positional that comes after a literal `--` in the signature.
    pub post_terminator: bool,
    /// The option this one negates (`--no-track` of `--[no-]track`).
    pub negated_of: Option<usize>,
}

impl Slot {
    pub fn option(name: impl Into<String>, short: Option<String>, takes_value: bool) -> Self {
        Self {
            name: name.into(),
            short,
            kind: SlotKind::Option,
            arity: if takes_value {
                Arity::Value
            } else {
                Arity::Switch
            },
            description: None,
            once: false,
            cwd: false,
            values: Values::One,
            glued: None,
            post_terminator: false,
            negated_of: None,
        }
    }

    pub fn valued(name: impl Into<String>, kind: SlotKind) -> Self {
        Self {
            name: name.into(),
            short: None,
            kind,
            arity: Arity::Value,
            description: None,
            once: false,
            cwd: false,
            values: Values::One,
            glued: None,
            post_terminator: false,
            negated_of: None,
        }
    }

    pub fn takes_value(&self) -> bool {
        self.arity != Arity::Switch
    }
}

/// Static candidate word with optional inline description.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WordItem {
    pub value: String,
    pub description: Option<String>,
}

impl WordItem {
    pub fn plain(value: impl Into<String>) -> Self {
        Self {
            value: value.into(),
            description: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Terminator {
    pub word: String,
    pub after: Option<String>,
}

impl Terminator {
    pub fn ends(&self, word: &str, body: &[Option<&str>]) -> bool {
        word == self.word && self.may_follow(body)
    }

    pub fn may_follow(&self, body: &[Option<&str>]) -> bool {
        let Some(after) = &self.after else {
            return !body.is_empty();
        };
        body.len() > 1 && body.last() == Some(&Some(after.as_str()))
    }
}

/// Where a table comes from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TableSource {
    /// A `const` table, known when the spec is read.
    Const(Arc<Table>),
    /// A provider: a `def` whose pipeline ends in a table, run by the host.
    Provider(String),
}

/// A column of the source filtered by the values of the hole or slot keyed like it, wherever it
/// is on the line (`ext` of `ff-codecs` by the extension of the output file).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Join {
    pub column: String,
    /// The name of the hole or slot of the same declaration whose values the column must hold.
    pub key: String,
}

/// Offers from a column of a table (`@source.column(k: v)`), narrowed by fixed cells and by the
/// values of other holes of the same declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TableDomain {
    pub source: TableSource,
    /// The column offered; `None` means the only column, or the one named like the hole.
    pub column: Option<String>,
    /// Columns fixed to a value (`(kind: branch)`).
    pub fixed: Vec<(String, String)>,
    pub joins: Vec<Join>,
    /// The provider's parameters, bound by name to the holes and flags of the call and of the
    /// routes it is under (`--profile`).
    pub params: Vec<Param>,
}

/// A parameter of a provider, which the line gives a value by its name or its short flag's
/// letter (`--socket(-L)` binds a `-L` or `--socket` of the call); `-` and `_` are alike.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Param {
    /// The name the provider is handed the value by.
    pub name: String,
    /// The letter of the provider's short flag, if it has a long one too.
    pub short: Option<String>,
}

impl Param {
    /// The names the line may give the parameter by: its name, then its short letter.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        std::iter::once(self.name.as_str()).chain(self.short.as_deref())
    }
}

impl From<&str> for Param {
    fn from(name: &str) -> Self {
        Self {
            name: name.to_owned(),
            short: None,
        }
    }
}

/// What a ledger hole does with the label it holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LedgerOp {
    /// Offers labels declared and not yet consumed (`(labels NAME)`).
    Available,
    /// Declares a label (`(labels NAME --declare)`).
    Declare,
    /// Consumes a declared label (`(labels NAME --consume)`).
    Consume,
}

impl fmt::Display for LedgerOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Available => "available",
            Self::Declare => "declare",
            Self::Consume => "consume",
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Domain {
    Words(Vec<WordItem>),
    Text,
    Path,
    Dir,
    /// Host-provided system domain (`users`, `groups`, `processes`, `pids`, `signals`, `env`, `env-assign`, `hosts`).
    System(String),
    Fallback,
    /// Remaining words (or words up to `until` terminators) form a nested command line.
    Command {
        until: Vec<Terminator>,
        /// Known options of the call still bind among the command's words (`--lazy`).
        lazy: bool,
        /// After an `until` word, the words that follow are another call of the same command
        /// (`--repeat`: tmux's `neww ; splitw`).
        repeat: bool,
    },
    /// Remaining words form a POSIX shell simple command in the world named by `world`.
    Script {
        world: Option<usize>,
        with: Vec<usize>,
    },
    /// A rule of [`Spec::sequences`], read as characters (a word slot) or words (a rest slot).
    Sequence {
        id: SeqId,
        granularity: Granularity,
    },
    /// A column of a table.
    Table(TableDomain),
    /// The word, split at `split`, is a command line of `command` (`-Wl,<args>: list<ld>`).
    ArgvOf {
        command: String,
        split: String,
    },
    /// A label of a ledger shared by the holes of a call (`(labels pads)`).
    Ledger {
        name: String,
        op: LedgerOp,
    },
}

impl fmt::Display for Domain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Words(ws) => {
                let names: Vec<&str> = ws.iter().map(|w| w.value.as_str()).collect();
                write!(f, "words [{}]", names.join(" "))
            }
            Self::Text => f.write_str("text"),
            Self::Path => f.write_str("path"),
            Self::Dir => f.write_str("dir"),
            Self::System(kind) => f.write_str(kind),
            Self::Fallback => f.write_str("fallback"),
            Self::Command { until, .. } if until.is_empty() => f.write_str("command"),
            Self::Command { until, .. } => {
                f.write_str("command until [")?;
                for (i, t) in until.iter().enumerate() {
                    if i > 0 {
                        f.write_str(" ")?;
                    }
                    write!(f, "{:?}", t.word)?;
                    if let Some(a) = &t.after {
                        write!(f, " after {a:?}")?;
                    }
                }
                f.write_str("]")
            }
            Self::Script { .. } => f.write_str("script"),
            Self::Sequence { id, granularity } => {
                write!(f, "sequence {} of {granularity}", id.index())
            }
            Self::Table(table) => {
                match &table.source {
                    TableSource::Const(_) => f.write_str("const table")?,
                    TableSource::Provider(name) => f.write_str(name)?,
                }
                if let Some(column) = &table.column {
                    write!(f, ".{column}")?;
                }
                if !table.fixed.is_empty() {
                    let fixed: Vec<String> = (table.fixed.iter())
                        .map(|(k, v)| format!("{k}: {v}"))
                        .collect();
                    write!(f, "({})", fixed.join(", "))?;
                }
                Ok(())
            }
            Self::ArgvOf { command, split } => write!(f, "argv-of {command} --split {split:?}"),
            Self::Ledger { name, op } => write!(f, "labels {name} ({op})"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuleKind {
    AtLeastOne,
    AtMostOne,
    ExactlyOne,
    Excludes,
    Overrides,
    Requires,
}

impl RuleKind {
    pub fn name(self) -> &'static str {
        match self {
            Self::AtLeastOne => "at-least-one",
            Self::AtMostOne => "at-most-one",
            Self::ExactlyOne => "exactly-one",
            Self::Excludes => "excludes",
            Self::Overrides => "overrides",
            Self::Requires => "requires",
        }
    }
}

impl fmt::Display for RuleKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    pub kind: RuleKind,
    pub group: Vec<usize>,
    /// Where the rule was written (`(--create | --extract | --list)`), for explanations.
    pub label: Option<String>,
}

impl Rule {
    pub fn new(kind: RuleKind, group: Vec<usize>) -> Self {
        Self {
            kind,
            group,
            label: None,
        }
    }

    /// This rule, explained as written.
    pub fn labelled(mut self, label: impl Into<String>) -> Self {
        self.label = Some(label.into());
        self
    }
}

/// A part of a route after its command words.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RouteKey {
    /// A flag declared on the parent, with the value that opens this section if any
    /// (`"iptables -m state"`).
    Flag { name: String, value: Option<String> },
    /// A word a positional slot of this reading holds (`"git checkout <branch: …>"`).
    Hole(usize),
}

/// What an `extern` declares besides its slots: its route after the command words and the
/// attributes written on it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExternMeta {
    /// Flags and holes that key this reading after its command words.
    pub keys: Vec<RouteKey>,
    /// Other spellings of the last route word (`@alias [neww]`).
    pub aliases: Vec<String>,
    /// Unique prefixes of options and routes bind (`@prefix`).
    pub prefix_match: bool,
    /// `--` is an ordinary word (`@no-terminator`).
    pub no_terminator: bool,
    /// A provider expanding an unknown subcommand word into words (`@expand git-aliases`).
    pub expand: Option<String>,
    /// The first word may bundle one-letter options whose values follow (`@bundle`, tar).
    pub bundle: bool,
    /// Flags whose sections replace each other rather than accumulate (`@last-wins [-m]`).
    pub last_wins: Vec<String>,
    /// The options may also be written after the words of a subcommand (`@global`).
    pub global: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Spec {
    route: Vec<String>,
    slots: Vec<Slot>,
    domains: Vec<Option<Domain>>,
    rules: Vec<Rule>,
    meta: ExternMeta,
    sequences: Arc<SeqGrammar>,
}

impl Spec {
    pub fn of_signature(route: Vec<String>, slots: Vec<Slot>) -> Self {
        Self {
            route,
            domains: vec![None; slots.len()],
            slots,
            rules: Vec::new(),
            meta: ExternMeta::default(),
            sequences: Arc::default(),
        }
    }

    /// One reading of an `extern`: options are spelled the way its slots are, and its sequence
    /// domains are rules of `sequences`.
    pub fn of_extern(
        route: Vec<String>,
        slots: Vec<Slot>,
        meta: ExternMeta,
        sequences: Arc<SeqGrammar>,
    ) -> Self {
        Self {
            meta,
            sequences,
            ..Self::of_signature(route, slots)
        }
    }

    pub fn meta(&self) -> &ExternMeta {
        &self.meta
    }

    /// The rules that sequence domains of this spec refer to.
    pub fn sequences(&self) -> &SeqGrammar {
        &self.sequences
    }

    /// Add a presence rule over option slots.
    pub fn add_rule(&mut self, rule: Rule) {
        self.rules.push(rule);
    }

    /// This reading with the slots, domains and rules of the sections it has opened: a section's
    /// slot replaces the parent's of the same spelling, the more specific route winning.
    pub fn with_sections<'s>(&self, sections: impl IntoIterator<Item = &'s Spec>) -> Self {
        let mut out = self.clone();
        for section in sections {
            out.absorb(section, true);
        }
        out
    }

    /// This reading of a subcommand with the options of the routes above it that are `@global`:
    /// they may be written after the subcommand's words too. The reading's own spelling wins.
    pub fn with_globals<'s>(&self, parents: impl IntoIterator<Item = &'s Spec>) -> Self {
        let mut out = self.clone();
        for parent in parents.into_iter().filter(|parent| parent.meta.global) {
            out.absorb(parent, false);
        }
        out
    }

    /// Take in `other`'s slots, domains and rules: all of them, an option replacing this spec's
    /// option of the same name (`replace`), or only its options no spelling of which this spec
    /// has already. A rule over a slot not taken in is dropped.
    fn absorb(&mut self, other: &Spec, replace: bool) {
        // The other's sequences join this spec's, its ids moved along.
        let shift = (!Arc::ptr_eq(&self.sequences, &other.sequences))
            .then(|| Arc::make_mut(&mut self.sequences).absorb(&other.sequences));
        let spelled = |spec: &Spec, slot: &Slot| {
            spec.option(&slot.name)
                .or_else(|| slot.short.as_deref().and_then(|short| spec.option(short)))
        };
        let mut moved: Vec<Option<usize>> = Vec::with_capacity(other.slots.len());
        for (i, slot) in other.slots.iter().enumerate() {
            let is_option = slot.kind == SlotKind::Option;
            if !replace && (!is_option || spelled(self, slot).is_some()) {
                moved.push(None);
                continue;
            }
            let mut slot = slot.clone();
            let mut domain = other.domains[i].clone();
            if let Some(shift) = shift {
                slot.glued = slot.glued.map(|id| shift.rule(id));
                domain = domain.map(|d| shift.domain(&d));
            }
            let at = match is_option.then(|| self.option(&slot.name)).flatten() {
                Some(at) => {
                    self.slots[at] = slot;
                    at
                }
                None => {
                    self.slots.push(slot);
                    self.domains.push(None);
                    self.slots.len() - 1
                }
            };
            self.domains[at] = domain;
            moved.push(Some(at));
        }
        for &at in moved.iter().flatten() {
            let negated = self.slots[at].negated_of;
            self.slots[at].negated_of = negated.and_then(|of| moved.get(of).copied().flatten());
        }
        for rule in &other.rules {
            if let Some(group) = rule.group.iter().map(|&s| moved[s]).collect() {
                self.rules.push(Rule {
                    group,
                    ..rule.clone()
                });
            }
        }
    }

    pub fn bind(&mut self, slot: usize, domain: Domain) {
        if let Some(d) = self.domains.get_mut(slot) {
            *d = Some(domain);
        }
    }

    pub fn route(&self) -> &[String] {
        &self.route
    }

    pub fn slots(&self) -> &[Slot] {
        &self.slots
    }

    pub fn domain(&self, slot: usize) -> Option<&Domain> {
        self.domains.get(slot)?.as_ref()
    }

    pub fn rules(&self) -> &[Rule] {
        &self.rules
    }

    pub fn slot(&self, name: &str) -> Option<usize> {
        self.slots.iter().position(|s| s.name == name)
    }

    pub fn option(&self, spelling: &str) -> Option<usize> {
        self.slots.iter().position(|s| {
            s.kind == SlotKind::Option
                && (s.name == spelling || s.short.as_deref() == Some(spelling))
        })
    }

    pub fn positionals(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.slots.len()).filter(|&i| {
            matches!(
                self.slots[i].kind,
                SlotKind::Required | SlotKind::Optional | SlotKind::Rest
            )
        })
    }

    pub fn key(&self, slot: usize) -> Vec<String> {
        self.route
            .iter()
            .cloned()
            .chain(self.slots.get(slot).map(|s| s.name.clone()))
            .collect()
    }

    pub fn names(&self, group: &[usize]) -> Vec<&str> {
        group
            .iter()
            .filter_map(|&s| self.slots.get(s).map(|sl| sl.name.as_str()))
            .collect()
    }
}

/// The text of the quoted string `s` starts with, and how many bytes the quoted string takes.
pub(crate) fn unescape_string(s: &str) -> Option<(String, usize)> {
    let quote = s.chars().next()?;
    if !matches!(quote, '"' | '\'') {
        return None;
    }
    let mut out = String::new();
    let mut chars = s.char_indices().skip(1);
    while let Some((i, c)) = chars.next() {
        if c == quote {
            return Some((out, i + c.len_utf8()));
        }
        if quote == '"' && c == '\\' {
            let (_, esc) = chars.next()?;
            out.push(match esc {
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                '\\' => '\\',
                '"' => '"',
                other => other,
            });
        } else {
            out.push(c);
        }
    }
    None
}
