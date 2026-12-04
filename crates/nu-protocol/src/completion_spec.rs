//! The parsed form of the completion language written with `extern` and `type`.
//!
//! An `extern` body and the right-hand side of a `type` alias are both *sequences*: bracketed
//! lists of literals, holes, flags, groups and back-references, with `a | b` alternatives. The
//! parser keeps them here with the span of every part, so that completion can lower them to its
//! own grammar and the highlighter and language server can point into them. Nothing here is
//! used to run a command: an `extern`'s [`Signature`] keeps its ordinary parameters for that.

use crate::{Completion, DeclId, Signature, Span, Spanned, SyntaxShape, TypeAliasId, Value};
use serde::{Deserialize, Serialize};
use std::{fmt, path::PathBuf, time::Duration};

/// A bracketed sequence `[ … ]`, or the right-hand side of a `type` alias.
///
/// The branches are alternatives (`[a] | [b]` on the right of a `type`, `( a | b )` in a group).
/// A sequence without alternatives has one branch.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Sequence {
    pub branches: Vec<Branch>,
    pub span: Span,
}

impl Sequence {
    /// Call `f` on every element of every branch, and on the elements nested in their groups,
    /// in the order written. Sequences inside types are not entered: they belong to the hole.
    pub fn visit<'a>(&'a self, f: &mut impl FnMut(&'a Element)) {
        for branch in &self.branches {
            for element in &branch.elements {
                element.visit(f);
            }
        }
    }
}

/// One alternative of a [`Sequence`]: its elements in order.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Branch {
    pub elements: Vec<Element>,
    pub span: Span,
}

/// One element of a sequence, with the span it was written at.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Element {
    pub kind: ElementKind,
    pub span: Span,
    /// The comments written beside or below the element, as for a parameter.
    pub description: String,
}

impl Element {
    /// Call `f` on this element and every element nested in its groups, in the order written.
    /// Sequences inside types are not entered: they belong to the hole.
    pub fn visit<'a>(&'a self, f: &mut impl FnMut(&'a Element)) {
        f(self);
        if let ElementKind::Group(group) = &self.kind {
            group.body.visit(f);
        }
    }
}

/// What an [`Element`] is.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ElementKind {
    /// Text that is written as is: `"@"`, `'#{'`.
    Literal(String),
    /// A typed value: `name: TYPE`, `TYPE`, `name?: TYPE`, `...name: TYPE`.
    Hole(Hole),
    /// A flag spelled the way the program spells it.
    Flag(Box<FlagSpec>),
    /// `( … )`, `( … )?`, `( … )*` or `( … )+`.
    Group(Box<Group>),
    /// `$name`: the same text the earlier hole `name` matched.
    BackRef(Spanned<String>),
    /// A literal `--` in an `extern`: positionals before it are written before the program's
    /// `--`, those after it after.
    Terminator,
}

/// A parenthesized group with its cardinality.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Group {
    pub body: Sequence,
    pub repeat: Repeat,
    /// The span of the `?`, `*` or `+` after the closing parenthesis.
    pub repeat_span: Option<Span>,
}

/// How often a [`Group`] matches.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Repeat {
    /// `( … )`: exactly once.
    Once,
    /// `( … )?`: at most once.
    Optional,
    /// `( … )*`: any number of times.
    ZeroOrMore,
    /// `( … )+`: at least once.
    OneOrMore,
}

/// A typed value in a sequence: a parameter of an `extern`, or a hole in a word.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Hole {
    /// The name, which binds provider parameters and joins table rows; none for `TYPE` alone.
    pub name: Option<Spanned<String>>,
    /// Written `name?: TYPE`: an optional positional of an `extern`.
    pub optional: bool,
    /// Written `...name: TYPE`: a rest positional, read word by word.
    pub rest: bool,
    pub ty: TypeExpr,
}

impl Hole {
    /// The name rows of a table join on: the hole's name, or for a hole without one, the column
    /// its source offers (`-u: list<string@procs.user>` joins as `user`).
    pub fn join_key(&self) -> Option<&str> {
        self.name
            .as_ref()
            .map(|name| name.item.as_str())
            .or_else(|| self.ty.column())
    }
}

/// The type of a hole or a flag's value, with the source of its completions.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypeExpr {
    pub kind: TypeKind,
    /// The span of the type, without its `@source`.
    pub span: Span,
    /// What `@source` offers, if one is written.
    pub completion: Option<Completion>,
    /// The span of the `@source`, from the `@`.
    pub completion_span: Option<Span>,
}

impl TypeExpr {
    /// The column a table source offers, when it names one; for `list<T>`, `T`'s.
    pub fn column(&self) -> Option<&str> {
        match (&self.completion, &self.kind) {
            (Some(Completion::Table(table)), _) => table.column.as_ref().map(|c| c.item.as_str()),
            (None, TypeKind::List(inner)) => inner.column(),
            _ => None,
        }
    }
}

/// What a [`TypeExpr`] reads.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TypeKind {
    /// An ordinary Nushell type: `string`, `int`, `path`, `oneof<…>`.
    Shape(SyntaxShape),
    /// `ws`, `text` or `quoted`.
    Builtin(SequenceBuiltin),
    /// A `type` alias, which may be defined later in the same block or module and may refer
    /// back to this one.
    Alias(TypeAliasId),
    /// The name of an `extern` inside `list<…>`: the comma-separated words are that command's
    /// line (`-Wl,<args>: list<ld>`).
    Command(String),
    /// `list<T>`: `a,b,c` in one word.
    List(Box<TypeExpr>),
    /// `record<k: T, …>`: `key=value` in one word.
    Record(Vec<RecordField>),
    /// An inline sequence `[ … ]`.
    Sequence(Sequence),
}

/// A field of a `record<k: T, …>` type.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RecordField {
    pub key: Spanned<String>,
    pub ty: TypeExpr,
}

/// The holes the completion language defines for text inside a word.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SequenceBuiltin {
    /// `ws`: optional whitespace.
    Ws,
    /// `text`: one or more characters, up to the next literal that can follow.
    Text,
    /// `quoted`: a quoted string.
    Quoted,
}

impl SequenceBuiltin {
    /// The builtin hole a word names.
    pub fn from_name(name: &[u8]) -> Option<Self> {
        match name {
            b"ws" => Some(Self::Ws),
            b"text" => Some(Self::Text),
            b"quoted" => Some(Self::Quoted),
            _ => None,
        }
    }
}

/// A flag of an `extern` or a `type`, spelled the way the program spells it.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FlagSpec {
    /// The spelling, with the man-page holes of a glued value: `-I<dir>` is the text `-I` and
    /// the hole `dir`. It starts with `-`, `+` or `/`. The parts' spans don't overlap each
    /// other or the markers: `--[no-]track(-t)` is the texts `--` and `track`.
    pub spelling: Vec<SpellingPart>,
    /// The span of the whole spelling, including any markers.
    pub span: Span,
    /// The short alternative written `(-s)` after a long spelling.
    pub short: Option<Spanned<char>>,
    /// `--[no-]name`: the span of `[no-]`. The flag and its negation override each other.
    pub negatable: Option<Span>,
    /// `--name[=]`: the span of `[=]`. The value is optional and only `=`-attached.
    pub optional_attached: Option<Span>,
    /// `-name*`: the span of `*`. The flag may be given more than once.
    pub repeatable: Option<Span>,
    pub value: FlagValue,
}

impl FlagSpec {
    /// The spelling as written, without markers: `--track`, `-I<dir>`.
    pub fn text(&self) -> String {
        self.spelling
            .iter()
            .map(|part| match part {
                SpellingPart::Text(text) => text.item.clone(),
                SpellingPart::Hole(hole) => {
                    format!("<{}>", hole.name.as_ref().map_or("", |name| &name.item))
                }
            })
            .collect()
    }

    /// The spelling's text before its first hole: `-I` for `-I<dir>`, all of `--track`
    /// (written in parts around its markers, `--[no-]track`).
    pub fn leading_text(&self) -> String {
        self.spelling
            .iter()
            .map_while(|part| match part {
                SpellingPart::Text(text) => Some(text.item.as_str()),
                SpellingPart::Hole(_) => None,
            })
            .collect()
    }

    /// The hole of the spelling that holds the flag's glued value, if it has one.
    pub fn value_hole(&self) -> Option<&Hole> {
        match self.value {
            FlagValue::Glued { hole } => match self.spelling.get(hole) {
                Some(SpellingPart::Hole(hole)) => Some(hole),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether the spelling has holes (`-I<dir>`, `-c:<stream: string>`).
    pub fn is_glued(&self) -> bool {
        self.spelling
            .iter()
            .any(|part| matches!(part, SpellingPart::Hole(_)))
    }

    /// The name the flag binds provider parameters by: the leading text without its leader
    /// and a trailing `=` or `:` (`track`, `exec`, `I`, `std`).
    pub fn name(&self) -> String {
        self.leading_text()
            .trim_start_matches(['-', '+', '/'])
            .trim_end_matches(['=', ':'])
            .to_string()
    }

    /// Every spelling that names this flag, without glued holes: `--track`, `--no-track` and
    /// `-t` for `--[no-]track(-t)`.
    pub fn spellings(&self) -> Vec<String> {
        let text = self.leading_text();
        let mut out = vec![text.to_string()];
        if self.negatable.is_some()
            && let Some(name) = text.strip_prefix("--")
        {
            out.push(format!("--no-{name}"));
        }
        if let Some(short) = &self.short {
            out.push(format!("-{}", short.item));
        }
        out
    }
}

/// A part of a [`FlagSpec`]'s spelling.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum SpellingPart {
    Text(Spanned<String>),
    /// A named hole in the spelling. `<name: TYPE>` is part of the flag's name, and a value
    /// after `:` is the next word (`"-c:<stream: string@[v a]>": string`). `<name>` has no
    /// type of its own: it is the flag's value, typed after `:` (`-I<dir>: directory`), see
    /// [`FlagValue::Glued`].
    Hole(Hole),
}

/// What a flag takes.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum FlagValue {
    /// Nothing: a switch.
    Switch,
    /// The value is glued to the spelling, in the hole that had no type of its own (`-I<dir>:
    /// directory` reads `-I/usr/include`, no next word). `hole` indexes [`FlagSpec::spelling`];
    /// that hole carries the type written after `:`.
    Glued { hole: usize },
    /// One value: `-p: int`, or the glued value of `-I<dir>: directory`.
    Value(TypeExpr),
    /// `--files: ...path`: several words, up to the next flag.
    Variadic(TypeExpr),
    /// `--arg: [name: T, value: U]`: a fixed number of words, one per hole.
    Words(Vec<Hole>),
}

/// The parts of an `extern` the completion language adds to its [`Signature`].
///
/// The signature's own parameters keep what Nushell needs to call the command; the body here
/// has everything, in the order written and with all spans.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExternMeta {
    /// The declared name, read as a sequence: the command and subcommand words, then any flag of
    /// the parent with a literal value (a section such as `"iptables -m state"`), then holes.
    pub route: Vec<RoutePart>,
    /// The body's elements in the order written: flags in any order, positionals in sequence.
    pub body: Vec<Element>,
    /// `@alias [neww]`: other names of the last route word.
    pub aliases: Vec<Spanned<String>>,
    /// `@prefix`: unique prefixes of options and subcommands bind.
    pub prefix: bool,
    /// `@no-terminator`: `--` does not end the options.
    pub no_terminator: bool,
    /// `@global`: the options may also be written after the words of a subcommand.
    pub global: bool,
    /// `@expand PROVIDER`: a provider expands the first word (git aliases).
    pub expand: Option<Spanned<DeclId>>,
    /// `@bundle`: the first word bundles letters whose values come from later words (tar, ar).
    pub bundle: bool,
    /// `@at-most-one [--a --b]`: sets of flags of which at most one may be given.
    pub at_most_one: Vec<Spanned<Vec<String>>>,
    /// `@last-wins [-m]`: flags whose later value replaces the earlier one.
    pub last_wins: Vec<Spanned<String>>,
    /// The other readings of the same name declared earlier in the same scope, oldest first.
    /// Each one is a whole signature whose own `readings` are empty.
    pub readings: Vec<Signature>,
}

impl ExternMeta {
    /// A meta with this route and body and no attributes.
    pub fn new(route: Vec<RoutePart>, body: Vec<Element>) -> Self {
        Self {
            route,
            body,
            aliases: vec![],
            prefix: false,
            no_terminator: false,
            global: false,
            expand: None,
            bundle: false,
            at_most_one: vec![],
            last_wins: vec![],
            readings: vec![],
        }
    }

    /// The flags of the body, including those inside groups, in the order written.
    pub fn flags(&self) -> impl Iterator<Item = &FlagSpec> {
        let mut out = vec![];
        for element in &self.body {
            element.visit(&mut |element| {
                if let ElementKind::Flag(flag) = &element.kind {
                    out.push(&**flag);
                }
            });
        }
        out.into_iter()
    }

    /// The flag one of whose [spellings](FlagSpec::spellings) is `spelling`.
    pub fn flag(&self, spelling: &str) -> Option<&FlagSpec> {
        self.flags()
            .find(|flag| flag.spellings().iter().any(|s| s == spelling))
    }

    /// Whether the route has a flag part, which makes the declaration a section of its parent.
    pub fn is_section(&self) -> bool {
        self.route
            .iter()
            .any(|part| matches!(part, RoutePart::Flag { .. }))
    }
}

/// A part of an `extern`'s declared name.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum RoutePart {
    /// The command or a subcommand word.
    Word(Spanned<String>),
    /// A word-level `type` the section is scoped to (`"ff-output -f mp4"`); only first.
    Type(Spanned<TypeAliasId>),
    /// A flag declared on the parent, with an optional literal value: `-m state`.
    Flag {
        flag: Spanned<String>,
        value: Option<Spanned<String>>,
    },
    /// `<name: TYPE>`: a hole in the name.
    Hole(Hole),
    /// `--`: the reading after the program's own `--` (`"git checkout --"`).
    Terminator(Span),
}

/// When a provider's rows go stale, from its `@refresh` attribute or inferred from its body.
/// Whatever it says, a change to a file the source was seen to read makes them stale too.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum RefreshPolicy {
    /// `@refresh once`: kept until what they were asked with changes.
    #[default]
    Once,
    /// `@refresh live`: never kept from one request to the next.
    Live,
    /// `@refresh 30sec`: stale after the duration, then refreshed in the background.
    Ttl(Duration),
    /// `@refresh --watch [paths]` (optionally with a duration): stale when one of the files
    /// changes, and after `ttl` if given.
    Watch {
        paths: Vec<PathBuf>,
        ttl: Option<Duration>,
    },
}

impl RefreshPolicy {
    /// The duration after which kept rows go stale, if any.
    pub fn ttl(&self) -> Option<Duration> {
        match self {
            Self::Ttl(ttl) => Some(*ttl),
            Self::Watch { ttl, .. } => *ttl,
            Self::Once | Self::Live => None,
        }
    }

    /// The paths explicitly watched for changes (`@refresh --watch [..]`).
    pub fn paths(&self) -> &[PathBuf] {
        match self {
            Self::Watch { paths, .. } => paths,
            _ => &[],
        }
    }

    /// This policy for rows whose reads could not be traced: they go stale after `ttl` at
    /// the latest.
    pub fn untraced(self, ttl: Duration) -> Self {
        match self {
            Self::Once => Self::Ttl(ttl),
            Self::Ttl(own) => Self::Ttl(own.min(ttl)),
            Self::Watch { paths, ttl: own } => Self::Watch {
                paths,
                ttl: Some(own.map_or(ttl, |own| own.min(ttl))),
            },
            Self::Live => Self::Live,
        }
    }
}

impl fmt::Display for RefreshPolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Once => f.write_str("once"),
            Self::Live => f.write_str("live"),
            Self::Ttl(ttl) => write!(f, "{ttl:?}"),
            Self::Watch { paths, ttl } => {
                f.write_str("--watch [")?;
                for (i, path) in paths.iter().enumerate() {
                    if i > 0 {
                        f.write_str(" ")?;
                    }
                    write!(f, "{}", path.display())?;
                }
                f.write_str("]")?;
                match ttl {
                    Some(ttl) => write!(f, " {ttl:?}"),
                    None => Ok(()),
                }
            }
        }
    }
}

/// A table source: `@source.column(k: v, …)`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TableSource {
    pub table: TableRef,
    /// The span of the source's name (`git-refs`, `$tbl`, `hosts`).
    pub table_span: Span,
    /// The column offered; without one, the single column, or the column named like the hole.
    pub column: Option<Spanned<String>>,
    /// `(k: v, …)`: columns fixed to a value.
    pub fixed: Vec<FixedColumn>,
}

/// Where a [`TableSource`]'s rows come from.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TableRef {
    /// A `def` whose pipeline ends in a list or table.
    Provider(DeclId),
    /// A `const` table or list, evaluated when the declaration was parsed.
    Const(Box<Value>),
    /// A table the engine provides.
    Builtin(BuiltinTable),
}

/// The tables the engine provides for `@NAME`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BuiltinTable {
    Hosts,
    Users,
    Groups,
    Signals,
    /// Running processes' ids, described by their names.
    Processes,
    /// Environment variable names.
    Env,
    /// Entries of the working directory.
    Cwd,
    /// Nothing: the hole offers no values.
    None,
}

impl BuiltinTable {
    /// The builtin table a source name means.
    pub fn from_name(name: &[u8]) -> Option<Self> {
        Some(match name {
            b"hosts" => Self::Hosts,
            b"users" => Self::Users,
            b"groups" => Self::Groups,
            b"signals" => Self::Signals,
            b"processes" => Self::Processes,
            b"env" => Self::Env,
            b"cwd" => Self::Cwd,
            b"none" => Self::None,
            _ => return None,
        })
    }

    /// The name the table is written with.
    pub fn name(self) -> &'static str {
        match self {
            Self::Hosts => "hosts",
            Self::Users => "users",
            Self::Groups => "groups",
            Self::Signals => "signals",
            Self::Processes => "processes",
            Self::Env => "env",
            Self::Cwd => "cwd",
            Self::None => "none",
        }
    }
}

impl fmt::Display for BuiltinTable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// `(k: v)` in a table source: rows whose column `k` is `v`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FixedColumn {
    pub column: Spanned<String>,
    pub value: Spanned<String>,
}

/// A value that is itself something else to complete.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Delegation {
    /// `@command` or `@(command --until [";"] --repeat --lazy)`: the rest is a command line.
    /// `until` words end it, `repeat` starts another after them, and `lazy` lets the wrapper's
    /// own options still bind after its fixed positionals.
    Command {
        until: Vec<String>,
        repeat: bool,
        lazy: bool,
    },
    /// `@(argv-of CMD --split ",")`: the word, split, is `CMD`'s command line.
    ArgvOf {
        command: Spanned<String>,
        split: Option<String>,
    },
    /// `@(script sh)`: shell code in a word.
    Script { shell: Spanned<String> },
    /// `@remote` or `@(remote destination)`: paths in the world the named hole points to.
    Remote {
        destination: Option<Spanned<String>>,
    },
}

/// `(labels NAME)`: labels declared on the line and not yet consumed.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Ledger {
    pub name: Spanned<String>,
    pub op: LedgerOp,
}

/// What a [`Ledger`] hole does with its label.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LedgerOp {
    /// `(labels NAME)`: offers the labels available.
    Available,
    /// `(labels NAME --declare)`: declares a new label.
    Declare,
    /// `(labels NAME --consume)`: offers and consumes one.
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
