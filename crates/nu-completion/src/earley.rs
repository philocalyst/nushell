//! Earley parsing of declared sequences: the bracketed lists of literals, holes, groups,
//! repetitions and alternatives that `extern` bodies and `type` aliases are written in.
//!
//! ```text
//! type ssh-target = [(user: string@ssh-hosts.user "@")? host: string@ssh-hosts.host (":" port: int)?]
//! type tmux-format = [(text | "#{" tmux-expr "}")*]
//! ```
//!
//! A sequence reads the characters of one word ([`Granularity::Chars`]) or whole words
//! ([`Granularity::Words`]); the same rule may be used either way. Rules may refer to each other
//! and to themselves, and a back-reference (`$delim`) matches the text an earlier hole matched.
//!
//! Parsing keeps every reading at once. The chart answers what can be written at the cursor in
//! each of them, and which values each named hole holds on both sides of the cursor: the token
//! under the cursor is read as a wildcard that the rest of the input must still be able to
//! follow, so a value right of the cursor (an output file name, a data file) still binds.
//!

use crate::spec::{Code, Diagnostic, Domain, unescape_string};
use nu_utils::time::Instant;
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    fmt,
    ops::Range,
};

/// The longest input read: bytes of a word, or words of a line.
pub const MAX_INPUT: usize = 4096;
/// The most chart items one parse may hold before it gives up.
pub const MAX_ITEMS: usize = 200_000;
/// The most distinct readings reported for a parse or for one candidate.
pub const MAX_READINGS: usize = 32;

/// What a sequence reads: the characters of one word, or the words of a line (`None` for a
/// word whose text is not known, such as a spread or an expression).
#[derive(Debug, Clone, Copy)]
pub enum Input<'a> {
    Chars(&'a str),
    Words(&'a [Option<&'a str>]),
}

impl<'a> From<&'a str> for Input<'a> {
    fn from(s: &'a str) -> Self {
        Self::Chars(s)
    }
}

impl<'a> From<&'a [Option<&'a str>]> for Input<'a> {
    fn from(w: &'a [Option<&'a str>]) -> Self {
        Self::Words(w)
    }
}

/// A rule of a [`SeqGrammar`]: a named `type` or an anonymous body.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SeqId(u32);

/// A hole of a [`SeqGrammar`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct HoleId(u32);

/// A flag written inside a sequence (`[-name: glob]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FlagId(u32);

macro_rules! index_id {
    ($($id:ident),*) => {$(
        impl $id {
            /// The position of this id in its grammar's table.
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
    )*};
}
index_id!(SeqId, HoleId, FlagId);

/// What a sequence reads: the characters of one word, or whole words.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Granularity {
    /// The characters of one word (a flag value, a positional, a hole inside a word).
    Chars,
    /// Whole words (a rest slot, `...x: T`).
    Words,
}

impl fmt::Display for Granularity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Chars => "characters",
            Self::Words => "words",
        })
    }
}

/// How a hole reads its text. What it offers is its [`Hole::domain`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Lexeme {
    /// One or more characters ending where something that may follow begins; one word when
    /// reading words (`string`, `path`, ...).
    Free,
    /// An optional `-` and digits (`int`).
    Int,
    /// Exactly one of these words (`string@[a u x]`).
    OneOf(Vec<String>),
    /// What a rule reads (`destination: ssh-target`). Reading words, the hole is one word whose
    /// characters the rule reads.
    Seq(SeqId),
}

/// A hole: a typed, optionally named place whose value binds providers and joins by name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hole {
    pub name: Option<String>,
    pub lexeme: Lexeme,
    /// Where offers for the hole come from, if anywhere.
    pub domain: Option<Domain>,
    /// The hole is one item of a list (`a@x,b@y`): the holes inside it join within it.
    pub instance: bool,
}

impl Hole {
    /// A hole reading `lexeme`, offering nothing.
    pub fn new(name: Option<&str>, lexeme: Lexeme) -> Self {
        Self {
            name: name.map(str::to_owned),
            lexeme,
            domain: None,
            instance: false,
        }
    }

    /// This hole, an item of a list whose holes join within it.
    pub fn instance(mut self) -> Self {
        self.instance = true;
        self
    }

    /// This hole, offering from `domain`.
    pub fn offering(mut self, domain: Domain) -> Self {
        self.domain = Some(domain);
        self
    }

    /// Whether the chart records what the hole matched: it has a key, holds a ledger label
    /// (`string@(labels pads)` needs no name), or is an item of a list.
    pub fn binds(&self) -> bool {
        self.instance || self.key().is_some() || matches!(self.domain, Some(Domain::Ledger { .. }))
    }

    /// The name the hole's value joins and binds by: its own, or for an unnamed hole offering
    /// a table column, that column's (`list<string@procs.user>` holds users).
    pub fn key(&self) -> Option<&str> {
        self.name.as_deref().or(match &self.domain {
            Some(Domain::Table(table)) => table.column.as_deref(),
            _ => None,
        })
    }
}

/// A flag inside a sequence: its spelling and the hole of its value, if it takes one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeqFlag {
    pub spelling: String,
    pub value: Option<HoleId>,
    pub description: Option<String>,
}

/// One element of a sequence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeqAtom {
    /// `"@"`, `'#{'`. A literal that begins and ends with a letter, digit or `_` (`"select"`)
    /// matches only at identifier boundaries.
    Literal(String),
    /// `name: TYPE@SOURCE` or `TYPE@SOURCE`.
    Hole(HoleId),
    /// `( … )` or the elements of a sequence, in order.
    Group(Vec<SeqAtom>),
    /// `( … )?`
    Optional(Box<SeqAtom>),
    /// `( … )*` (`min` 0) and `( … )+` (`min` 1).
    Repeat { atom: Box<SeqAtom>, min: u32 },
    /// `a | b`
    Alt(Vec<SeqAtom>),
    /// `$name`: the text the latest hole called `name` matched.
    BackRef(String),
    /// `ws`: optional whitespace. Reading words it matches nothing, words being apart already.
    Ws,
    /// `text`: one or more characters (words, reading words) ending where what may follow begins.
    Text,
    /// `quoted`: a quoted string (one word, reading words).
    Quoted,
    /// A `type` name: that rule, read the same way.
    TypeRef(SeqId),
    /// A flag spelling, then its value if it takes one (`-name: glob`).
    Flag(FlagId),
}

impl SeqAtom {
    /// `"text"`
    pub fn lit(text: impl Into<String>) -> Self {
        Self::Literal(text.into())
    }

    /// `( … )?`
    pub fn opt(atom: Self) -> Self {
        Self::Optional(Box::new(atom))
    }

    /// `( … )*`
    pub fn star(atom: Self) -> Self {
        Self::Repeat {
            atom: Box::new(atom),
            min: 0,
        }
    }

    /// `( … )+`
    pub fn plus(atom: Self) -> Self {
        Self::Repeat {
            atom: Box::new(atom),
            min: 1,
        }
    }
}

/// A rule: its name and, once defined, its body. Declaring every name before defining any lets
/// rules refer to each other.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeqRule {
    pub name: String,
    pub body: Option<SeqAtom>,
}

/// The rules, holes and flags of the sequences one declaration (or module) writes.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SeqGrammar {
    rules: Vec<SeqRule>,
    holes: Vec<Hole>,
    flags: Vec<SeqFlag>,
}

/// Where the rules, holes and flags of a grammar absorbed into another now are.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Shift {
    rules: u32,
    holes: u32,
    flags: u32,
}

impl Shift {
    pub fn rule(self, id: SeqId) -> SeqId {
        SeqId(id.0 + self.rules)
    }

    pub fn hole(self, id: HoleId) -> HoleId {
        HoleId(id.0 + self.holes)
    }

    pub fn flag(self, id: FlagId) -> FlagId {
        FlagId(id.0 + self.flags)
    }

    /// `domain`, its sequence moved with the grammar.
    pub fn domain(self, domain: &Domain) -> Domain {
        match domain {
            Domain::Sequence { id, granularity } => Domain::Sequence {
                id: self.rule(*id),
                granularity: *granularity,
            },
            other => other.clone(),
        }
    }

    fn atom(self, atom: &SeqAtom) -> SeqAtom {
        let many = |items: &[SeqAtom]| items.iter().map(|a| self.atom(a)).collect();
        match atom {
            SeqAtom::Hole(id) => SeqAtom::Hole(self.hole(*id)),
            SeqAtom::TypeRef(id) => SeqAtom::TypeRef(self.rule(*id)),
            SeqAtom::Flag(id) => SeqAtom::Flag(self.flag(*id)),
            SeqAtom::Group(items) => SeqAtom::Group(many(items)),
            SeqAtom::Alt(items) => SeqAtom::Alt(many(items)),
            SeqAtom::Optional(inner) => SeqAtom::Optional(Box::new(self.atom(inner))),
            SeqAtom::Repeat { atom, min } => SeqAtom::Repeat {
                atom: Box::new(self.atom(atom)),
                min: *min,
            },
            other => other.clone(),
        }
    }
}

/// A parse gave up: the input or the chart grew past its bounds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Overflow;

impl fmt::Display for Overflow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "sequence parse exceeds {MAX_INPUT} input symbols or {MAX_ITEMS} chart items"
        )
    }
}

impl std::error::Error for Overflow {}

impl SeqGrammar {
    /// The rule called `name`, declared now if it was not yet.
    pub fn declare(&mut self, name: &str) -> SeqId {
        if let Some(id) = self.find(name) {
            return id;
        }
        self.rules.push(SeqRule {
            name: name.to_owned(),
            body: None,
        });
        SeqId(self.rules.len() as u32 - 1)
    }

    /// Give rule `id` its body.
    pub fn define(&mut self, id: SeqId, body: SeqAtom) {
        self.rules[id.index()].body = Some(body);
    }

    /// Declare and define an anonymous rule (the inline sequence of one slot).
    pub fn anonymous(&mut self, body: SeqAtom) -> SeqId {
        self.rules.push(SeqRule {
            name: String::new(),
            body: Some(body),
        });
        SeqId(self.rules.len() as u32 - 1)
    }

    /// Append `other`'s rules, holes and flags, returning where its ids moved. Its named rules
    /// keep their names; [`SeqGrammar::find`] still finds this grammar's first.
    pub fn absorb(&mut self, other: &SeqGrammar) -> Shift {
        let shift = Shift {
            rules: self.rules.len() as u32,
            holes: self.holes.len() as u32,
            flags: self.flags.len() as u32,
        };
        self.rules.extend(other.rules.iter().map(|rule| SeqRule {
            name: rule.name.clone(),
            body: rule.body.as_ref().map(|b| shift.atom(b)),
        }));
        self.holes.extend(other.holes.iter().map(|hole| Hole {
            name: hole.name.clone(),
            lexeme: match &hole.lexeme {
                Lexeme::Seq(id) => Lexeme::Seq(shift.rule(*id)),
                other => other.clone(),
            },
            domain: hole.domain.as_ref().map(|d| shift.domain(d)),
            instance: hole.instance,
        }));
        self.flags.extend(other.flags.iter().map(|flag| SeqFlag {
            value: flag.value.map(|v| shift.hole(v)),
            ..flag.clone()
        }));
        shift
    }

    pub fn find(&self, name: &str) -> Option<SeqId> {
        (!name.is_empty())
            .then(|| self.rules.iter().position(|r| r.name == name))
            .flatten()
            .map(|i| SeqId(i as u32))
    }

    pub fn rule(&self, id: SeqId) -> &SeqRule {
        &self.rules[id.index()]
    }

    /// The literal rule `id` begins with, if it begins with one (`"-I"` of `["-I" dir]`).
    pub fn leading_literal(&self, id: SeqId) -> Option<&str> {
        let mut atom = self.rule(id).body.as_ref()?;
        // A rule that begins with itself (`a = [a "x"]`) begins with no literal.
        let mut entered = BTreeSet::from([id]);
        loop {
            match atom {
                SeqAtom::Literal(text) => return Some(text),
                SeqAtom::Group(items) => atom = items.first()?,
                SeqAtom::TypeRef(inner) if entered.insert(*inner) => {
                    atom = self.rule(*inner).body.as_ref()?;
                }
                _ => return None,
            }
        }
    }

    pub fn add_hole(&mut self, hole: Hole) -> HoleId {
        self.holes.push(hole);
        HoleId(self.holes.len() as u32 - 1)
    }

    pub fn hole(&self, id: HoleId) -> &Hole {
        &self.holes[id.index()]
    }

    pub fn holes(&self) -> impl Iterator<Item = (HoleId, &Hole)> {
        (self.holes.iter().enumerate()).map(|(i, h)| (HoleId(i as u32), h))
    }

    pub fn add_flag(&mut self, flag: SeqFlag) -> FlagId {
        self.flags.push(flag);
        FlagId(self.flags.len() as u32 - 1)
    }

    pub fn flag(&self, id: FlagId) -> &SeqFlag {
        &self.flags[id.index()]
    }

    /// Check what parsing cannot: every rule used is defined, literals are not empty,
    /// back-references name a hole, and no two free texts are adjacent (`text text` cannot tell
    /// where one ends).
    pub fn check(&self) -> Result<(), Diagnostic> {
        let err = |message: String| Err(Diagnostic::new(Code::Grammar, 0..0, message));
        for rule in &self.rules {
            match &rule.body {
                None => return err(format!("type `{}` is used but never defined", rule.name)),
                Some(body) => self.check_atom(body)?,
            }
        }
        for hole in &self.holes {
            if let Lexeme::Seq(id) = hole.lexeme
                && id.index() >= self.rules.len()
            {
                return err(format!("hole refers to unknown sequence {}", id.0));
            }
        }
        Ok(())
    }

    fn check_atom(&self, atom: &SeqAtom) -> Result<(), Diagnostic> {
        let err = |message: String| Err(Diagnostic::new(Code::Grammar, 0..0, message));
        match atom {
            SeqAtom::Literal(text) if text.is_empty() => err("empty literal".into()),
            SeqAtom::BackRef(name) if !self.holes.iter().any(|h| h.name.as_ref() == Some(name)) => {
                err(format!("`${name}` refers to no hole called `{name}`"))
            }
            SeqAtom::TypeRef(id) if id.index() >= self.rules.len() => {
                err(format!("unknown sequence {}", id.0))
            }
            SeqAtom::Group(items) => {
                let free = |a: &SeqAtom| match a {
                    SeqAtom::Text => true,
                    SeqAtom::Hole(h) => self.hole(*h).lexeme == Lexeme::Free,
                    _ => false,
                };
                if items.windows(2).any(|w| free(&w[0]) && free(&w[1])) {
                    return err("two free texts in a row cannot tell where one ends".into());
                }
                items.iter().try_for_each(|a| self.check_atom(a))
            }
            SeqAtom::Alt(items) => items.iter().try_for_each(|a| self.check_atom(a)),
            SeqAtom::Optional(inner) | SeqAtom::Repeat { atom: inner, .. } => {
                self.check_atom(inner)
            }
            _ => Ok(()),
        }
    }

    /// Parse `input` (characters or words, which decides the granularity) as rule `root`.
    /// With a `cursor`, also find what may be written there.
    pub fn parse(
        &self,
        root: SeqId,
        input: Input<'_>,
        cursor: Option<Cursor<'_>>,
    ) -> Result<Parse, Overflow> {
        let (mode, len) = match input {
            Input::Chars(s) => (Granularity::Chars, s.len()),
            Input::Words(w) => (Granularity::Words, w.len()),
        };
        if len > MAX_INPUT {
            return Err(Overflow);
        }
        let compiled = Compiled::new(self, root, mode);
        let mut chart = Chart::new(&compiled, input, cursor, None);
        chart.run()?;
        chart.finish()
    }

    /// One derivation of `input` as rule `root`: what reads each piece of it, in order. The
    /// reading binding the most holes is taken; input that is no sentence yet (a line being
    /// typed) gives the derivation of the longest prefix the chart reached. Gives up past
    /// `deadline` as it does past [`MAX_ITEMS`].
    pub fn derive(
        &self,
        root: SeqId,
        input: Input<'_>,
        deadline: Option<Instant>,
    ) -> Result<Derivation, Overflow> {
        let (mode, len) = match input {
            Input::Chars(s) => (Granularity::Chars, s.len()),
            Input::Words(w) => (Granularity::Words, w.len()),
        };
        if len > MAX_INPUT {
            return Err(Overflow);
        }
        let compiled = Compiled::new(self, root, mode);
        let mut chart = Chart::new(&compiled, input, None, deadline);
        chart.run()?;
        Ok(chart.derivation())
    }
}

/// What reads a [`Piece`] of the input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Read {
    /// A literal (`"#{"`, `"-o"`).
    Literal,
    /// A flag's spelling.
    Flag(FlagId),
    /// A hole.
    Hole(HoleId),
    /// What a back-referenced hole matched (`$delim`).
    BackRef,
    /// `ws`
    Space,
    /// `text`
    Text,
    /// `quoted`
    Quoted,
}

/// A piece of the input and what reads it: bytes reading characters, words reading words.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Piece {
    pub range: Range<usize>,
    pub read: Read,
}

/// One derivation of an input: its pieces in order, and the literals among them that open and
/// close a bracket written in the same sequence (`"#{" tmux-expr "}"`, `"(" find-expr ")"`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Derivation {
    pub pieces: Vec<Piece>,
    /// Pairs of indices into `pieces`: an opening literal and the one closing it.
    pub brackets: Vec<(usize, usize)>,
    /// Whether the whole input is a sentence; if not, the pieces read a prefix of it.
    pub complete: bool,
}

/// Where in `literal` the bracket it opens is (`{` of `#{`), or `None` if it opens none.
pub fn opening_bracket(literal: &str) -> Option<usize> {
    literal.rfind(['(', '[', '{'])
}

/// Where in `literal` the bracket it closes is, or `None` if it closes none.
pub fn closing_bracket(literal: &str) -> Option<usize> {
    literal.find([')', ']', '}'])
}

/// The bracket that closes `open`.
fn closer_of(open: u8) -> u8 {
    match open {
        b'(' => b')',
        b'[' => b']',
        _ => b'}',
    }
}

/// Where the cursor is, and how typed text is matched against what may be written there.
#[derive(Clone, Copy)]
pub struct Cursor<'f> {
    /// Reading characters: the byte offset of the cursor. Reading words: the word it is in.
    pub at: usize,
    /// Reading words: the byte offset of the cursor in word `at`. Unused reading characters.
    pub offset: usize,
    /// Whether what is typed may become a candidate (`fits(typed, candidate)`).
    pub fits: &'f dyn Fn(&str, &str) -> bool,
}

impl fmt::Debug for Cursor<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (f.debug_struct("Cursor"))
            .field("at", &self.at)
            .field("offset", &self.offset)
            .finish_non_exhaustive()
    }
}

/// What a hole that binds (see [`Hole::binds`]) matched in one reading.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Binding {
    pub hole: HoleId,
    /// The word it is in (always 0 reading characters).
    pub atom: usize,
    /// Where in that word, in bytes.
    pub range: Range<usize>,
}

/// The values one reading binds, in input order.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct Reading {
    pub bindings: Vec<Binding>,
}

impl Reading {
    /// The bindings of holes keyed `key` (see [`Hole::key`]).
    pub fn keyed<'r>(
        &'r self,
        grammar: &'r SeqGrammar,
        key: &'r str,
    ) -> impl Iterator<Item = &'r Binding> + 'r {
        (self.bindings.iter()).filter(move |b| grammar.hole(b.hole).key() == Some(key))
    }
}

/// What may be written at the cursor.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expect {
    /// This text: a literal, or what a back-referenced hole matched.
    Literal(String),
    /// A value of this hole.
    Hole(HoleId),
    /// This flag's spelling.
    Flag(FlagId),
}

/// One thing that may be written at the cursor, in the readings the rest of the input allows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Candidate {
    pub expect: Expect,
    /// The word it is written in (always 0 reading characters).
    pub atom: usize,
    /// What it replaces in that word, in bytes: from where it starts to the end of the token at
    /// the cursor that the rest of the input can follow.
    pub replace: Range<usize>,
    /// The readings it is part of, with the values the rest of the input binds.
    pub readings: Vec<Reading>,
    /// Reading words, a hole whose characters a rule reads: that inner parse at the cursor.
    pub nested: Option<Box<Parse>>,
}

/// The result of parsing a sequence.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Parse {
    /// Whether the whole input is a sentence of the sequence.
    pub complete: bool,
    /// Whether the input may still become one (it is a prefix of a sentence).
    pub viable: bool,
    /// The bindings of each complete reading.
    pub readings: Vec<Reading>,
    /// What may be written at the cursor.
    pub candidates: Vec<Candidate>,
}

// --- Compilation to productions ---

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Term<'g> {
    Lit(&'g str),
    Hole(HoleId),
    Flag(FlagId),
    BackRef(&'g str),
    Space,
    Text,
    Quoted,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sym<'g> {
    Nt(u32),
    T(Term<'g>),
}

#[derive(Debug)]
struct Prod<'g> {
    lhs: u32,
    rhs: Vec<Sym<'g>>,
    /// A binding hole whose characters a rule reads: its binding is recorded on completion.
    capture: Option<HoleId>,
}

/// What may begin a symbol string: where a free text may end.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct First<'g> {
    lits: BTreeSet<&'g str>,
    /// Holes whose matched text may begin here (`$delim`).
    backrefs: BTreeSet<&'g str>,
    digit: bool,
    quote: bool,
    space: bool,
    any: bool,
}

impl<'g> First<'g> {
    fn absorb(&mut self, other: &Self) -> bool {
        let before = (
            self.lits.len(),
            self.backrefs.len(),
            self.digit,
            self.quote,
            self.space,
            self.any,
        );
        self.lits.extend(other.lits.iter().copied());
        self.backrefs.extend(other.backrefs.iter().copied());
        self.digit |= other.digit;
        self.quote |= other.quote;
        self.space |= other.space;
        self.any |= other.any;
        before
            != (
                self.lits.len(),
                self.backrefs.len(),
                self.digit,
                self.quote,
                self.space,
                self.any,
            )
    }
}

struct Compiled<'g> {
    grammar: &'g SeqGrammar,
    mode: Granularity,
    prods: Vec<Prod<'g>>,
    by_lhs: Vec<Vec<u32>>,
    rules: HashMap<SeqId, u32>,
    start: u32,
    /// For each free text in a production, what may begin after it.
    stops: HashMap<(u32, u16), First<'g>>,
}

impl<'g> Compiled<'g> {
    fn new(grammar: &'g SeqGrammar, root: SeqId, mode: Granularity) -> Self {
        let mut c = Self {
            grammar,
            mode,
            prods: Vec::new(),
            by_lhs: Vec::new(),
            rules: HashMap::new(),
            start: 0,
            stops: HashMap::new(),
        };
        c.start = c.nt();
        let root = c.rule(root);
        c.prod(c.start, vec![Sym::Nt(root)], None);
        c.compute_stops();
        c
    }

    fn nt(&mut self) -> u32 {
        self.by_lhs.push(Vec::new());
        self.by_lhs.len() as u32 - 1
    }

    fn prod(&mut self, lhs: u32, rhs: Vec<Sym<'g>>, capture: Option<HoleId>) {
        self.by_lhs[lhs as usize].push(self.prods.len() as u32);
        self.prods.push(Prod { lhs, rhs, capture });
    }

    fn rule(&mut self, id: SeqId) -> u32 {
        if let Some(&nt) = self.rules.get(&id) {
            return nt;
        }
        let nt = self.nt();
        self.rules.insert(id, nt);
        match &self.grammar.rule(id).body {
            Some(SeqAtom::Alt(alts)) => {
                for alt in alts {
                    let rhs = self.lower(alt);
                    self.prod(nt, rhs, None);
                }
            }
            Some(body) => {
                let rhs = self.lower(body);
                self.prod(nt, rhs, None);
            }
            None => {}
        }
        nt
    }

    fn lower(&mut self, atom: &'g SeqAtom) -> Vec<Sym<'g>> {
        let mut out = Vec::new();
        self.lower_into(atom, &mut out);
        out
    }

    fn lower_into(&mut self, atom: &'g SeqAtom, out: &mut Vec<Sym<'g>>) {
        match atom {
            SeqAtom::Literal(text) => out.push(Sym::T(Term::Lit(text))),
            SeqAtom::Hole(hole) => self.lower_hole(*hole, out),
            SeqAtom::Group(items) => items.iter().for_each(|a| self.lower_into(a, out)),
            SeqAtom::Optional(inner) => {
                let nt = self.nt();
                self.prod(nt, Vec::new(), None);
                let rhs = self.lower(inner);
                self.prod(nt, rhs, None);
                out.push(Sym::Nt(nt));
            }
            SeqAtom::Repeat { atom: inner, min } => {
                for _ in 0..*min {
                    self.lower_into(inner, out);
                }
                let nt = self.nt();
                self.prod(nt, Vec::new(), None);
                let mut rhs = vec![Sym::Nt(nt)];
                self.lower_into(inner, &mut rhs);
                self.prod(nt, rhs, None);
                out.push(Sym::Nt(nt));
            }
            SeqAtom::Alt(alts) => {
                let nt = self.nt();
                for alt in alts {
                    let rhs = self.lower(alt);
                    self.prod(nt, rhs, None);
                }
                out.push(Sym::Nt(nt));
            }
            SeqAtom::BackRef(name) => out.push(Sym::T(Term::BackRef(name))),
            SeqAtom::Ws if self.mode == Granularity::Words => {}
            SeqAtom::Ws => {
                let nt = self.nt();
                self.prod(nt, Vec::new(), None);
                self.prod(nt, vec![Sym::T(Term::Space)], None);
                out.push(Sym::Nt(nt));
            }
            SeqAtom::Text => out.push(Sym::T(Term::Text)),
            SeqAtom::Quoted => out.push(Sym::T(Term::Quoted)),
            SeqAtom::TypeRef(id) => {
                let nt = self.rule(*id);
                out.push(Sym::Nt(nt));
            }
            SeqAtom::Flag(flag) => {
                out.push(Sym::T(Term::Flag(*flag)));
                if let Some(value) = self.grammar.flag(*flag).value {
                    self.lower_hole(value, out);
                }
            }
        }
    }

    fn lower_hole(&mut self, id: HoleId, out: &mut Vec<Sym<'g>>) {
        let hole = self.grammar.hole(id);
        match (self.mode, &hole.lexeme) {
            (Granularity::Chars, Lexeme::Seq(rule)) => {
                let inner = self.rule(*rule);
                if hole.binds() {
                    let nt = self.nt();
                    self.prod(nt, vec![Sym::Nt(inner)], Some(id));
                    out.push(Sym::Nt(nt));
                } else {
                    out.push(Sym::Nt(inner));
                }
            }
            _ => out.push(Sym::T(Term::Hole(id))),
        }
    }

    fn is_free(&self, term: Term<'g>) -> bool {
        match (self.mode, term) {
            (_, Term::Text) => true,
            (Granularity::Chars, Term::Hole(h)) => self.grammar.hole(h).lexeme == Lexeme::Free,
            _ => false,
        }
    }

    /// Whether `term` is a free word among words, which yields to structure the same way: a
    /// free hole, or one whose rule begins with no literal (`out: [text "." ext]`).
    fn is_free_word(&self, term: Term<'g>) -> bool {
        self.mode == Granularity::Words
            && matches!(term, Term::Hole(h) if match &self.grammar.hole(h).lexeme {
                Lexeme::Free => true,
                Lexeme::Seq(rule) => self.grammar.leading_literal(*rule).is_none(),
                _ => false,
            })
    }

    fn first_of_term(&self, term: Term<'g>) -> First<'g> {
        let mut first = First::default();
        match term {
            Term::Lit(text) => {
                first.lits.insert(text);
            }
            Term::Flag(flag) => {
                first.lits.insert(&self.grammar.flag(flag).spelling);
            }
            Term::Hole(h) => match &self.grammar.hole(h).lexeme {
                Lexeme::Int => first.digit = true,
                Lexeme::OneOf(words) => first.lits.extend(words.iter().map(String::as_str)),
                Lexeme::Free | Lexeme::Seq(_) => first.any = true,
            },
            Term::Quoted => first.quote = true,
            Term::Space => first.space = true,
            Term::BackRef(name) => {
                first.backrefs.insert(name);
            }
            Term::Text => first.any = true,
        }
        first
    }

    fn first_of(
        &self,
        syms: &[Sym<'g>],
        firsts: &[First<'g>],
        nullable: &[bool],
    ) -> (First<'g>, bool) {
        let mut out = First::default();
        for sym in syms {
            match *sym {
                Sym::T(term) => {
                    out.absorb(&self.first_of_term(term));
                    return (out, false);
                }
                Sym::Nt(nt) => {
                    out.absorb(&firsts[nt as usize]);
                    if !nullable[nt as usize] {
                        return (out, false);
                    }
                }
            }
        }
        (out, true)
    }

    fn compute_stops(&mut self) {
        let count = self.by_lhs.len();
        let (mut firsts, mut nullable) = (vec![First::default(); count], vec![false; count]);
        let mut changed = true;
        while changed {
            changed = false;
            for prod in &self.prods {
                let (first, null) = self.first_of(&prod.rhs, &firsts, &nullable);
                changed |= firsts[prod.lhs as usize].absorb(&first);
                if null && !nullable[prod.lhs as usize] {
                    nullable[prod.lhs as usize] = true;
                    changed = true;
                }
            }
        }
        let mut follows = vec![First::default(); count];
        changed = true;
        while changed {
            changed = false;
            for prod in &self.prods {
                for (i, sym) in prod.rhs.iter().enumerate() {
                    let Sym::Nt(nt) = *sym else { continue };
                    let (mut after, null) = self.first_of(&prod.rhs[i + 1..], &firsts, &nullable);
                    if null {
                        after.absorb(&follows[prod.lhs as usize].clone());
                    }
                    changed |= follows[nt as usize].absorb(&after);
                }
            }
        }
        for (p, prod) in self.prods.iter().enumerate() {
            for (i, sym) in prod.rhs.iter().enumerate() {
                let Sym::T(term) = *sym else { continue };
                if !self.is_free(term) {
                    continue;
                }
                let (mut after, null) = self.first_of(&prod.rhs[i + 1..], &firsts, &nullable);
                if null {
                    after.absorb(&follows[prod.lhs as usize]);
                }
                self.stops.insert((p as u32, i as u16), after);
            }
        }
    }
}

// --- The chart ---

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Bind {
    hole: HoleId,
    atom: u32,
    start: u32,
    end: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Item {
    prod: u32,
    dot: u16,
    origin: u32,
    /// How many bindings of `env` the item was predicted with (its parent's).
    inherited: u16,
    /// The cursor wildcard this derivation has consumed, if any.
    wild: Option<u32>,
    env: Vec<Bind>,
}

/// How an item of a set was first derived, by indices into the sets: enough to walk one
/// derivation back without making it part of what tells items apart.
#[derive(Debug, Clone, Copy)]
enum Link {
    /// Predicted by item `parent` of the same set, or the start.
    Predicted { parent: Option<u32> },
    /// Item `prev` of set `from` read a term ending here.
    Scanned { from: u32, prev: u32 },
    /// Item `parent` of the set where `child` began advanced over `child`, completed here.
    Completed { parent: u32, child: u32 },
    /// Item `prev` of set `from` read the cursor's token.
    Wild { from: u32, prev: u32 },
}

#[derive(Default)]
struct Set {
    items: Vec<Item>,
    /// How each of `items` was first derived.
    links: Vec<Link>,
    seen: HashSet<Item>,
    waiting: HashMap<u32, Vec<usize>>,
    /// Items completed in this set that also began here.
    done_here: Vec<usize>,
}

struct Chart<'g, 'i> {
    c: &'g Compiled<'g>,
    input: Input<'i>,
    cursor: Option<Cursor<'i>>,
    sets: Vec<Set>,
    items: usize,
    wilds: Vec<(usize, Expect, usize)>,
    wild_ids: HashMap<(usize, Expect, usize), u32>,
    /// When the parse gives up, as it does past [`MAX_ITEMS`].
    deadline: Option<Instant>,
}

/// How many items are added between two looks at the clock.
const CLOCK_EVERY: usize = 1024;

fn is_ident(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Whether a keyword-like literal (`select`) sits at identifier boundaries in `s`.
fn at_boundaries(s: &str, start: usize, end: usize, lit: &str) -> bool {
    let word_like =
        lit.chars().next().is_some_and(is_ident) && lit.chars().last().is_some_and(is_ident);
    !word_like
        || !(s[end..].chars().next().is_some_and(is_ident)
            || s[..start].chars().next_back().is_some_and(is_ident))
}

fn int_len(s: &str) -> usize {
    let sign = usize::from(s.starts_with('-'));
    let digits = s[sign..].bytes().take_while(u8::is_ascii_digit).count();
    if digits == 0 { 0 } else { sign + digits }
}

fn is_int(s: &str) -> bool {
    !s.is_empty() && int_len(s) == s.len()
}

/// Order readings most structured first: the one binding the most holes (`alice@example` as a
/// user and a host before it as one host).
fn rank(readings: &mut [Reading]) {
    readings.sort_by_key(|r| std::cmp::Reverse(r.bindings.len()));
}

impl<'g, 'i> Chart<'g, 'i> {
    fn new(
        c: &'g Compiled<'g>,
        input: Input<'i>,
        cursor: Option<Cursor<'i>>,
        deadline: Option<Instant>,
    ) -> Self {
        let len = match input {
            Input::Chars(s) => s.len(),
            Input::Words(w) => w.len(),
        };
        let mut sets = Vec::with_capacity(len + 1);
        sets.resize_with(len + 1, Set::default);
        Self {
            c,
            input,
            cursor,
            sets,
            items: 0,
            wilds: Vec::new(),
            wild_ids: HashMap::new(),
            deadline,
        }
    }

    fn len(&self) -> usize {
        self.sets.len() - 1
    }

    fn add(&mut self, at: usize, item: Item, link: Link) -> Result<(), Overflow> {
        let set = &mut self.sets[at];
        if set.seen.insert(item.clone()) {
            set.items.push(item);
            set.links.push(link);
            self.items += 1;
            if self.items > MAX_ITEMS {
                return Err(Overflow);
            }
            if self.items.is_multiple_of(CLOCK_EVERY)
                && self.deadline.is_some_and(|at| Instant::now() >= at)
            {
                return Err(Overflow);
            }
        }
        Ok(())
    }

    fn run(&mut self) -> Result<(), Overflow> {
        for &p in &self.c.by_lhs[self.c.start as usize] {
            self.add(
                0,
                Item {
                    prod: p,
                    dot: 0,
                    origin: 0,
                    inherited: 0,
                    wild: None,
                    env: Vec::new(),
                },
                Link::Predicted { parent: None },
            )?;
        }
        for i in 0..=self.len() {
            // Free text is scanned once the set is whole, to know what structure starts here.
            let mut free = Vec::new();
            let mut k = 0;
            while k < self.sets[i].items.len() {
                let item = self.sets[i].items[k].clone();
                let prod = &self.c.prods[item.prod as usize];
                match prod.rhs.get(item.dot as usize).copied() {
                    None => self.complete(i, k, &item)?,
                    Some(Sym::Nt(nt)) => self.predict(i, k, &item, nt)?,
                    Some(Sym::T(term)) if self.c.is_free(term) || self.c.is_free_word(term) => {
                        free.push((k, item.clone(), term));
                    }
                    Some(Sym::T(term)) => {
                        self.scan(i, k, &item, term)?;
                        self.inject(i, k, &item, term)?;
                    }
                }
                k += 1;
            }
            for (k, item, term) in free {
                self.scan(i, k, &item, term)?;
                self.inject(i, k, &item, term)?;
            }
        }
        Ok(())
    }

    fn advanced(item: &Item, wild: Option<u32>, env: Vec<Bind>) -> Item {
        Item {
            prod: item.prod,
            dot: item.dot + 1,
            origin: item.origin,
            inherited: item.inherited,
            wild,
            env,
        }
    }

    fn combine(&self, parent: &Item, child: &Item, at: usize) -> Option<Item> {
        let inherited = usize::from(child.inherited);
        if child.env.get(..inherited) != Some(&parent.env[..]) {
            return None;
        }
        let wild = match (parent.wild, child.wild) {
            (Some(a), Some(b)) if a != b => return None,
            (a, b) => a.or(b),
        };
        let mut env = child.env.clone();
        if let Some(hole) = self.c.prods[child.prod as usize].capture
            && child.wild.is_none()
            && (child.origin as usize) < at
        {
            env.push(Bind {
                hole,
                atom: 0,
                start: child.origin,
                end: at as u32,
            });
        }
        Some(Self::advanced(parent, wild, env))
    }

    fn complete(&mut self, at: usize, k: usize, item: &Item) -> Result<(), Overflow> {
        let lhs = self.c.prods[item.prod as usize].lhs;
        let origin = item.origin as usize;
        if origin == at {
            self.sets[at].done_here.push(k);
        }
        let parents = self.sets[origin]
            .waiting
            .get(&lhs)
            .cloned()
            .unwrap_or_default();
        for p in parents {
            let parent = self.sets[origin].items[p].clone();
            if let Some(next) = self.combine(&parent, item, at) {
                let link = Link::Completed {
                    parent: p as u32,
                    child: k as u32,
                };
                self.add(at, next, link)?;
            }
        }
        Ok(())
    }

    fn predict(&mut self, at: usize, k: usize, item: &Item, nt: u32) -> Result<(), Overflow> {
        self.sets[at].waiting.entry(nt).or_default().push(k);
        for &p in &self.c.by_lhs[nt as usize] {
            self.add(
                at,
                Item {
                    prod: p,
                    dot: 0,
                    origin: at as u32,
                    inherited: item.env.len() as u16,
                    // A derivation reads the cursor's token once: what it predicts after doing so
                    // carries that on, and reads no other.
                    wild: item.wild,
                    env: item.env.clone(),
                },
                Link::Predicted {
                    parent: Some(k as u32),
                },
            )?;
        }
        let done: Vec<usize> = (self.sets[at].done_here.iter().copied())
            .filter(|&d| self.c.prods[self.sets[at].items[d].prod as usize].lhs == nt)
            .collect();
        for d in done {
            let child = self.sets[at].items[d].clone();
            if let Some(next) = self.combine(item, &child, at) {
                let link = Link::Completed {
                    parent: k as u32,
                    child: d as u32,
                };
                self.add(at, next, link)?;
            }
        }
        Ok(())
    }

    fn bound<'e>(&self, env: &'e [Bind], name: &str) -> Option<&'e Bind> {
        let grammar = self.c.grammar;
        (env.iter().rev()).find(|b| grammar.hole(b.hole).name.as_deref() == Some(name))
    }

    fn text_of(&self, bind: &Bind) -> Option<&'i str> {
        let range = bind.start as usize..bind.end as usize;
        match self.input {
            Input::Chars(s) => s.get(range),
            Input::Words(words) => words.get(bind.atom as usize).copied().flatten()?.get(range),
        }
    }

    /// The literals that may follow, with what back-referenced holes matched in `env`; `None`
    /// when anything may (an unbound back-reference).
    fn stop_lits<'s>(&'s self, stop: &'s First<'g>, env: &[Bind]) -> Option<Vec<&'s str>> {
        let mut lits: Vec<&str> = stop.lits.iter().copied().collect();
        for name in &stop.backrefs {
            lits.push(self.bound(env, name).and_then(|b| self.text_of(b))?);
        }
        Some(lits)
    }

    fn may_end(&self, at: usize, stop: &First<'g>, env: &[Bind]) -> bool {
        let Some(lits) = self.stop_lits(stop, env) else {
            return true;
        };
        if at == self.len() || stop.any {
            return true;
        }
        match self.input {
            Input::Chars(s) => {
                let rest = &s[at..];
                let typed = (self.cursor)
                    .filter(|c| at <= c.at)
                    .and_then(|c| s.get(at..c.at));
                lits.iter()
                    .any(|lit| rest.starts_with(lit) || typed.is_some_and(|t| lit.starts_with(t)))
                    || (stop.digit && rest.starts_with(|c: char| c.is_ascii_digit() || c == '-'))
                    || (stop.quote && rest.starts_with(['"', '\'']))
                    || (stop.space && rest.starts_with(char::is_whitespace))
            }
            Input::Words(words) => match words[at] {
                None => true,
                Some(word) => lits.contains(&word) || (stop.digit && is_int(word)) || stop.quote,
            },
        }
    }

    /// Whether some item of the set at `at` reads a literal or flag that the input there begins
    /// with: free text does not begin where structure does (`#{` opens an expression).
    fn structure_at(&self, at: usize) -> bool {
        self.structure(at).any(|lit| match self.input {
            Input::Chars(s) => {
                s[at..].starts_with(lit) && at_boundaries(s, at, at + lit.len(), lit)
            }
            Input::Words(words) => words.get(at).copied().flatten() == Some(lit),
        })
    }

    /// Whether the word typed at the cursor in set `at` is written toward structure: a prefix
    /// of a literal or flag that may come there (`-mov` of `-movflags`), or begins with the
    /// literal a glued word begins with (`-c:` of `-c:<stream>`).
    fn toward_structure(&self, at: usize, typed: &str) -> bool {
        let words = matches!(self.input, Input::Words(_));
        let grammar = self.c.grammar;
        let glued = self.sets[at].items.iter().any(|item| {
            match self.c.prods[item.prod as usize].rhs.get(item.dot as usize) {
                Some(Sym::T(Term::Hole(hole))) => match &grammar.hole(*hole).lexeme {
                    Lexeme::Seq(rule) => (grammar.leading_literal(*rule))
                        .is_some_and(|lit| typed.starts_with(lit) || lit.starts_with(typed)),
                    _ => false,
                },
                _ => false,
            }
        });
        words
            && !typed.is_empty()
            && (glued || self.structure(at).any(|lit| lit.starts_with(typed)))
    }

    /// The literals and flag spellings the items of set `at` expect next.
    fn structure(&self, at: usize) -> impl Iterator<Item = &'g str> + '_ {
        let grammar = self.c.grammar;
        self.sets[at].items.iter().filter_map(move |item| {
            match self.c.prods[item.prod as usize].rhs.get(item.dot as usize) {
                Some(Sym::T(Term::Lit(lit))) => Some(*lit),
                Some(Sym::T(Term::Flag(flag))) => Some(grammar.flag(*flag).spelling.as_str()),
                _ => None,
            }
        })
    }

    /// Where `term` may end when it begins at `at`, with the bindings it adds.
    fn matches(&self, at: usize, item: &Item, term: Term<'g>) -> Vec<(usize, Vec<Bind>)> {
        let grammar = self.c.grammar;
        let stop = || &self.c.stops[&(item.prod, item.dot)];
        let bind = |hole: HoleId, atom: usize, start: usize, end: usize| -> Vec<Bind> {
            (grammar.hole(hole).binds().then_some(()).iter())
                .map(|_| Bind {
                    hole,
                    atom: atom as u32,
                    start: start as u32,
                    end: end as u32,
                })
                .collect()
        };
        match self.input {
            Input::Chars(s) => {
                let rest = &s[at..];
                let literal = |lit: &str| -> Vec<(usize, Vec<Bind>)> {
                    let end = at + lit.len();
                    (rest.starts_with(lit) && at_boundaries(s, at, end, lit))
                        .then(|| (end, Vec::new()))
                        .into_iter()
                        .collect()
                };
                // Up to the next literal that may follow, holding none of them; and not where
                // structure begins (`#{` of `[(text | "#{" expr "}")*]`).
                let free = || -> Vec<usize> {
                    if self.structure_at(at) {
                        return Vec::new();
                    }
                    let lits = self.stop_lits(stop(), &item.env).unwrap_or_default();
                    let mut ends = Vec::new();
                    let boundaries = rest.char_indices().skip(1).map(|(i, _)| at + i);
                    for end in boundaries.chain((!rest.is_empty()).then_some(s.len())) {
                        if self.may_end(end, stop(), &item.env) {
                            ends.push(end);
                        }
                        if lits.iter().any(|lit| s[end..].starts_with(lit)) {
                            break;
                        }
                    }
                    ends
                };
                match term {
                    Term::Lit(lit) => literal(lit),
                    Term::Flag(flag) => literal(&grammar.flag(flag).spelling),
                    Term::BackRef(name) => {
                        match self.bound(&item.env, name).and_then(|b| self.text_of(b)) {
                            Some(text) if !text.is_empty() && rest.starts_with(text) => {
                                vec![(at + text.len(), Vec::new())]
                            }
                            _ => Vec::new(),
                        }
                    }
                    Term::Space => {
                        let len = rest.len() - rest.trim_start().len();
                        (len > 0)
                            .then(|| (at + len, Vec::new()))
                            .into_iter()
                            .collect()
                    }
                    Term::Quoted => (unescape_string(rest).into_iter())
                        .map(|(_, len)| (at + len, Vec::new()))
                        .collect(),
                    Term::Text => free().into_iter().map(|end| (end, Vec::new())).collect(),
                    Term::Hole(hole) => match &grammar.hole(hole).lexeme {
                        Lexeme::Free => (free().into_iter())
                            .map(|end| (end, bind(hole, 0, at, end)))
                            .collect(),
                        Lexeme::Int => match int_len(rest) {
                            0 => Vec::new(),
                            len => vec![(at + len, bind(hole, 0, at, at + len))],
                        },
                        Lexeme::OneOf(words) => (words.iter())
                            .filter(|w| !w.is_empty() && rest.starts_with(w.as_str()))
                            .map(|w| (at + w.len(), bind(hole, 0, at, at + w.len())))
                            .collect(),
                        // Lowered to the rule it reads.
                        Lexeme::Seq(_) => Vec::new(),
                    },
                }
            }
            Input::Words(words) => {
                let word = words[at];
                let whole = |hole| bind(hole, at, 0, word.map_or(0, str::len));
                let one = |ok: bool| -> Vec<(usize, Vec<Bind>)> {
                    ok.then(|| (at + 1, Vec::new())).into_iter().collect()
                };
                match term {
                    Term::Lit(lit) => one(word.is_none_or(|w| w == lit)),
                    Term::Flag(flag) => one(word.is_none_or(|w| w == grammar.flag(flag).spelling)),
                    Term::BackRef(name) => {
                        let text = self.bound(&item.env, name).and_then(|b| self.text_of(b));
                        one(text.is_some_and(|t| word.is_none_or(|w| w == t)))
                    }
                    Term::Space => Vec::new(),
                    Term::Quoted => one(true),
                    Term::Text => {
                        if self.structure_at(at) {
                            return Vec::new();
                        }
                        let lits = self.stop_lits(stop(), &item.env).unwrap_or_default();
                        let mut ends = Vec::new();
                        for end in at + 1..=words.len() {
                            if self.may_end(end, stop(), &item.env) {
                                ends.push((end, Vec::new()));
                            }
                            let next = words.get(end).copied().flatten();
                            if next.is_some_and(|w| lits.contains(&w)) {
                                break;
                            }
                        }
                        ends
                    }
                    Term::Hole(hole) => match (&grammar.hole(hole).lexeme, word) {
                        // A word that is structure here (`-type` of `find [...start: path,
                        // ...expr: find-expr]`) is no free word.
                        (Lexeme::Free, Some(_)) if self.structure_at(at) => Vec::new(),
                        (Lexeme::Seq(_), Some(_))
                            if self.c.is_free_word(term) && self.structure_at(at) =>
                        {
                            Vec::new()
                        }
                        (_, None) | (Lexeme::Free, _) => vec![(at + 1, whole(hole))],
                        (Lexeme::Int, Some(w)) if is_int(w) => vec![(at + 1, whole(hole))],
                        (Lexeme::OneOf(ws), Some(w)) if ws.iter().any(|x| x == w) => {
                            vec![(at + 1, whole(hole))]
                        }
                        (Lexeme::Seq(rule), Some(w)) => {
                            let Ok(inner) = grammar.parse(*rule, Input::Chars(w), None) else {
                                return Vec::new();
                            };
                            (inner.readings.into_iter())
                                .map(|reading| {
                                    let mut binds: Vec<Bind> = (reading.bindings.into_iter())
                                        .map(|b| Bind {
                                            hole: b.hole,
                                            atom: at as u32,
                                            start: b.range.start as u32,
                                            end: b.range.end as u32,
                                        })
                                        .collect();
                                    binds.extend(whole(hole));
                                    (at + 1, binds)
                                })
                                .collect()
                        }
                        _ => Vec::new(),
                    },
                }
            }
        }
    }

    fn scan(&mut self, at: usize, k: usize, item: &Item, term: Term<'g>) -> Result<(), Overflow> {
        if at == self.len() {
            return Ok(());
        }
        for (end, binds) in self.matches(at, item, term) {
            let mut env = item.env.clone();
            env.extend(binds);
            let link = Link::Scanned {
                from: at as u32,
                prev: k as u32,
            };
            self.add(end, Self::advanced(item, item.wild, env), link)?;
        }
        Ok(())
    }

    /// What is typed from `at` to the cursor, if the cursor's token may begin at `at`.
    fn typed(&self, at: usize) -> Option<&'i str> {
        let cursor = self.cursor?;
        match self.input {
            Input::Chars(s) => s.get(at..cursor.at.max(at)).filter(|_| at <= cursor.at),
            Input::Words(words) => (at == cursor.at).then(|| {
                let word = words[at].unwrap_or("");
                &word[..word.floor_char_boundary(cursor.offset)]
            }),
        }
    }

    /// Where the token at the cursor may end, if `item` reads it as `term`: at the cursor, past
    /// the identifier it is in, and for free text at the next literal that may follow it
    /// (`a@prod⌶-01.example.com:22` reads the host to `:`).
    fn wild_ends(&self, item: &Item, term: Term<'g>) -> Vec<usize> {
        let Some(cursor) = self.cursor else {
            return Vec::new();
        };
        match self.input {
            Input::Chars(s) => {
                let at = s.floor_char_boundary(cursor.at.min(s.len()));
                let after = &s[at..];
                let run = after.find(|c: char| !is_ident(c)).unwrap_or(after.len());
                let mut ends = vec![at, at + run];
                if self.c.is_free(term)
                    && let Some(lits) =
                        self.stop_lits(&self.c.stops[&(item.prod, item.dot)], &item.env)
                {
                    let next = (after.char_indices().map(|(i, _)| i))
                        .find(|&i| lits.iter().any(|lit| after[i..].starts_with(lit)));
                    ends.push(at + next.unwrap_or(after.len()));
                }
                ends.sort_unstable();
                ends.dedup();
                ends
            }
            Input::Words(_) => vec![cursor.at + 1],
        }
    }

    fn expect(&self, item: &Item, term: Term<'g>, typed: &str) -> Option<Expect> {
        let fits = self.cursor?.fits;
        let grammar = self.c.grammar;
        match term {
            Term::Lit(lit) => fits(typed, lit).then(|| Expect::Literal(lit.to_owned())),
            Term::Flag(flag) => {
                fits(typed, &grammar.flag(flag).spelling).then_some(Expect::Flag(flag))
            }
            Term::BackRef(name) => {
                let text = self.text_of(self.bound(&item.env, name)?)?;
                fits(typed, text).then(|| Expect::Literal(text.to_owned()))
            }
            Term::Hole(hole) => {
                let admits = match &grammar.hole(hole).lexeme {
                    Lexeme::Int => typed.is_empty() || typed == "-" || is_int(typed),
                    Lexeme::OneOf(words) => words.iter().any(|w| fits(typed, w)),
                    // Free text holds no literal that may follow it (`alice@ex` is no user).
                    Lexeme::Free if self.c.mode == Granularity::Chars => {
                        let stop = &self.c.stops[&(item.prod, item.dot)];
                        let lits = self.stop_lits(stop, &item.env).unwrap_or_default();
                        !(typed.char_indices().skip(1))
                            .any(|(i, _)| lits.iter().any(|lit| typed[i..].starts_with(lit)))
                    }
                    Lexeme::Free | Lexeme::Seq(_) => true,
                };
                admits.then_some(Expect::Hole(hole))
            }
            Term::Space | Term::Text | Term::Quoted => None,
        }
    }

    /// Read the token at the cursor as a wildcard for `term`, if what is typed allows it.
    fn inject(&mut self, at: usize, k: usize, item: &Item, term: Term<'g>) -> Result<(), Overflow> {
        if item.wild.is_some() {
            return Ok(());
        }
        let Some(typed) = self.typed(at) else {
            return Ok(());
        };
        // A word typed toward structure (`-mov` of `-movflags`) is not free text too.
        if self.c.is_free_word(term) && self.toward_structure(at, typed) {
            return Ok(());
        }
        let Some(expect) = self.expect(item, term, typed) else {
            return Ok(());
        };
        for end in self.wild_ends(item, term) {
            let key = (at, expect.clone(), end);
            let id = match self.wild_ids.get(&key) {
                Some(&id) => id,
                None => {
                    let id = self.wilds.len() as u32;
                    self.wilds.push(key.clone());
                    self.wild_ids.insert(key, id);
                    id
                }
            };
            let link = Link::Wild {
                from: at as u32,
                prev: k as u32,
            };
            self.add(end, Self::advanced(item, Some(id), item.env.clone()), link)?;
        }
        Ok(())
    }

    fn reading(&self, env: &[Bind]) -> Reading {
        Reading {
            bindings: (env.iter())
                .map(|b| Binding {
                    hole: b.hole,
                    atom: b.atom as usize,
                    range: b.start as usize..b.end as usize,
                })
                .collect(),
        }
    }

    /// One derivation the chart holds: of the whole input, by the complete reading binding the
    /// most holes; failing that, of the longest prefix any item reads, with what the items
    /// that predicted it read before.
    fn derivation(&self) -> Derivation {
        let len = self.len();
        let is_whole = |item: &Item| {
            let prod = &self.c.prods[item.prod as usize];
            prod.lhs == self.c.start
                && item.origin == 0
                && item.wild.is_none()
                && usize::from(item.dot) == prod.rhs.len()
        };
        let whole = (self.sets[len].items.iter().enumerate())
            .filter(|(_, item)| is_whole(item))
            .max_by_key(|(k, item)| (item.env.len(), std::cmp::Reverse(*k)));
        let (end, k, complete) = match whole {
            Some((k, _)) => (len, k, true),
            None => {
                // The longest prefix, by an item that has read something up to it.
                let Some((end, k)) = (0..=len).rev().find_map(|at| {
                    let set = &self.sets[at];
                    (set.items.iter().enumerate())
                        .filter(|(_, item)| item.dot > 0 && item.wild.is_none())
                        .max_by_key(|(k, item)| (item.env.len(), std::cmp::Reverse(*k)))
                        .map(|(k, _)| (at, k))
                }) else {
                    return Derivation::default();
                };
                (end, k, false)
            }
        };

        // Walk back from the item: each chain of links is one production's instance, whose
        // literals may pair as brackets.
        let mut pieces: Vec<(Piece, u32, Option<&'g str>)> = Vec::new();
        let mut chains = vec![(end, k, true)];
        let mut instance = 0u32;
        while let Some((mut set, mut k, spine)) = chains.pop() {
            instance += 1;
            loop {
                let item = &self.sets[set].items[k];
                match self.sets[set].links[k] {
                    Link::Scanned { from, prev } => {
                        let (from, prev) = (from as usize, prev as usize);
                        let rhs = &self.c.prods[item.prod as usize].rhs;
                        if let Some(Sym::T(term)) = rhs.get(usize::from(item.dot) - 1) {
                            let (read, literal) = match *term {
                                Term::Lit(text) => (Read::Literal, Some(text)),
                                Term::Flag(flag) => (Read::Flag(flag), None),
                                Term::Hole(hole) => (Read::Hole(hole), None),
                                Term::BackRef(_) => (Read::BackRef, None),
                                Term::Space => (Read::Space, None),
                                Term::Text => (Read::Text, None),
                                Term::Quoted => (Read::Quoted, None),
                            };
                            let piece = Piece {
                                range: from..set,
                                read,
                            };
                            pieces.push((piece, instance, literal));
                        }
                        (set, k) = (from, prev);
                    }
                    Link::Completed { parent, child } => {
                        chains.push((set, child as usize, false));
                        let origin = self.sets[set].items[child as usize].origin as usize;
                        (set, k) = (origin, parent as usize);
                    }
                    Link::Wild { from, prev } => (set, k) = (from as usize, prev as usize),
                    // Past the start of the whole input's derivation, the items that predicted
                    // a prefix's item read what came before it.
                    Link::Predicted {
                        parent: Some(parent),
                    } if spine && !complete => {
                        instance += 1;
                        k = parent as usize;
                    }
                    Link::Predicted { .. } => break,
                }
            }
        }
        pieces.sort_by_key(|(piece, _, _)| piece.range.start);

        // A literal closing a bracket pairs with the last one its instance left open.
        let mut brackets = Vec::new();
        let mut open: HashMap<u32, Vec<(usize, u8)>> = HashMap::new();
        for (i, (_, instance, literal)) in pieces.iter().enumerate() {
            let Some(literal) = literal else { continue };
            let bytes = literal.as_bytes();
            let stack = open.entry(*instance).or_default();
            if let Some(at) = closing_bracket(literal) {
                if let Some(&(opened, kind)) = stack.last()
                    && closer_of(kind) == bytes[at]
                {
                    stack.pop();
                    brackets.push((opened, i));
                }
            } else if let Some(at) = opening_bracket(literal) {
                stack.push((i, bytes[at]));
            }
        }
        brackets.sort_unstable();
        Derivation {
            pieces: pieces.into_iter().map(|(piece, _, _)| piece).collect(),
            brackets,
            complete,
        }
    }

    fn finish(self) -> Result<Parse, Overflow> {
        let last = &self.sets[self.len()];
        let mut parse = Parse {
            viable: last.items.iter().any(|item| item.wild.is_none()),
            ..Parse::default()
        };
        let mut readings = HashSet::new();
        let mut by_wild: HashMap<u32, Vec<&Item>> = HashMap::new();
        for item in &last.items {
            match item.wild {
                Some(id) => by_wild.entry(id).or_default().push(item),
                None => {
                    let prod = &self.c.prods[item.prod as usize];
                    if prod.lhs == self.c.start
                        && item.origin == 0
                        && usize::from(item.dot) == prod.rhs.len()
                    {
                        parse.complete = true;
                        if readings.len() < MAX_READINGS && readings.insert(&item.env) {
                            parse.readings.push(self.reading(&item.env));
                        }
                    }
                }
            }
        }
        rank(&mut parse.readings);
        // One candidate per thing expected where it begins, replacing up to its nearest end.
        let mut found: Vec<(usize, Expect, usize, Vec<Reading>)> = Vec::new();
        let mut ids: Vec<u32> = by_wild.keys().copied().collect();
        ids.sort_unstable();
        for id in ids {
            let (start, expect, end) = &self.wilds[id as usize];
            let mut seen = HashSet::new();
            let mut readings: Vec<Reading> = (by_wild[&id].iter())
                .filter(|item| seen.insert(&item.env))
                .take(MAX_READINGS)
                .map(|item| self.reading(&item.env))
                .collect();
            rank(&mut readings);
            match found
                .iter_mut()
                .find(|(s, e, _, _)| s == start && e == expect)
            {
                Some(entry) if *end < entry.2 => {
                    entry.2 = *end;
                    entry.3 = readings;
                }
                Some(_) => {}
                None => found.push((*start, expect.clone(), *end, readings)),
            }
        }
        for (start, expect, end, readings) in found {
            let (atom, replace) = match (self.input, self.cursor) {
                (Input::Words(words), Some(cursor)) => {
                    (cursor.at, 0..words[cursor.at].map_or(0, str::len))
                }
                _ => (0, start..end),
            };
            let nested = match (&expect, self.input, self.cursor) {
                (Expect::Hole(hole), Input::Words(words), Some(cursor)) => {
                    match self.c.grammar.hole(*hole).lexeme {
                        Lexeme::Seq(rule) => {
                            let word = words[cursor.at].unwrap_or("");
                            let inner = Cursor {
                                at: word.floor_char_boundary(cursor.offset),
                                ..cursor
                            };
                            Some(Box::new(self.c.grammar.parse(
                                rule,
                                Input::Chars(word),
                                Some(inner),
                            )?))
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            parse.candidates.push(Candidate {
                expect,
                atom,
                replace,
                readings,
                nested,
            });
        }
        Ok(parse)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prefix(typed: &str, candidate: &str) -> bool {
        candidate.starts_with(typed)
    }

    /// Parse `text` with the cursor at `⌶` (or no cursor).
    fn chars(g: &SeqGrammar, root: SeqId, text: &str) -> Parse {
        match text.split_once('⌶') {
            Some((before, after)) => {
                let line = format!("{before}{after}");
                let cursor = Cursor {
                    at: before.len(),
                    offset: 0,
                    fits: &prefix,
                };
                g.parse(root, Input::Chars(&line), Some(cursor))
                    .expect("parse")
            }
            None => g.parse(root, Input::Chars(text), None).expect("parse"),
        }
    }

    fn words(g: &SeqGrammar, root: SeqId, line: &[&str]) -> Parse {
        let at = line.iter().position(|w| w.contains('⌶'));
        let cleaned: Vec<String> = line.iter().map(|w| w.replace('⌶', "")).collect();
        let input: Vec<Option<&str>> = cleaned.iter().map(|w| Some(w.as_str())).collect();
        let cursor = at.map(|at| Cursor {
            at,
            offset: line[at].find('⌶').unwrap_or(0),
            fits: &prefix,
        });
        g.parse(root, Input::Words(&input), cursor).expect("parse")
    }

    /// What is offered at the cursor, as `name@start..end` for holes and the text for literals.
    fn offered(g: &SeqGrammar, parse: &Parse) -> Vec<String> {
        let mut out: Vec<String> = (parse.candidates.iter())
            .map(|c| match &c.expect {
                Expect::Literal(text) => format!("{text:?}@{}..{}", c.replace.start, c.replace.end),
                Expect::Flag(flag) => g.flag(*flag).spelling.clone(),
                Expect::Hole(hole) => format!(
                    "{}@{}..{}",
                    g.hole(*hole).name.as_deref().unwrap_or("_"),
                    c.replace.start,
                    c.replace.end
                ),
            })
            .collect();
        out.sort();
        out
    }

    /// The values a reading binds, as `name=value`.
    fn bound(g: &SeqGrammar, reading: &Reading, text: &[&str]) -> Vec<String> {
        (reading.bindings.iter())
            .map(|b| {
                let name = g.hole(b.hole).name.as_deref().unwrap_or("_");
                format!("{name}={}", &text[b.atom][b.range.clone()])
            })
            .collect()
    }

    fn ssh_target() -> (SeqGrammar, SeqId) {
        let mut g = SeqGrammar::default();
        let user = g.add_hole(Hole::new(Some("user"), Lexeme::Free));
        let host = g.add_hole(Hole::new(Some("host"), Lexeme::Free));
        let port = g.add_hole(Hole::new(Some("port"), Lexeme::Int));
        let id = g.declare("ssh-target");
        g.define(
            id,
            SeqAtom::Group(vec![
                SeqAtom::opt(SeqAtom::Group(vec![SeqAtom::Hole(user), SeqAtom::lit("@")])),
                SeqAtom::Hole(host),
                SeqAtom::opt(SeqAtom::Group(vec![SeqAtom::lit(":"), SeqAtom::Hole(port)])),
            ]),
        );
        g.check().expect("valid");
        (g, id)
    }

    #[test]
    fn ssh_target_binds_and_offers_by_position() {
        let (g, id) = ssh_target();
        let whole = chars(&g, id, "alice@example:22");
        assert!(whole.complete);
        // `alice@example` is also a host by the grammar alone; the most structured reading leads.
        // A user holds no `@`, so `alice@ex` is offered as a host only.
        assert_eq!(whole.readings.len(), 2);
        assert_eq!(
            bound(&g, &whole.readings[0], &["alice@example:22"]),
            ["user=alice", "host=example", "port=22"]
        );
        assert_eq!(
            bound(&g, &whole.readings[1], &["alice@example:22"]),
            ["host=alice@example", "port=22"]
        );
        assert_eq!(
            offered(&g, &chars(&g, id, "alice@ex⌶")),
            ["\":\"@8..8", "host@0..8", "host@6..8"]
        );
        // A user or a host, either could be typed first.
        assert_eq!(
            offered(&g, &chars(&g, id, "al⌶")),
            ["\":\"@2..2", "\"@\"@2..2", "host@0..2", "user@0..2",]
        );
    }

    /// The token at the cursor ends where the rest of the word can follow it, and the values
    /// right of the cursor still bind.
    #[test]
    fn values_right_of_the_cursor_still_bind() {
        let (g, id) = ssh_target();
        let parse = chars(&g, id, "al⌶ice@example:22");
        let user = (parse.candidates.iter())
            .find(|c| matches!(c.expect, Expect::Hole(h) if g.hole(h).name.as_deref() == Some("user")))
            .expect("user offered");
        assert_eq!(user.replace, 0..5);
        assert_eq!(
            bound(&g, &user.readings[0], &["alice@example:22"]),
            ["host=example", "port=22"]
        );
        // A host ends at the next literal that may follow it, past `-`, `.` and `@`.
        assert_eq!(
            (offered(&g, &parse).into_iter())
                .filter(|o| o.starts_with("host"))
                .collect::<Vec<_>>(),
            ["host@0..13"]
        );
    }

    fn tmux() -> (SeqGrammar, SeqId) {
        let mut g = SeqGrammar::default();
        let var = g.add_hole(Hole::new(Some("variable"), Lexeme::Free));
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
                SeqAtom::Hole(var),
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
        g.check().expect("valid");
        (g, format)
    }

    #[test]
    fn recursive_tmux_formats_parse_and_complete_inside_nesting() {
        let (g, id) = tmux();
        let text = "#{?#{==:#{pane_current_command},vim},a,b} x";
        let whole = chars(&g, id, text);
        assert!(whole.complete);
        // The condition is structure, never free text: one reading, binding both operands.
        assert_eq!(whole.readings.len(), 1);
        assert_eq!(
            bound(&g, &whole.readings[0], &[text]),
            ["variable=pane_current_command", "variable=vim"]
        );
        let at = chars(&g, id, "#{?#{==:#{pane_cur⌶");
        assert!(offered(&g, &at).contains(&"variable@10..18".to_owned()));
        // Text right of the cursor that closes the nesting is followed.
        let inside = chars(&g, id, "#{?#{==:#{pa⌶ne_current_command},vim},a,b}");
        let var = (inside.candidates.iter())
            .find(|c| c.expect == Expect::Hole(HoleId(0)) && c.replace.start == 10)
            .expect("variable offered");
        assert_eq!(var.replace, 10..30);
        // Plain text with commas at the top level is still a format.
        assert!(chars(&g, id, "hello, world").complete);
    }

    fn find_expr() -> (SeqGrammar, SeqId) {
        let mut g = SeqGrammar::default();
        let glob = g.add_hole(Hole::new(Some("name"), Lexeme::Free));
        let kind = g.add_hole(Hole::new(
            Some("type"),
            Lexeme::OneOf(vec!["f".into(), "d".into(), "l".into()]),
        ));
        let name = g.add_flag(SeqFlag {
            spelling: "-name".into(),
            value: Some(glob),
            description: None,
        });
        let ty = g.add_flag(SeqFlag {
            spelling: "-type".into(),
            value: Some(kind),
            description: None,
        });
        let print = g.add_flag(SeqFlag {
            spelling: "-print".into(),
            value: None,
            description: None,
        });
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
                SeqAtom::Flag(name),
                SeqAtom::Flag(ty),
                SeqAtom::Flag(print),
            ]),
        );
        g.check().expect("valid");
        (g, expr)
    }

    /// Each piece of a derivation of `input` as `text:what`, and its brackets as `(open close)`.
    fn derived(g: &SeqGrammar, root: SeqId, input: Input<'_>) -> (Vec<String>, Vec<String>) {
        let derivation = g.derive(root, input, None).expect("derive");
        let text = |range: &Range<usize>| match input {
            Input::Chars(s) => s[range.clone()].to_owned(),
            Input::Words(w) => (w[range.clone()].iter().flatten().copied())
                .collect::<Vec<_>>()
                .join(" "),
        };
        let pieces = (derivation.pieces.iter())
            .map(|p| {
                let what = match p.read {
                    Read::Literal => "lit".to_owned(),
                    Read::Flag(f) => format!("flag{}", g.flag(f).spelling),
                    Read::Hole(h) => g.hole(h).name.clone().unwrap_or_else(|| "_".into()),
                    other => format!("{other:?}").to_lowercase(),
                };
                format!("{}:{what}", text(&p.range))
            })
            .collect();
        let brackets = (derivation.brackets.iter())
            .map(|&(open, close)| {
                let (open, close) = (&derivation.pieces[open], &derivation.pieces[close]);
                format!(
                    "{}@{} {}@{}",
                    text(&open.range),
                    open.range.start,
                    text(&close.range),
                    close.range.start
                )
            })
            .collect();
        (pieces, brackets)
    }

    /// A derivation reads every piece of the input by what reads it, the most structured
    /// reading first, and pairs the brackets one rule writes.
    #[test]
    fn derivations_tag_each_piece_and_pair_brackets() {
        let (g, id) = ssh_target();
        let (pieces, _) = derived(&g, id, Input::Chars("bob@host:22"));
        assert_eq!(
            pieces,
            ["bob:user", "@:lit", "host:host", "::lit", "22:port"]
        );

        let (g, id) = tmux();
        let text = "#{?#{==:#{pane_current_command},vim},a,b}";
        let (pieces, brackets) = derived(&g, id, Input::Chars(text));
        assert_eq!(
            pieces,
            [
                "#{:lit",
                "?:lit",
                "#{:lit",
                "==:lit",
                "::lit",
                "#{:lit",
                "pane_current_command:variable",
                "}:lit",
                ",:lit",
                "vim:variable",
                "}:lit",
                ",:lit",
                "a:text",
                ",:lit",
                "b:text",
                "}:lit",
            ]
        );
        assert_eq!(brackets, ["#{@0 }@40", "#{@3 }@35", "#{@8 }@30"]);

        let (g, id) = find_expr();
        let line = ["(", "!", "-name", "*.tmp", "-o", "-type", "f", ")"];
        let words: Vec<Option<&str>> = line.iter().map(|w| Some(*w)).collect();
        let (pieces, brackets) = derived(&g, id, Input::Words(&words));
        assert_eq!(
            pieces,
            [
                "(:lit",
                "!:lit",
                "-name:flag-name",
                "*.tmp:name",
                "-o:lit",
                "-type:flag-type",
                "f:type",
                "):lit"
            ]
        );
        assert_eq!(brackets, ["(@0 )@7"]);
    }

    /// Input that is no sentence yet derives as far as it reads; an unclosed bracket pairs
    /// with nothing.
    #[test]
    fn unfinished_input_derives_its_longest_prefix() {
        let (g, id) = tmux();
        let derivation = g
            .derive(id, Input::Chars("#{?#{==:#{pane_cur"), None)
            .expect("derive");
        assert!(!derivation.complete);
        assert!(derivation.brackets.is_empty());
        let (pieces, _) = derived(&g, id, Input::Chars("#{?#{==:#{pane_cur"));
        assert_eq!(
            pieces,
            [
                "#{:lit",
                "?:lit",
                "#{:lit",
                "==:lit",
                "::lit",
                "#{:lit",
                "pane_cur:variable"
            ]
        );
        let (g, id) = find_expr();
        let words = [Some("("), Some("-name"), Some("x"), Some("-o")];
        let (pieces, _) = derived(&g, id, Input::Words(&words));
        assert_eq!(pieces, ["(:lit", "-name:flag-name", "x:name", "-o:lit"]);
    }

    /// A parse past its deadline gives up as one past its size does.
    #[test]
    fn a_derivation_past_its_deadline_gives_up() {
        let (g, id) = tmux();
        let text = "#{?".repeat(400);
        let past = Instant::now() - std::time::Duration::from_millis(1);
        assert_eq!(g.derive(id, Input::Chars(&text), Some(past)), Err(Overflow));
    }

    #[test]
    fn find_expressions_read_whole_words_recursively() {
        let (g, id) = find_expr();
        let line = ["(", "-name", "*.rs", "-o", "!", "-type", "f", ")", "-print"];
        let whole = words(&g, id, &line);
        assert!(whole.complete);
        assert_eq!(
            bound(&g, &whole.readings[0], &line),
            ["name=*.rs", "type=f"]
        );
        assert_eq!(
            offered(&g, &words(&g, id, &["(", "-name", "x", "-o", "-type", "⌶"])),
            ["type@0..0"]
        );
        assert_eq!(
            offered(&g, &words(&g, id, &["(", "-name", "x", "-⌶"])),
            ["\"-a\"@0..1", "\"-o\"@0..1", "-name", "-print", "-type"]
        );
        // Closing the group is offered where the expression may end.
        assert!(
            offered(&g, &words(&g, id, &["(", "-print", "⌶"])).contains(&"\")\"@0..0".to_owned())
        );
    }

    #[test]
    fn back_references_repeat_what_a_hole_matched() {
        let mut g = SeqGrammar::default();
        let delims = ["/", "|", ":", "#"].map(String::from).to_vec();
        let delim = g.add_hole(Hole::new(Some("delim"), Lexeme::OneOf(delims)));
        let id = g.declare("sed-substitute");
        g.define(
            id,
            SeqAtom::Group(vec![
                SeqAtom::lit("s"),
                SeqAtom::Hole(delim),
                SeqAtom::Text,
                SeqAtom::BackRef("delim".into()),
                SeqAtom::opt(SeqAtom::Text),
                SeqAtom::BackRef("delim".into()),
                SeqAtom::opt(SeqAtom::Text),
            ]),
        );
        g.check().expect("valid");
        assert!(chars(&g, id, "s|a/b|c|g").complete);
        assert!(!chars(&g, id, "s|a/b/c").complete);
        assert_eq!(offered(&g, &chars(&g, id, "s#a#b⌶")), ["\"#\"@5..5"]);
        assert_eq!(offered(&g, &chars(&g, id, "s:x⌶")), ["\":\"@3..3"]);
    }

    #[test]
    fn free_text_ends_at_the_next_literal_that_may_follow() {
        let mut g = SeqGrammar::default();
        let ext = g.add_hole(Hole::new(Some("ext"), Lexeme::Free));
        let id = g.declare("output");
        g.define(
            id,
            SeqAtom::Group(vec![SeqAtom::Text, SeqAtom::lit("."), SeqAtom::Hole(ext)]),
        );
        let text = "my.clip.webm";
        let whole = chars(&g, id, text);
        assert_eq!(whole.readings.len(), 1);
        assert_eq!(bound(&g, &whole.readings[0], &[text]), ["ext=clip.webm"]);
    }

    /// `(text ".")* text "." ext`: any dot may start the extension, and each reading is kept.
    #[test]
    fn ambiguous_sequences_keep_every_reading() {
        let mut g = SeqGrammar::default();
        let ext = g.add_hole(Hole::new(Some("ext"), Lexeme::Free));
        let id = g.declare("output");
        let stem = SeqAtom::Group(vec![SeqAtom::Text, SeqAtom::lit(".")]);
        g.define(
            id,
            SeqAtom::Group(vec![SeqAtom::star(stem.clone()), stem, SeqAtom::Hole(ext)]),
        );
        g.check().expect("valid");
        let text = "my.clip.webm";
        let whole = chars(&g, id, text);
        let mut exts: Vec<Vec<String>> = whole
            .readings
            .iter()
            .map(|r| bound(&g, r, &[text]))
            .collect();
        exts.sort();
        assert_eq!(exts, [["ext=clip.webm"], ["ext=webm"]]);
        // Either dot may start the extension; the one typed after is offered too.
        assert_eq!(
            offered(&g, &chars(&g, id, "my.clip.we⌶")),
            ["\".\"@10..10", "ext@3..10", "ext@8..10"]
        );
    }

    #[test]
    fn keywords_match_only_at_identifier_boundaries() {
        let mut g = SeqGrammar::default();
        let name = g.add_hole(Hole::new(Some("name"), Lexeme::Free));
        let id = g.declare("jq-term");
        g.define(
            id,
            SeqAtom::Alt(vec![
                SeqAtom::Group(vec![
                    SeqAtom::lit("select"),
                    SeqAtom::Ws,
                    SeqAtom::lit("("),
                    SeqAtom::Ws,
                    SeqAtom::lit(")"),
                ]),
                SeqAtom::Group(vec![SeqAtom::lit("."), SeqAtom::Hole(name)]),
            ]),
        );
        assert!(chars(&g, id, "select ( )").complete);
        assert!(chars(&g, id, "select()").complete);
        assert!(!chars(&g, id, "selector()").complete);
        assert!(chars(&g, id, ".selector").complete);
    }

    /// Reading words, a hole whose characters a rule reads is one word, parsed inside.
    #[test]
    fn word_holes_read_their_characters_with_a_rule() {
        let (mut g, target) = ssh_target();
        let jump = g.add_hole(Hole::new(Some("jump"), Lexeme::Seq(target)));
        let flag = g.add_flag(SeqFlag {
            spelling: "-J".into(),
            value: Some(jump),
            description: None,
        });
        let id = g.anonymous(SeqAtom::star(SeqAtom::Flag(flag)));
        let line = ["-J", "bob@bastion", "-J", "al⌶"];
        let parse = words(&g, id, &line);
        let cand = (parse.candidates.iter())
            .find(|c| c.expect == Expect::Hole(jump))
            .expect("jump offered");
        let nested = cand.nested.as_ref().expect("nested parse");
        assert!(offered(&g, nested).contains(&"user@0..2".to_owned()));
        assert_eq!(
            bound(&g, &cand.readings[0], &line),
            ["user=bob", "host=bastion", "jump=bob@bastion"]
        );
    }

    #[test]
    fn repetitions_keep_their_minimum() {
        let mut g = SeqGrammar::default();
        let letters = ["a", "u", "x"].map(String::from).to_vec();
        let letter = g.add_hole(Hole::new(None, Lexeme::OneOf(letters)));
        let id = g.anonymous(SeqAtom::plus(SeqAtom::Hole(letter)));
        assert!(chars(&g, id, "aux").complete);
        assert!(!chars(&g, id, "").complete);
        assert!(!chars(&g, id, "auz").viable);
    }

    /// Free text does not begin where structure does: `#{a}` is an expression, not text.
    #[test]
    fn free_text_yields_to_structure() {
        let (g, id) = tmux();
        let whole = chars(&g, id, "x #{a} y");
        assert_eq!(whole.readings.len(), 1);
        assert_eq!(bound(&g, &whole.readings[0], &["x #{a} y"]), ["variable=a"]);
    }

    /// A back-referenced delimiter is a literal free text stops at, so each reading is one.
    #[test]
    fn back_referenced_text_stops_at_the_delimiter() {
        let mut g = SeqGrammar::default();
        let delim = g.add_hole(Hole::new(Some("delim"), Lexeme::Free));
        let pattern = g.add_hole(Hole::new(Some("pattern"), Lexeme::Free));
        let id = g.anonymous(SeqAtom::Group(vec![
            SeqAtom::lit("s"),
            SeqAtom::Hole(delim),
            SeqAtom::Hole(pattern),
            SeqAtom::BackRef("delim".into()),
        ]));
        let whole = chars(&g, id, "s|a/b|");
        let readings: Vec<Vec<String>> = whole
            .readings
            .iter()
            .map(|r| bound(&g, r, &["s|a/b|"]))
            .collect();
        assert!(readings.contains(&vec!["delim=|".into(), "pattern=a/b".into()]));
        assert!(!readings.iter().any(|r| {
            r.iter()
                .any(|b| b.starts_with("pattern=") && b.contains('|'))
        }));
    }

    /// The token at the cursor reads past `-` and `.` to the next literal that may follow it.
    #[test]
    fn free_text_at_the_cursor_reads_to_the_next_literal() {
        let (g, id) = ssh_target();
        let parse = chars(&g, id, "a@prod⌶-01.example.com:22");
        let host = (parse.candidates.iter())
            .find(|c| c.replace.start == 2 && matches!(c.expect, Expect::Hole(_)))
            .expect("host offered");
        assert_eq!(host.replace, 2..21);
        assert_eq!(
            bound(&g, &host.readings[0], &["a@prod-01.example.com:22"]),
            ["user=a", "port=22"]
        );
    }

    /// A rule that begins with itself has no leading literal, and the cursor may lie past the
    /// end of the word.
    #[test]
    fn left_recursion_and_cursors_past_the_end_are_safe() {
        let mut g = SeqGrammar::default();
        let id = g.declare("list");
        g.define(
            id,
            SeqAtom::Group(vec![SeqAtom::TypeRef(id), SeqAtom::lit("x")]),
        );
        assert_eq!(g.leading_literal(id), None);
        let (g, id) = ssh_target();
        let cursor = Cursor {
            at: 40,
            offset: 0,
            fits: &prefix,
        };
        assert!(g.parse(id, Input::Chars("é@h"), Some(cursor)).is_ok());
    }

    #[test]
    fn checks_report_what_parsing_cannot() {
        let mut g = SeqGrammar::default();
        let id = g.declare("used");
        let other = g.declare("never-defined");
        g.define(id, SeqAtom::TypeRef(other));
        assert!(g.check().is_err());
        let mut g = SeqGrammar::default();
        let id = g.anonymous(SeqAtom::Group(vec![SeqAtom::Text, SeqAtom::Text]));
        assert!(g.check().is_err());
        g.define(id, SeqAtom::BackRef("nothing".into()));
        assert!(g.check().is_err());
    }
}
