//! Earley parsing of declared sequences directly from `nu-protocol` [`SyntaxShape`] / [`Sequence`]
//! / [`FlagSpec`] data — no intermediate lowering grammar.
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

use crate::{
    call_view::{
        is_sequence_shape, is_union_source_alias, is_word_level_shape, list_words,
        shape_and_completion, shape_join_keys,
    },
    router::Catalog,
    table::Table,
};
use nu_protocol::{
    Completion, Delegation, Element, ElementKind, FlagSpec, FlagValue, Hole as ProtoHole, Repeat,
    RoutePart, Sequence, SequenceBuiltin, SpellingPart, SyntaxShape, TableRef, TypeAliasId,
};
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

/// A hole of a [`Compiled`] sequence grammar.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct HoleId(u32);

/// A flag written inside a [`Compiled`] sequence (`[-name: glob]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FlagId(u32);

/// A nested character-level sub-grammar inside a word-level [`Compiled`] grammar.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SubId(u32);

/// An interned string inside a [`Compiled`] grammar.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct StrId(u32);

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
index_id!(HoleId, FlagId, SubId, StrId);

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

/// How a hole reads its text. What it offers comes from [`CompiledHole::shape`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Lexeme {
    /// One or more characters ending where something that may follow begins; one word when
    /// reading words (`string`, `path`, ...).
    Free,
    /// An optional `-` and digits (`int`).
    Int,
    /// Exactly one of these words (`string@[a u x]` or `string@$const_table`).
    OneOf(Vec<String>),
    /// Reading words, one word whose characters a nested rule reads (`destination: ssh-target`).
    Seq(SubId),
}

/// A hole compiled from `nu-protocol`: its name, lexeme, original shape (with `@source`),
/// enclosing declaration join keys, and scoping flags.
#[derive(Debug, Clone, PartialEq)]
pub struct CompiledHole {
    pub name: Option<String>,
    pub lexeme: Lexeme,
    /// Original [`SyntaxShape`] (including any [`SyntaxShape::WithCompletion`]).
    pub shape: SyntaxShape,
    /// Join keys of the enclosing declaration (extern or named `type`).
    pub scope_keys: Vec<String>,
    /// True if this hole belongs to an inline sequence (or pure union-of-sources alias) and
    /// therefore joins with the enclosing `extern` call.
    pub inline: bool,
    /// True if this hole is one item of a list (`a@x,b@y`): holes inside it join within it.
    pub instance: bool,
    /// True if the hole holds a ledger label (`(labels pads)`).
    pub is_ledger: bool,
    /// Resolved column name when the hole offers a table column (used as fallback join key).
    pub table_column: Option<String>,
}

impl CompiledHole {
    /// Whether the chart records what the hole matched.
    pub fn binds(&self) -> bool {
        self.instance || self.key().is_some() || self.is_ledger
    }

    /// The name the hole's value joins and binds by: its own, or for an unnamed hole offering
    /// a table column, that column's (`list<string@procs.user>` holds users).
    pub fn key(&self) -> Option<&str> {
        self.name.as_deref().or(self.table_column.as_deref())
    }
}

/// A flag inside a sequence: its spelling, optional value hole, and description.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledFlag {
    pub spelling: String,
    pub value: Option<HoleId>,
    pub description: Option<String>,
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

/// What a hole that binds (see [`CompiledHole::binds`]) matched in one reading.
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
    /// The bindings of holes keyed `key` (see [`CompiledHole::key`]).
    pub fn keyed<'r>(
        &'r self,
        compiled: &'r Compiled,
        key: &'r str,
    ) -> impl Iterator<Item = &'r Binding> + 'r {
        (self.bindings.iter()).filter(move |b| compiled.hole(b.hole).key() == Some(key))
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
    /// Reading words, a hole whose characters a nested sub-rule reads: that inner parse.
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

// --- Compilation directly from nu-protocol ---

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Term {
    Lit(StrId),
    Hole(HoleId),
    Flag(FlagId),
    BackRef(StrId),
    Space,
    Text,
    Quoted,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sym {
    Nt(u32),
    T(Term),
}

#[derive(Debug)]
struct Prod {
    lhs: u32,
    rhs: Vec<Sym>,
    /// A binding hole whose characters a rule reads: its binding is recorded on completion.
    capture: Option<HoleId>,
}

/// What may begin a symbol string: where a free text may end.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct First {
    lits: BTreeSet<StrId>,
    backrefs: BTreeSet<StrId>,
    digit: bool,
    quote: bool,
    space: bool,
    any: bool,
}

impl First {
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

/// Production table for one root (either the top-level grammar or a nested `Chars` sub-rule
/// inside a `Words` grammar), sharing the parent [`Compiled`]'s `holes`, `flags`, and `strings`.
struct TableProds {
    mode: Granularity,
    prods: Vec<Prod>,
    by_lhs: Vec<Vec<u32>>,
    type_nts: HashMap<TypeAliasId, u32>,
    start: u32,
    stops: HashMap<(u32, u16), First>,
    /// Leading literal if the root always begins with one (`-c:` of `-c:<stream>`).
    leading_literal: Option<StrId>,
    /// Whether this sub-rule is inline (belongs to the enclosing extern rather than a named `type`).
    inline: bool,
}

impl TableProds {
    fn new(mode: Granularity, inline: bool) -> Self {
        Self {
            mode,
            prods: Vec::new(),
            by_lhs: Vec::new(),
            type_nts: HashMap::new(),
            start: 0,
            stops: HashMap::new(),
            leading_literal: None,
            inline,
        }
    }

    fn nt(&mut self) -> u32 {
        self.by_lhs.push(Vec::new());
        self.by_lhs.len() as u32 - 1
    }

    fn prod(&mut self, lhs: u32, rhs: Vec<Sym>, capture: Option<HoleId>) {
        self.by_lhs[lhs as usize].push(self.prods.len() as u32);
        self.prods.push(Prod { lhs, rhs, capture });
    }
}

/// A compiled Earley grammar built directly from `nu-protocol` types/sequences/flags.
pub struct Compiled {
    holes: Vec<CompiledHole>,
    flags: Vec<CompiledFlag>,
    strings: Vec<String>,
    str_map: HashMap<String, StrId>,
    root: TableProds,
    subs: Vec<TableProds>,
}

impl Compiled {
    /// Compile a [`SyntaxShape`] (inline sequence, `TypeRef`, `List`, `Record`, `OneOf`, or scalar)
    /// at granularity `mode`.
    pub fn for_shape(
        catalog: &dyn Catalog,
        shape: &SyntaxShape,
        name: Option<&str>,
        scope_keys: &[String],
        inline: bool,
        mode: Granularity,
    ) -> Self {
        let mut c = Self::empty(mode, inline);
        let mut builder = TableProds::new(mode, inline);
        builder.start = builder.nt();
        let rhs = c.lower_shape(catalog, &mut builder, name, shape, scope_keys, inline);
        let start = builder.start;
        builder.prod(start, rhs, None);
        builder.leading_literal = c.compute_leading_literal(&builder);
        c.compute_stops(&mut builder);
        c.root = builder;
        c
    }

    /// Compile a glued flag spelling (`-I<dir>`, `+<toolchain>`, `"-c:<stream: string@[v a]>"`)
    /// at character granularity.
    pub fn for_glued(
        catalog: &dyn Catalog,
        flag: &FlagSpec,
        scope_keys: &[String],
        inline: bool,
    ) -> Self {
        let mut c = Self::empty(Granularity::Chars, inline);
        let mut builder = TableProds::new(Granularity::Chars, inline);
        builder.start = builder.nt();
        let rhs = c.lower_spelling(catalog, &mut builder, flag, scope_keys, inline);
        let start = builder.start;
        builder.prod(start, rhs, None);
        builder.leading_literal = c.compute_leading_literal(&builder);
        c.compute_stops(&mut builder);
        c.root = builder;
        c
    }

    /// Compile a sequence of word-level holes: either `FlagValue::Words` (`--arg: [k: T, v: U]`)
    /// or one or more rest positionals (`find [...start: path, ...expr: find-expr]`).
    pub fn for_words(
        catalog: &dyn Catalog,
        holes: &[ProtoHole],
        scope_keys: &[String],
        inline: bool,
    ) -> Self {
        let mut c = Self::empty(Granularity::Words, inline);
        let mut builder = TableProds::new(Granularity::Words, inline);
        builder.start = builder.nt();
        let mut rhs = Vec::new();
        for hole in holes {
            if hole.rest {
                c.lower_rest_hole(catalog, &mut builder, hole, scope_keys, inline, &mut rhs);
            } else {
                let name = hole.name.as_ref().map(|n| n.item.as_str());
                c.lower_word_hole(
                    catalog,
                    &mut builder,
                    name,
                    &hole.shape,
                    scope_keys,
                    inline,
                    &mut rhs,
                );
            }
        }
        let start = builder.start;
        builder.prod(start, rhs, None);
        builder.leading_literal = c.compute_leading_literal(&builder);
        c.compute_stops(&mut builder);
        c.root = builder;
        c
    }

    fn empty(mode: Granularity, inline: bool) -> Self {
        Self {
            holes: Vec::new(),
            flags: Vec::new(),
            strings: Vec::new(),
            str_map: HashMap::new(),
            root: TableProds::new(mode, inline),
            subs: Vec::new(),
        }
    }

    pub fn hole(&self, id: HoleId) -> &CompiledHole {
        &self.holes[id.index()]
    }

    pub fn flag(&self, id: FlagId) -> &CompiledFlag {
        &self.flags[id.index()]
    }

    pub fn sub_leading_literal(&self, id: SubId) -> Option<&str> {
        self.subs[id.index()]
            .leading_literal
            .map(|sid| self.str(sid))
    }

    pub fn sub_is_inline(&self, id: SubId) -> bool {
        self.subs[id.index()].inline
    }

    fn str(&self, id: StrId) -> &str {
        &self.strings[id.index()]
    }

    fn intern(&mut self, text: &str) -> StrId {
        if let Some(&id) = self.str_map.get(text) {
            return id;
        }
        let id = StrId(self.strings.len() as u32);
        self.strings.push(text.to_owned());
        self.str_map.insert(text.to_owned(), id);
        id
    }

    fn add_hole(&mut self, hole: CompiledHole) -> HoleId {
        let id = HoleId(self.holes.len() as u32);
        self.holes.push(hole);
        id
    }

    fn add_flag(&mut self, flag: CompiledFlag) -> FlagId {
        let id = FlagId(self.flags.len() as u32);
        self.flags.push(flag);
        id
    }

    /// Parse `input` against the root table, optionally finding cursor completions.
    pub fn parse(&self, input: Input<'_>, cursor: Option<Cursor<'_>>) -> Result<Parse, Overflow> {
        self.parse_table(&self.root, input, cursor)
    }

    /// Derive `input` against the root table for syntax highlighting.
    pub fn derive(
        &self,
        input: Input<'_>,
        deadline: Option<Instant>,
    ) -> Result<Derivation, Overflow> {
        self.derive_table(&self.root, input, deadline)
    }

    /// Derive a nested character-level sub-rule (`SubId`) for syntax highlighting.
    pub fn derive_sub(
        &self,
        sub: SubId,
        input: Input<'_>,
        deadline: Option<Instant>,
    ) -> Result<Derivation, Overflow> {
        self.derive_table(&self.subs[sub.index()], input, deadline)
    }

    fn parse_table(
        &self,
        table: &TableProds,
        input: Input<'_>,
        cursor: Option<Cursor<'_>>,
    ) -> Result<Parse, Overflow> {
        let len = match input {
            Input::Chars(s) => s.len(),
            Input::Words(w) => w.len(),
        };
        if len > MAX_INPUT {
            return Err(Overflow);
        }
        let mut chart = Chart::new(self, table, input, cursor, None);
        chart.run()?;
        chart.finish()
    }

    fn derive_table(
        &self,
        table: &TableProds,
        input: Input<'_>,
        deadline: Option<Instant>,
    ) -> Result<Derivation, Overflow> {
        let len = match input {
            Input::Chars(s) => s.len(),
            Input::Words(w) => w.len(),
        };
        if len > MAX_INPUT {
            return Err(Overflow);
        }
        let mut chart = Chart::new(self, table, input, None, deadline);
        chart.run()?;
        Ok(chart.derivation())
    }

    /// Build a nested character-level [`SubId`] from a `SyntaxShape` (used in `Words` mode).
    fn compile_sub_shape(
        &mut self,
        catalog: &dyn Catalog,
        shape: &SyntaxShape,
        name: Option<&str>,
        scope_keys: &[String],
        inline: bool,
    ) -> SubId {
        let effective_inline = match shape.strip_completion() {
            SyntaxShape::TypeRef(id) => {
                inline
                    && catalog
                        .resolve_type(*id)
                        .is_some_and(|(_, s)| is_union_source_alias(&s))
            }
            _ => inline,
        };
        let mut sub = TableProds::new(Granularity::Chars, effective_inline);
        sub.start = sub.nt();
        let rhs = self.lower_shape(catalog, &mut sub, name, shape, scope_keys, inline);
        let start = sub.start;
        sub.prod(start, rhs, None);
        sub.leading_literal = self.compute_leading_literal(&sub);
        self.compute_stops(&mut sub);
        let id = SubId(self.subs.len() as u32);
        self.subs.push(sub);
        id
    }

    /// Build a nested character-level [`SubId`] from a glued `FlagSpec` spelling (in `Words` mode).
    fn compile_sub_glued(
        &mut self,
        catalog: &dyn Catalog,
        flag: &FlagSpec,
        scope_keys: &[String],
        inline: bool,
    ) -> SubId {
        let mut sub = TableProds::new(Granularity::Chars, inline);
        sub.start = sub.nt();
        let rhs = self.lower_spelling(catalog, &mut sub, flag, scope_keys, inline);
        let start = sub.start;
        sub.prod(start, rhs, None);
        sub.leading_literal = self.compute_leading_literal(&sub);
        self.compute_stops(&mut sub);
        let id = SubId(self.subs.len() as u32);
        self.subs.push(sub);
        id
    }

    // --- Lowering nu-protocol AST directly to Earley productions ---

    fn lower_spelling(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        flag: &FlagSpec,
        scope_keys: &[String],
        inline: bool,
    ) -> Vec<Sym> {
        let mut out = Vec::new();
        for part in &flag.spelling {
            match part {
                SpellingPart::Text(text) => {
                    if !text.item.is_empty() {
                        let sid = self.intern(&text.item);
                        out.push(Sym::T(Term::Lit(sid)));
                    }
                }
                SpellingPart::Hole(hole) => {
                    let name = hole.name.as_ref().map(|n| n.item.as_str());
                    let syms = self.lower_shape(catalog, t, name, &hole.shape, scope_keys, inline);
                    out.extend(syms);
                }
            }
        }
        out
    }

    fn lower_rest_hole(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        hole: &ProtoHole,
        scope_keys: &[String],
        inline: bool,
        out: &mut Vec<Sym>,
    ) {
        let name = hole.name.as_ref().map(|n| n.item.as_str());
        let inner = hole.shape.strip_completion();
        let item_syms = match inner {
            SyntaxShape::TypeRef(id) if is_sequence_shape(catalog, &hole.shape) => {
                if is_word_level_shape(catalog, &hole.shape) {
                    vec![Sym::Nt(
                        self.lower_type_alias(catalog, t, *id, scope_keys, inline),
                    )]
                } else {
                    let mut syms = Vec::new();
                    self.lower_word_hole(
                        catalog,
                        t,
                        name,
                        &hole.shape,
                        scope_keys,
                        inline,
                        &mut syms,
                    );
                    syms
                }
            }
            SyntaxShape::Sequence(seq) if !is_word_level_shape(catalog, &hole.shape) => {
                let mut syms = Vec::new();
                self.lower_word_hole(catalog, t, name, &hole.shape, scope_keys, inline, &mut syms);
                syms
            }
            SyntaxShape::Sequence(seq) => self.lower_sequence(catalog, t, seq, scope_keys, inline),
            _ => {
                let mut syms = Vec::new();
                self.lower_word_hole(catalog, t, name, &hole.shape, scope_keys, inline, &mut syms);
                syms
            }
        };
        let nt = t.nt();
        t.prod(nt, Vec::new(), None);
        let mut rhs = vec![Sym::Nt(nt)];
        rhs.extend(item_syms);
        t.prod(nt, rhs, None);
        out.push(Sym::Nt(nt));
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_word_hole(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        name: Option<&str>,
        shape: &SyntaxShape,
        scope_keys: &[String],
        inline: bool,
        out: &mut Vec<Sym>,
    ) {
        if !is_sequence_shape(catalog, shape) {
            let syms = self.lower_shape(catalog, t, name, shape, scope_keys, inline);
            out.extend(syms);
            return;
        }
        let sub = self.compile_sub_shape(catalog, shape, name, scope_keys, inline);
        let hole = self.make_compiled_hole(
            catalog,
            name,
            Lexeme::Seq(sub),
            shape,
            scope_keys,
            inline,
            false,
        );
        let hid = self.add_hole(hole);
        out.push(Sym::T(Term::Hole(hid)));
    }

    fn lower_type_alias(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        id: TypeAliasId,
        enclosing_scope: &[String],
        enclosing_inline: bool,
    ) -> u32 {
        if let Some(&nt) = t.type_nts.get(&id) {
            return nt;
        }
        let nt = t.nt();
        t.type_nts.insert(id, nt);
        let Some((_, shape)) = catalog.resolve_type(id) else {
            return nt;
        };
        let union_alias = is_union_source_alias(&shape);
        let (type_scope, type_inline) = if union_alias {
            (enclosing_scope.to_vec(), enclosing_inline)
        } else {
            (shape_join_keys(&shape), false)
        };
        let sections = catalog.type_sections(id);
        match &shape {
            SyntaxShape::Sequence(seq) => {
                if !sections.is_empty() {
                    self.lower_sequence_with_sections(
                        catalog,
                        t,
                        nt,
                        seq,
                        &sections,
                        &type_scope,
                        type_inline,
                    );
                } else {
                    for branch in &seq.branches {
                        let rhs = self.lower_elements(
                            catalog,
                            t,
                            &branch.elements,
                            &type_scope,
                            type_inline,
                        );
                        t.prod(nt, rhs, None);
                    }
                }
            }
            other => {
                let rhs = self.lower_shape(catalog, t, None, other, &type_scope, type_inline);
                t.prod(nt, rhs, None);
            }
        }
        nt
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_sequence_with_sections(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        lhs: u32,
        seq: &Sequence,
        sections: &[std::sync::Arc<nu_protocol::ExternDecl>],
        scope_keys: &[String],
        inline: bool,
    ) {
        for branch in &seq.branches {
            // Base branch as written.
            let base_rhs = self.lower_elements(catalog, t, &branch.elements, scope_keys, inline);
            t.prod(lhs, base_rhs, None);

            // Find the repeated group of flags in this branch to fold sections into.
            let Some((at, repeated_body)) =
                branch.elements.iter().enumerate().find_map(|(i, el)| {
                    if let ElementKind::Group(g) = &el.kind
                        && matches!(g.repeat, Repeat::ZeroOrMore | Repeat::OneOrMore)
                    {
                        Some((i, &g.body))
                    } else {
                        None
                    }
                })
            else {
                continue;
            };

            let before_rhs =
                self.lower_elements(catalog, t, &branch.elements[..at], scope_keys, inline);
            let after_rhs =
                self.lower_elements(catalog, t, &branch.elements[at + 1..], scope_keys, inline);
            let base_star = self.lower_star_sequence(catalog, t, repeated_body, scope_keys, inline);

            for section in sections {
                let Some((flag, value)) = section.route.iter().find_map(|part| match part {
                    RoutePart::Flag { flag, value } => Some((flag, value)),
                    _ => None,
                }) else {
                    continue;
                };
                let open_flag = self.add_flag(CompiledFlag {
                    spelling: flag.item.clone(),
                    value: None,
                    description: None,
                });
                let open_val = match value {
                    Some(val) => {
                        let sid = self.intern(&val.item);
                        Sym::T(Term::Lit(sid))
                    }
                    None => {
                        let h = self.make_compiled_hole(
                            catalog,
                            None,
                            Lexeme::Free,
                            &SyntaxShape::String,
                            scope_keys,
                            false,
                            false,
                        );
                        Sym::T(Term::Hole(self.add_hole(h)))
                    }
                };
                for reading in &section.readings {
                    let sec_scope = reading.join_keys.clone();
                    // Build `(repeated_body | section_reading_elements)*`.
                    let alt_nt = t.nt();
                    for rep_branch in &repeated_body.branches {
                        let rhs = self.lower_elements(
                            catalog,
                            t,
                            &rep_branch.elements,
                            scope_keys,
                            inline,
                        );
                        t.prod(alt_nt, rhs, None);
                    }
                    for el in &reading.elements {
                        let mut el_rhs = Vec::new();
                        self.lower_element(catalog, t, el, &sec_scope, false, &mut el_rhs);
                        t.prod(alt_nt, el_rhs, None);
                    }
                    let star_nt = t.nt();
                    t.prod(star_nt, Vec::new(), None);
                    t.prod(star_nt, vec![Sym::Nt(star_nt), Sym::Nt(alt_nt)], None);

                    let mut variant = before_rhs.clone();
                    variant.push(Sym::Nt(base_star));
                    variant.push(Sym::T(Term::Flag(open_flag)));
                    variant.push(open_val);
                    variant.push(Sym::Nt(star_nt));
                    variant.extend(after_rhs.iter().copied());
                    t.prod(lhs, variant, None);
                }
            }
        }
    }

    fn lower_star_sequence(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        seq: &Sequence,
        scope_keys: &[String],
        inline: bool,
    ) -> u32 {
        let item_nt = t.nt();
        for branch in &seq.branches {
            let rhs = self.lower_elements(catalog, t, &branch.elements, scope_keys, inline);
            t.prod(item_nt, rhs, None);
        }
        let star_nt = t.nt();
        t.prod(star_nt, Vec::new(), None);
        t.prod(star_nt, vec![Sym::Nt(star_nt), Sym::Nt(item_nt)], None);
        star_nt
    }

    fn lower_sequence(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        seq: &Sequence,
        scope_keys: &[String],
        inline: bool,
    ) -> Vec<Sym> {
        if seq.branches.len() == 1 {
            return self.lower_elements(catalog, t, &seq.branches[0].elements, scope_keys, inline);
        }
        let nt = t.nt();
        for branch in &seq.branches {
            let rhs = self.lower_elements(catalog, t, &branch.elements, scope_keys, inline);
            t.prod(nt, rhs, None);
        }
        vec![Sym::Nt(nt)]
    }

    /// Lower a branch's elements in order, rewriting unnamed `text "."` before a trailing element
    /// as `(text ".")+` so `[text "." ext]` reads multi-dot stems (`my.clip.webm`).
    fn lower_elements(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        elements: &[Element],
        scope_keys: &[String],
        inline: bool,
    ) -> Vec<Sym> {
        let is_plain_text = |el: &Element| {
            matches!(
                &el.kind,
                ElementKind::Hole(h)
                    if h.name.is_none()
                        && !h.rest
                        && matches!(
                            h.shape.strip_completion(),
                            SyntaxShape::SequenceBuiltin(SequenceBuiltin::Text)
                        )
            )
        };
        let is_dot = |el: &Element| matches!(&el.kind, ElementKind::Literal(s) if s == ".");

        let mut out = Vec::new();
        let mut i = 0;
        while i < elements.len() {
            if i + 2 < elements.len() && is_plain_text(&elements[i]) && is_dot(&elements[i + 1]) {
                let dot_id = self.intern(".");
                let stem_nt = t.nt();
                t.prod(
                    stem_nt,
                    vec![Sym::T(Term::Text), Sym::T(Term::Lit(dot_id))],
                    None,
                );
                let star_nt = t.nt();
                t.prod(star_nt, Vec::new(), None);
                t.prod(star_nt, vec![Sym::Nt(star_nt), Sym::Nt(stem_nt)], None);
                out.push(Sym::Nt(stem_nt));
                out.push(Sym::Nt(star_nt));
                i += 2;
                continue;
            }
            self.lower_element(catalog, t, &elements[i], scope_keys, inline, &mut out);
            i += 1;
        }
        out
    }

    fn lower_element(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        el: &Element,
        scope_keys: &[String],
        inline: bool,
        out: &mut Vec<Sym>,
    ) {
        match &el.kind {
            ElementKind::Literal(text) => {
                if !text.is_empty() {
                    let sid = self.intern(text);
                    out.push(Sym::T(Term::Lit(sid)));
                }
            }
            ElementKind::Hole(hole) if hole.rest => {
                self.lower_rest_hole(catalog, t, hole, scope_keys, inline, out);
            }
            ElementKind::Hole(hole) => {
                let name = hole.name.as_ref().map(|n| n.item.as_str());
                if t.mode == Granularity::Words && is_sequence_shape(catalog, &hole.shape) {
                    if is_word_level_shape(catalog, &hole.shape) {
                        let syms =
                            self.lower_shape(catalog, t, name, &hole.shape, scope_keys, inline);
                        out.extend(syms);
                    } else {
                        self.lower_word_hole(
                            catalog,
                            t,
                            name,
                            &hole.shape,
                            scope_keys,
                            inline,
                            out,
                        );
                    }
                } else {
                    let syms = self.lower_shape(catalog, t, name, &hole.shape, scope_keys, inline);
                    out.extend(syms);
                }
            }
            ElementKind::Flag(flag) => {
                let syms =
                    self.lower_seq_flag(catalog, t, flag, &el.description, scope_keys, inline);
                out.extend(syms);
            }
            ElementKind::Group(group) => {
                let inner = self.lower_sequence(catalog, t, &group.body, scope_keys, inline);
                match group.repeat {
                    Repeat::Once => out.extend(inner),
                    Repeat::Optional => {
                        let nt = t.nt();
                        t.prod(nt, Vec::new(), None);
                        t.prod(nt, inner, None);
                        out.push(Sym::Nt(nt));
                    }
                    Repeat::ZeroOrMore => {
                        let nt = t.nt();
                        t.prod(nt, Vec::new(), None);
                        let mut rhs = vec![Sym::Nt(nt)];
                        rhs.extend(inner);
                        t.prod(nt, rhs, None);
                        out.push(Sym::Nt(nt));
                    }
                    Repeat::OneOrMore => {
                        out.extend(inner.iter().copied());
                        let nt = t.nt();
                        t.prod(nt, Vec::new(), None);
                        let mut rhs = vec![Sym::Nt(nt)];
                        rhs.extend(inner);
                        t.prod(nt, rhs, None);
                        out.push(Sym::Nt(nt));
                    }
                }
            }
            ElementKind::BackRef(name) => {
                let sid = self.intern(&name.item);
                out.push(Sym::T(Term::BackRef(sid)));
            }
            ElementKind::Terminator => {
                let sid = self.intern("--");
                out.push(Sym::T(Term::Lit(sid)));
            }
        }
    }

    fn lower_seq_flag(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        flag: &FlagSpec,
        description: &str,
        scope_keys: &[String],
        inline: bool,
    ) -> Vec<Sym> {
        let description = (!description.is_empty()).then(|| description.to_owned());
        let key = flag.name();
        let mut after: Vec<Sym> = Vec::new();
        let mut value_hole: Option<HoleId> = None;

        match &flag.value {
            FlagValue::Switch | FlagValue::Glued { .. } => {}
            // `-exec: string@(command --until [";" "+"])`: command words up to terminator.
            FlagValue::Value(ty)
                if let Some(Completion::Delegation(Delegation::Command { until, .. })) =
                    ty.item.completion().map(|c| &c.item)
                    && !until.is_empty() =>
            {
                let h = self.make_compiled_hole(
                    catalog,
                    Some(&key),
                    Lexeme::Free,
                    &ty.item,
                    scope_keys,
                    inline,
                    false,
                );
                let hid = self.add_hole(h);
                // One or more command words.
                after.push(Sym::T(Term::Hole(hid)));
                let more_nt = t.nt();
                t.prod(more_nt, Vec::new(), None);
                t.prod(
                    more_nt,
                    vec![Sym::Nt(more_nt), Sym::T(Term::Hole(hid))],
                    None,
                );
                after.push(Sym::Nt(more_nt));

                // Terminators (single word or whitespace-separated words like `"{} +"`).
                let end_nt = t.nt();
                for raw in until {
                    let parts: Vec<Sym> = raw
                        .split_whitespace()
                        .map(|w| Sym::T(Term::Lit(self.intern(w))))
                        .collect();
                    if !parts.is_empty() {
                        t.prod(end_nt, parts, None);
                    }
                }
                after.push(Sym::Nt(end_nt));
            }
            FlagValue::Value(ty) => {
                let mut syms = Vec::new();
                self.lower_word_hole(
                    catalog,
                    t,
                    Some(&key),
                    &ty.item,
                    scope_keys,
                    inline,
                    &mut syms,
                );
                if let [Sym::T(Term::Hole(hid))] = syms.as_slice() {
                    value_hole = Some(*hid);
                } else {
                    after.extend(syms);
                }
            }
            FlagValue::Variadic(ty) => {
                let mut item = Vec::new();
                self.lower_word_hole(
                    catalog,
                    t,
                    Some(&key),
                    &ty.item,
                    scope_keys,
                    inline,
                    &mut item,
                );
                let star_nt = t.nt();
                t.prod(star_nt, Vec::new(), None);
                let mut rhs = vec![Sym::Nt(star_nt)];
                rhs.extend(item);
                t.prod(star_nt, rhs, None);
                after.push(Sym::Nt(star_nt));
            }
            FlagValue::Words(holes) => {
                for hole in holes {
                    let name = hole.name.as_ref().map(|n| n.item.as_str());
                    self.lower_word_hole(
                        catalog,
                        t,
                        name,
                        &hole.shape,
                        scope_keys,
                        inline,
                        &mut after,
                    );
                }
            }
        }

        let mut out = Vec::new();
        if flag.is_glued() {
            if t.mode == Granularity::Words {
                let sub = self.compile_sub_glued(catalog, flag, scope_keys, inline);
                let h = self.make_compiled_hole(
                    catalog,
                    None,
                    Lexeme::Seq(sub),
                    &SyntaxShape::String,
                    scope_keys,
                    inline,
                    false,
                );
                out.push(Sym::T(Term::Hole(self.add_hole(h))));
            } else {
                out.extend(self.lower_spelling(catalog, t, flag, scope_keys, inline));
            }
            if let Some(vh) = value_hole {
                out.push(Sym::T(Term::Hole(vh)));
            }
        } else {
            let spellings = flag.spellings();
            if spellings.len() == 1 {
                let fid = self.add_flag(CompiledFlag {
                    spelling: spellings[0].clone(),
                    value: value_hole,
                    description,
                });
                out.push(Sym::T(Term::Flag(fid)));
                if let Some(vh) = value_hole {
                    out.push(Sym::T(Term::Hole(vh)));
                }
            } else {
                let nt = t.nt();
                for spelling in spellings {
                    let fid = self.add_flag(CompiledFlag {
                        spelling,
                        value: value_hole,
                        description: description.clone(),
                    });
                    let mut rhs = vec![Sym::T(Term::Flag(fid))];
                    if let Some(vh) = value_hole {
                        rhs.push(Sym::T(Term::Hole(vh)));
                    }
                    t.prod(nt, rhs, None);
                }
                out.push(Sym::Nt(nt));
            }
        }
        out.extend(after);
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn wrap_capture(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        name: Option<&str>,
        shape: &SyntaxShape,
        scope_keys: &[String],
        inline: bool,
        instance: bool,
        inner: Vec<Sym>,
    ) -> Vec<Sym> {
        if name.is_none() && !instance {
            return inner;
        }
        let h = self.make_compiled_hole(
            catalog,
            name,
            Lexeme::Free,
            shape,
            scope_keys,
            inline,
            instance,
        );
        if !h.binds() {
            return inner;
        }
        let hid = self.add_hole(h);
        let nt = t.nt();
        t.prod(nt, inner, Some(hid));
        vec![Sym::Nt(nt)]
    }

    fn lower_shape(
        &mut self,
        catalog: &dyn Catalog,
        t: &mut TableProds,
        name: Option<&str>,
        shape: &SyntaxShape,
        scope_keys: &[String],
        inline: bool,
    ) -> Vec<Sym> {
        match shape.strip_completion() {
            SyntaxShape::SequenceBuiltin(builtin) => match (name, builtin) {
                (None, SequenceBuiltin::Ws) => {
                    if t.mode == Granularity::Words {
                        Vec::new()
                    } else {
                        let nt = t.nt();
                        t.prod(nt, Vec::new(), None);
                        t.prod(nt, vec![Sym::T(Term::Space)], None);
                        vec![Sym::Nt(nt)]
                    }
                }
                (None, SequenceBuiltin::Text) => vec![Sym::T(Term::Text)],
                (_, SequenceBuiltin::Quoted) => self.wrap_capture(
                    catalog,
                    t,
                    name,
                    shape,
                    scope_keys,
                    inline,
                    false,
                    vec![Sym::T(Term::Quoted)],
                ),
                (Some(_), _) => {
                    let h = self.make_compiled_hole(
                        catalog,
                        name,
                        Lexeme::Free,
                        shape,
                        scope_keys,
                        inline,
                        false,
                    );
                    vec![Sym::T(Term::Hole(self.add_hole(h)))]
                }
            },
            SyntaxShape::TypeRef(id) if is_sequence_shape(catalog, shape) => {
                let target_nt = self.lower_type_alias(catalog, t, *id, scope_keys, inline);
                self.wrap_capture(
                    catalog,
                    t,
                    name,
                    shape,
                    scope_keys,
                    inline,
                    false,
                    vec![Sym::Nt(target_nt)],
                )
            }
            SyntaxShape::Sequence(seq) => {
                let inner = self.lower_sequence(catalog, t, seq, scope_keys, inline);
                self.wrap_capture(catalog, t, name, shape, scope_keys, inline, false, inner)
            }
            SyntaxShape::List(inner)
                if matches!(inner.strip_completion(), SyntaxShape::ExternArgv(_)) =>
            {
                let h = self.make_compiled_hole(
                    catalog,
                    name,
                    Lexeme::Free,
                    shape,
                    scope_keys,
                    inline,
                    false,
                );
                vec![Sym::T(Term::Hole(self.add_hole(h)))]
            }
            SyntaxShape::ExternArgv(_) => {
                let h = self.make_compiled_hole(
                    catalog,
                    name,
                    Lexeme::Free,
                    shape,
                    scope_keys,
                    inline,
                    false,
                );
                vec![Sym::T(Term::Hole(self.add_hole(h)))]
            }
            // `a,b,c`: each item binds by the list's name, or its source's column; a sequence
            // item is marked `instance = true` so its holes join only within that item.
            SyntaxShape::List(inner) if !matches!(inner.as_ref(), SyntaxShape::Any) => {
                let item_syms = if is_sequence_shape(catalog, inner) {
                    let raw = self.lower_shape(catalog, t, None, inner, scope_keys, inline);
                    self.wrap_capture(catalog, t, name, inner, scope_keys, inline, true, raw)
                } else {
                    self.lower_shape(catalog, t, name, inner, scope_keys, inline)
                };
                let comma = self.intern(",");
                let star_nt = t.nt();
                t.prod(star_nt, Vec::new(), None);
                let mut more = vec![Sym::Nt(star_nt), Sym::T(Term::Lit(comma))];
                more.extend(item_syms.iter().copied());
                t.prod(star_nt, more, None);
                let mut out = item_syms;
                out.push(Sym::Nt(star_nt));
                out
            }
            // `k=v`: one of the fields, its value binding by its key.
            SyntaxShape::Record(fields) if !fields.is_empty() => {
                let nt = t.nt();
                for (key, field_shape) in fields {
                    let eq = self.intern(&format!("{key}="));
                    let mut rhs = vec![Sym::T(Term::Lit(eq))];
                    rhs.extend(self.lower_shape(
                        catalog,
                        t,
                        Some(key),
                        field_shape,
                        scope_keys,
                        inline,
                    ));
                    t.prod(nt, rhs, None);
                }
                self.wrap_capture(
                    catalog,
                    t,
                    name,
                    shape,
                    scope_keys,
                    inline,
                    false,
                    vec![Sym::Nt(nt)],
                )
            }
            SyntaxShape::OneOf(variants) if variants.len() > 1 => {
                let nt = t.nt();
                for variant in variants {
                    let rhs = self.lower_shape(catalog, t, name, variant, scope_keys, inline);
                    t.prod(nt, rhs, None);
                }
                vec![Sym::Nt(nt)]
            }
            _ => {
                let (base_shape, completion) = shape_and_completion(catalog, shape);
                let lexeme = match (&completion, &base_shape) {
                    (Some(Completion::List(words)), _) => Lexeme::OneOf(list_words(words)),
                    // Gap 5: `string@$const_table` behaves as a closed set in sequences.
                    (Some(Completion::Table(source)), _)
                        if let TableRef::Const(val) = &source.table =>
                    {
                        const_table_lexeme(
                            val,
                            source.column.as_ref().map(|c| c.item.as_str()),
                            name,
                            &source.fixed,
                        )
                    }
                    (_, SyntaxShape::Int) => Lexeme::Int,
                    (_, SyntaxShape::Boolean) => Lexeme::OneOf(vec!["true".into(), "false".into()]),
                    _ => Lexeme::Free,
                };
                let h = self
                    .make_compiled_hole(catalog, name, lexeme, shape, scope_keys, inline, false);
                vec![Sym::T(Term::Hole(self.add_hole(h)))]
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn make_compiled_hole(
        &self,
        catalog: &dyn Catalog,
        name: Option<&str>,
        lexeme: Lexeme,
        shape: &SyntaxShape,
        scope_keys: &[String],
        inline: bool,
        instance: bool,
    ) -> CompiledHole {
        let (_, completion) = shape_and_completion(catalog, shape);
        let is_ledger = matches!(completion, Some(Completion::Ledger(_)));
        let table_column = match &completion {
            Some(Completion::Table(source)) => source.column.as_ref().map(|c| c.item.clone()),
            _ => None,
        };
        CompiledHole {
            name: name.map(str::to_owned),
            lexeme,
            shape: shape.clone(),
            scope_keys: scope_keys.to_vec(),
            inline,
            instance,
            is_ledger,
            table_column,
        }
    }

    /// Leading literal if the start production always begins with a single literal.
    fn compute_leading_literal(&self, t: &TableProds) -> Option<StrId> {
        let mut nt = t.start;
        let mut entered = BTreeSet::from([nt]);
        loop {
            let prods = &t.by_lhs[nt as usize];
            if prods.len() != 1 {
                return None;
            }
            match t.prods[prods[0] as usize].rhs.first()? {
                Sym::T(Term::Lit(sid)) => return Some(*sid),
                Sym::Nt(next) if entered.insert(*next) => nt = *next,
                _ => return None,
            }
        }
    }

    fn is_free(&self, mode: Granularity, term: Term) -> bool {
        match (mode, term) {
            (_, Term::Text) => true,
            (Granularity::Chars, Term::Hole(h)) => self.holes[h.index()].lexeme == Lexeme::Free,
            _ => false,
        }
    }

    fn is_free_word(&self, mode: Granularity, term: Term) -> bool {
        mode == Granularity::Words
            && matches!(term, Term::Hole(h) if match &self.holes[h.index()].lexeme {
                Lexeme::Free => true,
                Lexeme::Seq(sub) => self.subs[sub.index()].leading_literal.is_none(),
                _ => false,
            })
    }

    fn first_of_term(&mut self, term: Term) -> First {
        let mut first = First::default();
        match term {
            Term::Lit(sid) => {
                first.lits.insert(sid);
            }
            Term::Flag(flag) => {
                let spelling = self.flags[flag.index()].spelling.clone();
                first.lits.insert(self.intern(&spelling));
            }
            Term::Hole(h) => match self.holes[h.index()].lexeme.clone() {
                Lexeme::Int => first.digit = true,
                Lexeme::OneOf(words) => {
                    for w in words {
                        first.lits.insert(self.intern(&w));
                    }
                }
                Lexeme::Free | Lexeme::Seq(_) => first.any = true,
            },
            Term::Quoted => first.quote = true,
            Term::Space => first.space = true,
            Term::BackRef(sid) => {
                first.backrefs.insert(sid);
            }
            Term::Text => first.any = true,
        }
        first
    }

    fn first_of(&mut self, syms: &[Sym], firsts: &[First], nullable: &[bool]) -> (First, bool) {
        let mut out = First::default();
        for sym in syms {
            match *sym {
                Sym::T(term) => {
                    let tf = self.first_of_term(term);
                    out.absorb(&tf);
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

    fn compute_stops(&mut self, t: &mut TableProds) {
        let count = t.by_lhs.len();
        let (mut firsts, mut nullable) = (vec![First::default(); count], vec![false; count]);
        let mut changed = true;
        while changed {
            changed = false;
            for p in 0..t.prods.len() {
                let lhs = t.prods[p].lhs as usize;
                let rhs = t.prods[p].rhs.clone();
                let (first, null) = self.first_of(&rhs, &firsts, &nullable);
                changed |= firsts[lhs].absorb(&first);
                if null && !nullable[lhs] {
                    nullable[lhs] = true;
                    changed = true;
                }
            }
        }
        let mut follows = vec![First::default(); count];
        changed = true;
        while changed {
            changed = false;
            for p in 0..t.prods.len() {
                let lhs = t.prods[p].lhs as usize;
                let rhs = t.prods[p].rhs.clone();
                for (i, sym) in rhs.iter().enumerate() {
                    let Sym::Nt(nt) = *sym else { continue };
                    let (mut after, null) = self.first_of(&rhs[i + 1..], &firsts, &nullable);
                    if null {
                        let lhs_follow = follows[lhs].clone();
                        after.absorb(&lhs_follow);
                    }
                    changed |= follows[nt as usize].absorb(&after);
                }
            }
        }
        for p in 0..t.prods.len() {
            let lhs = t.prods[p].lhs as usize;
            let rhs = t.prods[p].rhs.clone();
            for (i, sym) in rhs.iter().enumerate() {
                let Sym::T(term) = *sym else { continue };
                if !self.is_free(t.mode, term) {
                    continue;
                }
                let (mut after, null) = self.first_of(&rhs[i + 1..], &firsts, &nullable);
                if null {
                    after.absorb(&follows[lhs]);
                }
                t.stops.insert((p as u32, i as u16), after);
            }
        }
    }
}

/// Extract closed-set words for a `TableRef::Const` hole inside a sequence (Gap 5).
fn const_table_lexeme(
    val: &nu_protocol::Value,
    column: Option<&str>,
    hole_name: Option<&str>,
    fixed: &[nu_protocol::FixedColumn],
) -> Lexeme {
    let Some(table) = Table::from_value(val) else {
        return Lexeme::Free;
    };
    let present = |c: &&str| table.column(c).is_some();
    let col = match (column, hole_name) {
        (Some(c), _) => Some(c),
        (None, _) if table.columns().len() == 1 => table.columns().first().map(String::as_str),
        (None, key) => key.filter(present).or(Some("value")),
    };
    let Some(col) = col.filter(|c| table.column(c).is_some()) else {
        return Lexeme::Free;
    };
    let mut values = Vec::new();
    for row in table.rows() {
        let matches_fixed = fixed
            .iter()
            .all(|f| table.cell(row, &f.column.item) == Some(f.value.item.as_str()));
        if matches_fixed
            && let Some(cell) = table.cell(row, col)
            && !cell.is_empty()
            && !values.iter().any(|v| v == cell)
        {
            values.push(cell.to_owned());
        }
    }
    if values.is_empty() {
        Lexeme::Free
    } else {
        Lexeme::OneOf(values)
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
    inherited: u16,
    wild: Option<u32>,
    env: Vec<Bind>,
}

#[derive(Debug, Clone, Copy)]
enum Link {
    Predicted { parent: Option<u32> },
    Scanned { from: u32, prev: u32 },
    Completed { parent: u32, child: u32 },
    Wild { from: u32, prev: u32 },
}

#[derive(Default)]
struct Set {
    items: Vec<Item>,
    links: Vec<Link>,
    seen: HashSet<Item>,
    waiting: HashMap<u32, Vec<usize>>,
    done_here: Vec<usize>,
}

struct Chart<'g, 'i> {
    c: &'g Compiled,
    t: &'g TableProds,
    input: Input<'i>,
    cursor: Option<Cursor<'i>>,
    sets: Vec<Set>,
    items: usize,
    wilds: Vec<(usize, Expect, usize)>,
    wild_ids: HashMap<(usize, Expect, usize), u32>,
    deadline: Option<Instant>,
}

const CLOCK_EVERY: usize = 1024;

fn is_ident(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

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

fn rank(readings: &mut [Reading]) {
    readings.sort_by_key(|r| std::cmp::Reverse(r.bindings.len()));
}

/// The text of the quoted string `s` starts with, and how many bytes the quoted string takes.
fn unescape_string(s: &str) -> Option<(String, usize)> {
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

impl<'g, 'i> Chart<'g, 'i> {
    fn new(
        c: &'g Compiled,
        t: &'g TableProds,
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
            t,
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
        for &p in &self.t.by_lhs[self.t.start as usize] {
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
            // Process non-free items to quiescence before free text (so structure_at sees all
            // structure starting at `i`), then drain free items and repeat if any zero-width
            // injection at `end == i` added further completions/predictions in set `i` (Gap K).
            let mut k = 0;
            loop {
                let mut free = Vec::new();
                while k < self.sets[i].items.len() {
                    let item = self.sets[i].items[k].clone();
                    let prod = &self.t.prods[item.prod as usize];
                    match prod.rhs.get(item.dot as usize).copied() {
                        None => self.complete(i, k, &item)?,
                        Some(Sym::Nt(nt)) => self.predict(i, k, &item, nt)?,
                        Some(Sym::T(term))
                            if self.c.is_free(self.t.mode, term)
                                || self.c.is_free_word(self.t.mode, term) =>
                        {
                            free.push((k, item.clone(), term));
                        }
                        Some(Sym::T(term)) => {
                            self.scan(i, k, &item, term)?;
                            self.inject(i, k, &item, term)?;
                        }
                    }
                    k += 1;
                }
                if free.is_empty() {
                    break;
                }
                for (fk, item, term) in free {
                    self.scan(i, fk, &item, term)?;
                    self.inject(i, fk, &item, term)?;
                }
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
        if let Some(hole) = self.t.prods[child.prod as usize].capture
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
        let lhs = self.t.prods[item.prod as usize].lhs;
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
        for &p in &self.t.by_lhs[nt as usize] {
            self.add(
                at,
                Item {
                    prod: p,
                    dot: 0,
                    origin: at as u32,
                    inherited: item.env.len() as u16,
                    wild: item.wild,
                    env: item.env.clone(),
                },
                Link::Predicted {
                    parent: Some(k as u32),
                },
            )?;
        }
        let done: Vec<usize> = (self.sets[at].done_here.iter().copied())
            .filter(|&d| self.t.prods[self.sets[at].items[d].prod as usize].lhs == nt)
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
        (env.iter().rev()).find(|b| self.c.hole(b.hole).name.as_deref() == Some(name))
    }

    fn text_of(&self, bind: &Bind) -> Option<&'i str> {
        let range = bind.start as usize..bind.end as usize;
        match self.input {
            Input::Chars(s) => s.get(range),
            Input::Words(words) => words.get(bind.atom as usize).copied().flatten()?.get(range),
        }
    }

    fn stop_lits<'s>(&'s self, stop: &'s First, env: &[Bind]) -> Option<Vec<&'s str>> {
        let mut lits: Vec<&str> = stop.lits.iter().map(|&sid| self.c.str(sid)).collect();
        for &name_id in &stop.backrefs {
            let name = self.c.str(name_id);
            lits.push(self.bound(env, name).and_then(|b| self.text_of(b))?);
        }
        Some(lits)
    }

    fn may_end(&self, at: usize, stop: &First, env: &[Bind]) -> bool {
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

    fn structure_at(&self, at: usize) -> bool {
        self.structure(at).any(|lit| match self.input {
            Input::Chars(s) => {
                s[at..].starts_with(lit) && at_boundaries(s, at, at + lit.len(), lit)
            }
            Input::Words(words) => words.get(at).copied().flatten() == Some(lit),
        })
    }

    fn toward_structure(&self, at: usize, typed: &str) -> bool {
        let words = matches!(self.input, Input::Words(_));
        let glued = self.sets[at].items.iter().any(|item| {
            match self.t.prods[item.prod as usize].rhs.get(item.dot as usize) {
                Some(Sym::T(Term::Hole(hole))) => match self.c.hole(*hole).lexeme {
                    Lexeme::Seq(sub) => (self.c.sub_leading_literal(sub))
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

    fn structure(&self, at: usize) -> impl Iterator<Item = &'g str> + '_ {
        self.sets[at].items.iter().filter_map(move |item| {
            match self.t.prods[item.prod as usize].rhs.get(item.dot as usize) {
                Some(Sym::T(Term::Lit(sid))) => Some(self.c.str(*sid)),
                Some(Sym::T(Term::Flag(flag))) => Some(self.c.flag(*flag).spelling.as_str()),
                _ => None,
            }
        })
    }

    fn matches(&self, at: usize, item: &Item, term: Term) -> Vec<(usize, Vec<Bind>)> {
        let stop = || &self.t.stops[&(item.prod, item.dot)];
        let bind = |hole: HoleId, atom: usize, start: usize, end: usize| -> Vec<Bind> {
            (self.c.hole(hole).binds().then_some(()).iter())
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
                    Term::Lit(sid) => literal(self.c.str(sid)),
                    Term::Flag(flag) => literal(&self.c.flag(flag).spelling),
                    Term::BackRef(sid) => {
                        let name = self.c.str(sid);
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
                    Term::Hole(hole) => match &self.c.hole(hole).lexeme {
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
                    Term::Lit(sid) => one(word.is_none_or(|w| w == self.c.str(sid))),
                    Term::Flag(flag) => one(word.is_none_or(|w| w == self.c.flag(flag).spelling)),
                    Term::BackRef(sid) => {
                        let name = self.c.str(sid);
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
                    Term::Hole(hole) => match (&self.c.hole(hole).lexeme, word) {
                        (Lexeme::Free, Some(_)) if self.structure_at(at) => Vec::new(),
                        (Lexeme::Seq(_), Some(_))
                            if self.c.is_free_word(self.t.mode, term) && self.structure_at(at) =>
                        {
                            Vec::new()
                        }
                        (_, None) | (Lexeme::Free, _) => vec![(at + 1, whole(hole))],
                        (Lexeme::Int, Some(w)) if is_int(w) => vec![(at + 1, whole(hole))],
                        (Lexeme::OneOf(ws), Some(w)) if ws.iter().any(|x| x == w) => {
                            vec![(at + 1, whole(hole))]
                        }
                        (Lexeme::Seq(sub), Some(w)) => {
                            let Ok(inner) = self.c.parse_table(
                                &self.c.subs[sub.index()],
                                Input::Chars(w),
                                None,
                            ) else {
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

    fn scan(&mut self, at: usize, k: usize, item: &Item, term: Term) -> Result<(), Overflow> {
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

    fn typed(&self, at: usize) -> Option<&'i str> {
        let cursor = self.cursor?;
        match self.input {
            Input::Chars(s) => s.get(at..cursor.at.max(at)).filter(|_| at <= cursor.at),
            Input::Words(words) => (at == cursor.at).then(|| {
                let word = words[at].unwrap_or("");
                &word[..word.floor_char_boundary(cursor.offset.min(word.len()))]
            }),
        }
    }

    fn wild_ends(&self, item: &Item, term: Term) -> Vec<usize> {
        let Some(cursor) = self.cursor else {
            return Vec::new();
        };
        match self.input {
            Input::Chars(s) => {
                let at = s.floor_char_boundary(cursor.at.min(s.len()));
                let after = &s[at..];
                let run = after.find(|c: char| !is_ident(c)).unwrap_or(after.len());
                let mut ends = vec![at, at + run];
                if self.c.is_free(self.t.mode, term)
                    && let Some(lits) =
                        self.stop_lits(&self.t.stops[&(item.prod, item.dot)], &item.env)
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

    fn expect(&self, item: &Item, term: Term, typed: &str) -> Option<Expect> {
        let fits = self.cursor?.fits;
        match term {
            Term::Lit(sid) => {
                let lit = self.c.str(sid);
                fits(typed, lit).then(|| Expect::Literal(lit.to_owned()))
            }
            Term::Flag(flag) => {
                fits(typed, &self.c.flag(flag).spelling).then_some(Expect::Flag(flag))
            }
            Term::BackRef(sid) => {
                let name = self.c.str(sid);
                let text = self.text_of(self.bound(&item.env, name)?)?;
                fits(typed, text).then(|| Expect::Literal(text.to_owned()))
            }
            Term::Hole(hole) => {
                let admits = match &self.c.hole(hole).lexeme {
                    Lexeme::Int => typed.is_empty() || typed == "-" || is_int(typed),
                    Lexeme::OneOf(words) => words.iter().any(|w| fits(typed, w)),
                    Lexeme::Free if self.t.mode == Granularity::Chars => {
                        let stop = &self.t.stops[&(item.prod, item.dot)];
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

    fn inject(&mut self, at: usize, k: usize, item: &Item, term: Term) -> Result<(), Overflow> {
        if item.wild.is_some() {
            return Ok(());
        }
        let Some(typed) = self.typed(at) else {
            return Ok(());
        };
        if self.c.is_free_word(self.t.mode, term) && self.toward_structure(at, typed) {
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

    fn derivation(&self) -> Derivation {
        let len = self.len();
        let is_whole = |item: &Item| {
            let prod = &self.t.prods[item.prod as usize];
            prod.lhs == self.t.start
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
                        let rhs = &self.t.prods[item.prod as usize].rhs;
                        if let Some(Sym::T(term)) = rhs.get(usize::from(item.dot) - 1) {
                            let (read, literal) = match *term {
                                Term::Lit(sid) => (Read::Literal, Some(self.c.str(sid))),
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
                    let prod = &self.t.prods[item.prod as usize];
                    if prod.lhs == self.t.start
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
                    match self.c.hole(*hole).lexeme {
                        Lexeme::Seq(sub) => {
                            let word = words[cursor.at].unwrap_or("");
                            let inner = Cursor {
                                at: word.floor_char_boundary(cursor.offset.min(word.len())),
                                ..cursor
                            };
                            Some(Box::new(self.c.parse_table(
                                &self.c.subs[sub.index()],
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
    use nu_protocol::{Branch, ExternDecl, Group, Span, Spanned};
    use nu_utils::NuCow;
    use std::sync::Arc;

    #[derive(Default)]
    struct TestCatalog {
        types: HashMap<TypeAliasId, (String, SyntaxShape)>,
    }

    impl TestCatalog {
        fn add_type(&mut self, id: usize, name: &str, shape: SyntaxShape) -> TypeAliasId {
            let tid = TypeAliasId::new(id);
            self.types.insert(tid, (name.to_owned(), shape));
            tid
        }
    }

    impl Catalog for TestCatalog {
        fn family(&self, _: &str) -> Vec<Arc<ExternDecl>> {
            Vec::new()
        }
        fn resolve_type(&self, id: TypeAliasId) -> Option<(String, SyntaxShape)> {
            self.types.get(&id).cloned()
        }
    }

    fn sp<T>(item: T) -> Spanned<T> {
        Spanned {
            item,
            span: Span::unknown(),
        }
    }

    fn el(kind: ElementKind) -> Element {
        Element {
            kind,
            span: Span::unknown(),
            description: String::new(),
        }
    }

    fn lit(s: &str) -> Element {
        el(ElementKind::Literal(s.to_owned()))
    }

    fn hole(name: Option<&str>, shape: SyntaxShape) -> Element {
        el(ElementKind::Hole(ProtoHole {
            name: name.map(|n| sp(n.to_owned())),
            optional: false,
            rest: false,
            shape,
            shape_span: Span::unknown(),
        }))
    }

    fn seq(elements: Vec<Element>) -> SyntaxShape {
        SyntaxShape::Sequence(Box::new(Sequence {
            branches: vec![Branch {
                elements,
                span: Span::unknown(),
            }],
            pipes: vec![],
            span: Span::unknown(),
        }))
    }

    fn alt(branches: Vec<Vec<Element>>) -> SyntaxShape {
        SyntaxShape::Sequence(Box::new(Sequence {
            branches: branches
                .into_iter()
                .map(|elements| Branch {
                    elements,
                    span: Span::unknown(),
                })
                .collect(),
            pipes: vec![],
            span: Span::unknown(),
        }))
    }

    fn grp(repeat: Repeat, branches: Vec<Vec<Element>>) -> Element {
        el(ElementKind::Group(Box::new(Group {
            body: Sequence {
                branches: branches
                    .into_iter()
                    .map(|elements| Branch {
                        elements,
                        span: Span::unknown(),
                    })
                    .collect(),
                pipes: vec![],
                span: Span::unknown(),
            },
            repeat,
            repeat_span: None,
        })))
    }

    fn words_shape(ws: &[&str]) -> SyntaxShape {
        SyntaxShape::WithCompletion(
            Box::new(SyntaxShape::String),
            Box::new(nu_protocol::AttachedCompletion {
                item: Completion::List(NuCow::Owned(ws.iter().map(|w| (*w).to_owned()).collect())),
                span: Span::unknown(),
                tokens: vec![],
            }),
        )
    }

    fn prefix(typed: &str, candidate: &str) -> bool {
        candidate.starts_with(typed)
    }

    fn parse_chars(c: &Compiled, text: &str) -> Parse {
        match text.split_once('⌶') {
            Some((before, after)) => {
                let line = format!("{before}{after}");
                let cursor = Cursor {
                    at: before.len(),
                    offset: 0,
                    fits: &prefix,
                };
                c.parse(Input::Chars(&line), Some(cursor)).expect("parse")
            }
            None => c.parse(Input::Chars(text), None).expect("parse"),
        }
    }

    fn offered(c: &Compiled, parse: &Parse) -> Vec<String> {
        let mut out: Vec<String> = (parse.candidates.iter())
            .map(|cand| match &cand.expect {
                Expect::Literal(text) => {
                    format!("{text:?}@{}..{}", cand.replace.start, cand.replace.end)
                }
                Expect::Flag(flag) => c.flag(*flag).spelling.clone(),
                Expect::Hole(h) => format!(
                    "{}@{}..{}",
                    c.hole(*h).name.as_deref().unwrap_or("_"),
                    cand.replace.start,
                    cand.replace.end
                ),
            })
            .collect();
        out.sort();
        out
    }

    fn bound(c: &Compiled, reading: &Reading, text: &[&str]) -> Vec<String> {
        (reading.bindings.iter())
            .map(|b| {
                let name = c.hole(b.hole).name.as_deref().unwrap_or("_");
                format!("{name}={}", &text[b.atom][b.range.clone()])
            })
            .collect()
    }

    #[test]
    fn ssh_target_binds_and_offers_by_position() {
        let cat = TestCatalog::default();
        let shape = seq(vec![
            grp(
                Repeat::Optional,
                vec![vec![hole(Some("user"), SyntaxShape::String), lit("@")]],
            ),
            hole(Some("host"), SyntaxShape::String),
            grp(
                Repeat::Optional,
                vec![vec![lit(":"), hole(Some("port"), SyntaxShape::Int)]],
            ),
        ]);
        let c = Compiled::for_shape(&cat, &shape, None, &[], true, Granularity::Chars);
        let whole = parse_chars(&c, "alice@example:22");
        assert!(whole.complete);
        assert_eq!(whole.readings.len(), 2);
        assert_eq!(
            bound(&c, &whole.readings[0], &["alice@example:22"]),
            ["user=alice", "host=example", "port=22"]
        );
        assert_eq!(
            offered(&c, &parse_chars(&c, "alice@ex⌶")),
            ["\":\"@8..8", "host@0..8", "host@6..8"]
        );
        assert_eq!(
            offered(&c, &parse_chars(&c, "al⌶")),
            ["\":\"@2..2", "\"@\"@2..2", "host@0..2", "user@0..2"]
        );
    }

    #[test]
    fn recursive_tmux_formats_parse_and_pair_brackets() {
        let mut cat = TestCatalog::default();
        let format_id = TypeAliasId::new(1);
        let expr_id = TypeAliasId::new(2);
        let format_shape = seq(vec![grp(
            Repeat::ZeroOrMore,
            vec![
                vec![hole(
                    None,
                    SyntaxShape::SequenceBuiltin(SequenceBuiltin::Text),
                )],
                vec![
                    lit("#{"),
                    hole(None, SyntaxShape::TypeRef(expr_id)),
                    lit("}"),
                ],
            ],
        )]);
        let expr_shape = alt(vec![
            vec![hole(Some("variable"), SyntaxShape::String)],
            vec![
                lit("#{"),
                hole(None, SyntaxShape::TypeRef(expr_id)),
                lit("}"),
            ],
            vec![
                lit("?"),
                hole(None, SyntaxShape::TypeRef(expr_id)),
                lit(","),
                hole(None, SyntaxShape::TypeRef(format_id)),
                lit(","),
                hole(None, SyntaxShape::TypeRef(format_id)),
            ],
            vec![
                grp(Repeat::Once, vec![vec![lit("==")], vec![lit("!=")]]),
                lit(":"),
                hole(None, SyntaxShape::TypeRef(expr_id)),
                lit(","),
                hole(None, SyntaxShape::TypeRef(expr_id)),
            ],
        ]);
        cat.add_type(1, "tmux-format", format_shape);
        cat.add_type(2, "tmux-expr", expr_shape);

        let c = Compiled::for_shape(
            &cat,
            &SyntaxShape::TypeRef(format_id),
            None,
            &[],
            false,
            Granularity::Chars,
        );
        let text = "#{?#{==:#{pane_current_command},vim},a,b} x";
        let whole = parse_chars(&c, text);
        assert!(whole.complete);
        assert_eq!(whole.readings.len(), 1);
        assert_eq!(
            bound(&c, &whole.readings[0], &[text]),
            ["variable=pane_current_command", "variable=vim"]
        );
        let at = parse_chars(&c, "#{?#{==:#{pane_cur⌶");
        assert!(offered(&c, &at).contains(&"variable@10..18".to_owned()));
        let deriv = c
            .derive(
                Input::Chars("#{?#{==:#{pane_current_command},vim},a,b}"),
                None,
            )
            .expect("derive");
        assert!(deriv.complete);
        assert_eq!(deriv.brackets.len(), 3);
    }

    #[test]
    fn back_references_repeat_what_a_hole_matched() {
        let cat = TestCatalog::default();
        let shape = seq(vec![
            lit("s"),
            hole(Some("delim"), words_shape(&["/", "|", ":", "#"])),
            hole(None, SyntaxShape::SequenceBuiltin(SequenceBuiltin::Text)),
            el(ElementKind::BackRef(sp("delim".into()))),
            grp(
                Repeat::Optional,
                vec![vec![hole(
                    None,
                    SyntaxShape::SequenceBuiltin(SequenceBuiltin::Text),
                )]],
            ),
            el(ElementKind::BackRef(sp("delim".into()))),
            grp(
                Repeat::Optional,
                vec![vec![hole(
                    None,
                    SyntaxShape::SequenceBuiltin(SequenceBuiltin::Text),
                )]],
            ),
        ]);
        let c = Compiled::for_shape(&cat, &shape, None, &[], true, Granularity::Chars);
        assert!(parse_chars(&c, "s|a/b|c|g").complete);
        assert!(!parse_chars(&c, "s|a/b/c").complete);
        assert_eq!(offered(&c, &parse_chars(&c, "s#a#b⌶")), ["\"#\"@5..5"]);
        assert_eq!(offered(&c, &parse_chars(&c, "s:x⌶")), ["\":\"@3..3"]);
    }

    /// Gap 5: a `string@$const_table` hole inside a sequence acts as a closed set.
    #[test]
    fn const_table_hole_in_sequence_is_closed_set() {
        let cat = TestCatalog::default();
        let val = nu_protocol::Value::list(
            vec![
                nu_protocol::Value::record(
                    nu_protocol::record! { "value" => nu_protocol::Value::test_string("http") },
                    Span::unknown(),
                ),
                nu_protocol::Value::record(
                    nu_protocol::record! { "value" => nu_protocol::Value::test_string("sftp") },
                    Span::unknown(),
                ),
            ],
            Span::unknown(),
        );
        let proto = SyntaxShape::WithCompletion(
            Box::new(SyntaxShape::String),
            Box::new(nu_protocol::AttachedCompletion {
                item: Completion::Table(Box::new(nu_protocol::TableSource {
                    table: TableRef::Const(Box::new(val)),
                    table_span: Span::unknown(),
                    var_id: None,
                    column: None,
                    fixed: vec![],
                })),
                span: Span::unknown(),
                tokens: vec![],
            }),
        );
        let shape = seq(vec![
            hole(Some("proto"), proto),
            lit("://"),
            hole(Some("host"), SyntaxShape::String),
        ]);
        let c = Compiled::for_shape(&cat, &shape, None, &[], true, Granularity::Chars);
        assert!(parse_chars(&c, "sftp://box").complete);
        assert!(!parse_chars(&c, "bogus://box").complete);
        assert_eq!(offered(&c, &parse_chars(&c, "sf⌶")), ["proto@0..2"]);
    }
}
