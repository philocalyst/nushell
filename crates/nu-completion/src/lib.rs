//! The engine of Nushell's completion language: command specs lowered from `extern`s, recursive
//! sequences parsed by an Earley chart, the scanner of a call's words, option presence rules,
//! tables of values and how fresh they are, world-scoped relations, and reversible script/word
//! routing.
//!
//! It depends only on `nu-utils` (for a clock that works in WASM), so it compiles at the base of
//! the workspace graph and `nu-protocol`, `nu-parser`, and `nu-cli` share one source of truth.

pub mod earley;
pub mod highlight;
pub mod refresh;
pub mod router;
pub mod rules;
pub mod scan;
pub mod script;
pub mod spec;
pub mod table;
mod values;

pub use earley::{
    Binding, Candidate, Cursor, Derivation, Expect, FlagId, Granularity, Hole, HoleId, Input,
    Lexeme, Overflow, Parse, Piece, Read, Reading, SeqAtom, SeqFlag, SeqGrammar, SeqId, SeqRule,
};
pub use highlight::{Highlight, Highlights, Role, highlight};
pub use refresh::{
    CacheEntry, FileRead, FileReads, Kept, Refresh, Request, RequestKind, SourceKey, TableCache,
    Ticket,
};
pub use router::{
    Admission, Answer, Asked, Atom, Catalog, Deferred, Found, Freshness, Inventory, Note, Offer,
    Owner, Part, Provided, Published, Relation, RelationError, Router, Section, Unpublished,
    Verdict, Witness, World,
};
pub use rules::{Claim, Standing};
pub use scan::{Event, Kind, Scan};
pub use spec::{
    Arity, Code, Diagnostic, Domain, ExternMeta, Join, LedgerOp, Param, RouteKey, Rule, RuleKind,
    Slot, SlotKind, Spec, TableDomain, TableSource, Terminator, Values, WordItem,
};
pub use table::{Table, TableError};
