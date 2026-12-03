//! Nushell's declarative completion language: command specs (`export complete`, `@complete`),
//! bounded regular grammars (`export syntax`), recursive sequences parsed by an Earley chart,
//! argv parsing profiles, option presence rules, world-scoped relations, and reversible
//! script/word routing.
//!
//! It depends only on `nu-utils` (for a clock that works in WASM), so it compiles at the base of
//! the workspace graph and `nu-protocol`, `nu-parser`, and `nu-cli` share one source of truth.

pub mod earley;
pub mod grammar;
pub mod pack;
pub mod refresh;
pub mod router;
pub mod rules;
pub mod scan;
pub mod script;
pub mod spec;
pub mod table;
mod values;

pub use earley::{
    Binding, Candidate, Cursor, Expect, FlagId, Granularity, Hole, HoleId, Lexeme, Overflow, Parse,
    Reading, SeqAtom, SeqFlag, SeqGrammar, SeqId, SeqRule,
};
pub use grammar::{Alphabet, Captured, Completion as GrammarCompletion, Grammar, Input, Pool};
pub use pack::{Change, Generated, Route};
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
pub use scan::{Event, Kind, Profile, Scan};
pub use spec::{
    Arity, Code, Diagnostic, Domain, ExternMeta, Grammars, Join, LedgerOp, Lookup, Mount, Param,
    Provider, RouteKey, Rule, RuleKind, Slot, SlotKind, Spec, TableDomain, TableSource, Terminator,
    Values, WordItem,
};
pub use table::{Table, TableError};
