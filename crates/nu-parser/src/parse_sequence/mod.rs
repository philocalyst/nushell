//! The completion language: `extern` bodies, `type` sequences, sources and route names.
//!
//! An `extern` body and the right-hand side of a sequence `type` are read here into the
//! [`Sequence`] AST of `nu_protocol`, keeping the span of every part. An `extern` also gets the
//! ordinary [`Signature`] parameters Nushell needs to call the program, projected from the
//! flags and positionals that have a classic spelling; the whole body stays in its
//! [`ExternMeta`].
//!
//! The text is read byte by byte rather than with the signature lexer, because the language
//! glues markers to words that the lexer would split (`--[no-]track(-t)`, `-std=<std>`,
//! `@git-refs.name(kind: branch)`).

mod check;
mod definition;
mod reader;
mod source;

pub(crate) use check::{check_declaration, check_route_flags};
pub(crate) use definition::{
    is_sequence_type, parse_extern_signature, parse_route, parse_type_definition, predeclared_type,
};
pub use source::{table_columns, table_named};

/// Where an element is written, which decides what a bare word means.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Level {
    /// The top of an `extern` body: a bare word is an untyped positional, as in a signature,
    /// and `name?:`, `...name:` and `--` are allowed.
    Extern,
    /// Anywhere else: a bare word is a type, so `TYPE` alone is an anonymous hole.
    Nested,
}

pub(super) fn is_name_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-') || !byte.is_ascii()
}

pub(super) fn is_separator(byte: u8) -> bool {
    byte.is_ascii_whitespace() || byte == b','
}

/// Whether a word ends an element: a separator, or a closer of the enclosing group.
pub(super) fn ends_word(byte: Option<u8>) -> bool {
    byte.is_none_or(|byte| is_separator(byte) || matches!(byte, b')' | b']' | b'|'))
}

/// A comment-only line that starts like a flag or rest parameter is a commented-out parameter,
/// so it describes nothing (as in a `def` signature).
pub(super) fn is_commented_out_parameter(comment: &str) -> bool {
    ["--", "-", "..."].iter().any(|prefix| {
        comment
            .strip_prefix(prefix)
            .and_then(|rest| rest.chars().next())
            .is_some_and(|c| c.is_alphabetic() || c == '$' || c == '_')
    })
}
