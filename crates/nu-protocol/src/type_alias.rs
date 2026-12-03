use crate::{Completion, Sequence, Span, SyntaxShape};
use std::sync::Arc;

/// A named type annotation defined with `type Name = <type>`.
///
/// [`TypeAlias::shape`] is the shape the right-hand side parses to when written in place of the
/// name, so an alias behaves exactly like its expansion. A parameter annotation keeps the shape,
/// as it does a written one: a parameter's type is a shape, and the shape decides how its
/// argument is parsed and completed (`path` and `directory` expand `~`, `string` doesn't). Every
/// other annotation (`let`, `mut`, `const`, input/output types) converts it with
/// [`SyntaxShape::to_type`], as it does a written type. Storing a [`Type`](crate::Type) instead
/// would lose `path`, `directory` and `external_arg`, which `to_type` turns into `string` and
/// `any`.
///
/// Only the expansion is stored where the alias is used, so the alias name never reaches a
/// [`Signature`](crate::Signature), a [`Type`](crate::Type) or the plugin protocol.
///
/// An alias written in the completion language (`type ssh-target = [user: string "@" host]`,
/// `type expr = [a] | [b]`, `type pid = int@procs.pid`) also keeps what it reads as a
/// [`Sequence`], or the source of its completions. A sequence alias is declared before the
/// statements of its block are parsed, so sequences may refer to each other in any order and
/// recursively; the parts of an `extern` or `type` that name it refer to it by id.
#[derive(Debug, Clone)]
pub struct TypeAlias {
    pub name: String,
    /// The right-hand side, parsed as it would be in a parameter annotation.
    pub shape: SyntaxShape,
    /// The whole `type` statement.
    pub span: Span,
    /// What a sequence alias reads, with all its spans.
    pub sequence: Option<Arc<Sequence>>,
    /// The `@source` written after a single type on the right (`type pid = int@procs.pid`).
    pub completion: Option<Completion>,
    /// The right-hand side of an alias written in the completion language, as written, with
    /// the span of every part: the [`sequence`](Self::sequence) of a sequence alias, or the one
    /// hole `T@source`. Editors read it (highlighting, hover, go-to-definition).
    pub written: Option<Arc<Sequence>>,
}

impl TypeAlias {
    /// An alias for an ordinary type.
    pub fn new(name: impl Into<String>, shape: SyntaxShape, span: Span) -> Self {
        Self {
            name: name.into(),
            shape,
            span,
            sequence: None,
            completion: None,
            written: None,
        }
    }
}
