//! Entry points: extern bodies and their projection into a signature, `type` definitions
//! and routes.

use super::{Level, check::check_declaration, is_name_byte, reader::Reader};
use nu_protocol::{
    Branch, Completion, Element, ElementKind, ExternMeta, Flag, FlagSpec, FlagValue, Group, Hole,
    ParseError, PositionalArg, Repeat, RoutePart, Sequence, SequenceBuiltin, Signature, Span,
    Spanned, SyntaxShape, TypeAlias, TypeExpr, TypeKind, engine::StateWorkingSet,
};
use std::sync::Arc;

/// The shape Nushell gives an extern's word of this type: an ordinary type's, and `string` for
/// everything the completion language reads inside a word (sequences, `list<T>`, `record<…>`).
pub(crate) fn word_shape(working_set: &StateWorkingSet, ty: &TypeExpr) -> SyntaxShape {
    match nushell_shape(working_set, ty) {
        // In an extern's word, `list<T>` and `record<…>` are `a,b` and `k=v`: one string.
        SyntaxShape::List(_) | SyntaxShape::Record(_) | SyntaxShape::Table(_) => {
            SyntaxShape::String
        }
        shape => shape,
    }
}

/// The shape a value of this type has in Nushell, as a `def` parameter of an alias of it reads
/// it: `list<T>` and `record<…>` keep their structure, and text read by a sequence is a string.
fn nushell_shape(working_set: &StateWorkingSet, ty: &TypeExpr) -> SyntaxShape {
    match &ty.kind {
        TypeKind::Shape(shape) => shape.clone(),
        TypeKind::Alias(id) => working_set.get_type_alias(*id).shape.clone(),
        TypeKind::List(inner) => SyntaxShape::List(Box::new(nushell_shape(working_set, inner))),
        TypeKind::Record(fields) => SyntaxShape::Record(
            fields
                .iter()
                .map(|field| {
                    (
                        field.key.item.clone(),
                        nushell_shape(working_set, &field.ty),
                    )
                })
                .collect(),
        ),
        TypeKind::Builtin(_) | TypeKind::Command(_) | TypeKind::Sequence(_) => SyntaxShape::String,
    }
}

/// The completion of a type: its own `@source`, or that of the alias it names.
fn type_completion(working_set: &StateWorkingSet, ty: &TypeExpr) -> Option<Completion> {
    ty.completion.clone().or_else(|| match &ty.kind {
        TypeKind::Alias(id) => working_set.get_type_alias(*id).completion.clone(),
        _ => None,
    })
}

/// Parse an `extern` body, the text between its brackets.
///
/// The returned signature has the parameters Nushell needs to call the program: each named
/// positional, and each flag with a classic spelling (`--long(-s)`, `--long`, `-s`, and both
/// halves of `--[no-]long`). Other spellings reach the program as they are written. The whole
/// body, with every spelling and group, is in the signature's [`ExternMeta`]; it is checked as
/// a whole by [`check_declaration`] once the extern's route is known.
pub(crate) fn parse_extern_signature(
    working_set: &mut StateWorkingSet,
    span: Span,
) -> Box<Signature> {
    let mut reader = Reader::new(working_set, span);
    let sequence = reader.parse_sequence(None, Level::Extern);
    if sequence.branches.len() > 1 {
        working_set.error(ParseError::InvalidSequence(
            "Alternatives at the top of an extern".into(),
            sequence.span,
            "the body is one sequence".into(),
            Some(
                "group them, `( a | b )`, or declare the same name again for another reading"
                    .into(),
            ),
        ));
    }
    let body: Vec<Element> = sequence
        .branches
        .into_iter()
        .flat_map(|branch| branch.elements)
        .collect();

    let mut signature = Signature::new(String::new());
    let mut after_terminator = false;
    for element in &body {
        match &element.kind {
            ElementKind::Hole(hole) => {
                project_positional(working_set, element, hole, after_terminator, &mut signature)
            }
            ElementKind::Flag(_) | ElementKind::Group(_) => element.visit(&mut |element| {
                if let ElementKind::Flag(flag) = &element.kind {
                    project_flag(working_set, flag, &element.description, &mut signature);
                }
            }),
            ElementKind::Terminator => after_terminator = true,
            ElementKind::Literal(_) | ElementKind::BackRef(_) => {}
        }
    }
    signature.extern_meta = Some(Box::new(ExternMeta::new(vec![], body)));
    Box::new(signature)
}

fn project_positional(
    working_set: &mut StateWorkingSet,
    element: &Element,
    hole: &Hole,
    after_terminator: bool,
    signature: &mut Signature,
) {
    let Some(name) = &hole.name else {
        working_set.error(ParseError::InvalidSequence(
            "A positional of an extern needs a name".into(),
            element.span,
            "no name".into(),
            Some("write `name: TYPE`".into()),
        ));
        return;
    };
    let positional = PositionalArg {
        name: name.item.clone(),
        desc: element.description.clone(),
        shape: word_shape(working_set, &hole.ty),
        completion: type_completion(working_set, &hole.ty),
        var_id: None,
        default_value: None,
    };
    if hole.rest {
        // A program may read several runs of words (`find [...start: path, ...expr: find-expr]`);
        // Nushell's signature has room for the first, and passes the rest along with it.
        if signature.rest_positional.is_none() {
            signature.rest_positional = Some(positional);
        }
    } else if hole.optional || after_terminator {
        // After a literal `--` the program reads positionals of a reading of its own (`git
        // checkout [branch] -- paths`), which Nushell's signature can't tell apart.
        signature.optional_positional.push(positional);
    } else {
        if !signature.optional_positional.is_empty() {
            working_set.error(ParseError::RequiredAfterOptional(
                positional.name.clone(),
                element.span,
            ));
        }
        signature.required_positional.push(positional);
    }
}

fn project_flag(
    working_set: &StateWorkingSet,
    flag: &FlagSpec,
    description: &str,
    signature: &mut Signature,
) {
    if flag.is_glued() || flag.optional_attached.is_some() {
        return;
    }
    let (arg, completion) = match &flag.value {
        FlagValue::Switch => (None, None),
        FlagValue::Value(ty) => (
            Some(word_shape(working_set, ty)),
            type_completion(working_set, ty),
        ),
        FlagValue::Glued { .. } | FlagValue::Variadic(_) | FlagValue::Words(_) => return,
    };
    let text = flag.leading_text();
    let mut named = Flag::new(String::new());
    named.desc = description.to_string();
    named.arg = arg;
    named.completion = completion;
    if let Some(long) = text.strip_prefix("--") {
        named.long = long.to_string();
        named.short = flag.short.as_ref().map(|short| short.item);
        signature.named.push(named);
        if flag.negatable.is_some() {
            signature
                .named
                .push(Flag::new(format!("no-{long}")).desc(description));
        }
    } else if let Some(short) = text.strip_prefix('-')
        && let [letter] = short.chars().collect::<Vec<_>>().as_slice()
    {
        named.short = Some(*letter);
        signature.named.push(named);
    }
}

/// Whether the right-hand side of a `type` is written in the completion language: a sequence,
/// alternatives, a type with an `@source`, or a type naming a sequence (`list<ssh-target>`,
/// `ws`). Quoted text doesn't count.
pub(crate) fn is_sequence_type(working_set: &StateWorkingSet, bytes: &[u8]) -> bool {
    let code = without_quotes(bytes);
    let mut names = vec![];
    let mut at = 0;
    while at < code.len() {
        let start = at;
        while at < code.len() && is_name_byte(code[at]) {
            at += 1;
        }
        // A record's field key (`record<text: string>`) names no type.
        let is_key = code[at..].trim_ascii_start().starts_with(b":");
        if at > start && !is_key {
            names.push(&code[start..at]);
        }
        at += 1;
    }
    let names_a_sequence = names.into_iter().any(|name| {
        SequenceBuiltin::from_name(name).is_some()
            || working_set
                .find_type_alias(name)
                .is_some_and(|id| working_set.get_type_alias(id).sequence.is_some())
    });
    code.trim_ascii_start().starts_with(b"[")
        || has_top_level(&code, b'|')
        || code.contains(&b'@')
        || names_a_sequence
}

/// `bytes` with the contents of quoted strings blanked out.
fn without_quotes(bytes: &[u8]) -> Vec<u8> {
    let mut quote = None;
    bytes
        .iter()
        .map(|&byte| match quote {
            Some(q) if byte == q => {
                quote = None;
                byte
            }
            Some(_) => b' ',
            None => {
                if matches!(byte, b'"' | b'\'' | b'`') {
                    quote = Some(byte);
                }
                byte
            }
        })
        .collect()
}

/// Whether `byte` occurs in `bytes` outside quotes and brackets.
fn has_top_level(bytes: &[u8], wanted: u8) -> bool {
    let mut depth = 0usize;
    let mut quote = None;
    for &byte in bytes {
        match (quote, byte) {
            (Some(q), _) if byte == q => quote = None,
            (Some(_), _) => {}
            (None, b'"' | b'\'' | b'`') => quote = Some(byte),
            (None, b'(' | b'[' | b'<') => depth += 1,
            (None, b')' | b']' | b'>') => depth = depth.saturating_sub(1),
            (None, _) if byte == wanted && depth == 0 => return true,
            _ => {}
        }
    }
    false
}

/// The alias a `type` written in the completion language is declared as before its statement
/// is parsed, so that the statements of its block can name it in any order: its shape, and
/// its sequence and source as far as the types declared so far let it be read (a section
/// scoped to it, or a sequence naming it, sees it as a sequence). Its statement replaces it.
pub(crate) fn predeclared_type(
    working_set: &mut StateWorkingSet,
    name: String,
    rhs: Span,
    statement: Span,
) -> TypeAlias {
    // Its errors are reported where the statement is parsed.
    let errors = working_set.parse_errors.len();
    let definition = parse_type_definition(working_set, rhs);
    working_set.parse_errors.truncate(errors);
    definition.alias(name, statement)
}

/// What the right-hand side of a `type` written in the completion language defines.
pub(crate) struct TypeDefinition {
    pub shape: SyntaxShape,
    pub sequence: Option<Arc<Sequence>>,
    pub completion: Option<Completion>,
    /// The right-hand side as written.
    pub written: Arc<Sequence>,
}

impl TypeDefinition {
    /// The alias `name` this defines, declared by the statement at `span`.
    pub fn alias(self, name: impl Into<String>, span: Span) -> TypeAlias {
        let mut alias = TypeAlias::new(name, self.shape, span);
        alias.sequence = self.sequence;
        alias.completion = self.completion;
        alias.written = Some(self.written);
        alias
    }
}

/// Parse the right-hand side of a `type` written in the completion language: alternatives
/// separated by `|`, each a bracketed sequence or a single type with an optional `@source`.
///
/// A single ordinary type with a source (`int@procs.pid`) is an alias of that type that also
/// carries the source; anything else is a sequence. Nushell reads a sequence as a string, but
/// `list<…>` and `record<…>` (`list<ssh-target>`) keep their shape for `def` parameters.
pub(crate) fn parse_type_definition(
    working_set: &mut StateWorkingSet,
    span: Span,
) -> TypeDefinition {
    let mut reader = Reader::new(working_set, span);
    let start = reader.pos;
    let mut branches = vec![];
    loop {
        reader.skip_trivia();
        let branch_start = reader.pos;
        let branch = if reader.peek() == Some(b'[') {
            let mut inner = reader.parse_bracketed();
            if inner.branches.len() == 1 {
                let mut branch = inner.branches.remove(0);
                branch.span = reader.span(branch_start, reader.pos);
                branch
            } else {
                let span = inner.span;
                Branch {
                    elements: vec![Element {
                        kind: ElementKind::Group(Box::new(Group {
                            body: inner,
                            repeat: Repeat::Once,
                            repeat_span: None,
                        })),
                        span,
                        description: String::new(),
                    }],
                    span,
                }
            }
        } else {
            let ty = reader.parse_type_expr();
            let span = reader.span(branch_start, reader.pos);
            Branch {
                elements: vec![Element {
                    kind: ElementKind::Hole(Hole {
                        name: None,
                        optional: false,
                        rest: false,
                        ty,
                    }),
                    span,
                    description: String::new(),
                }],
                span,
            }
        };
        branches.push(branch);
        reader.skip_trivia();
        match reader.peek() {
            Some(b'|') => reader.pos += 1,
            None => break,
            Some(_) => {
                let extra = reader.span(reader.pos, reader.src.len());
                reader.working_set.error(ParseError::ExtraTokens(extra));
                break;
            }
        }
    }
    let sequence = Sequence {
        branches,
        span: reader.span(start, reader.pos),
    };
    drop(reader);

    if let [branch] = sequence.branches.as_slice()
        && let [element] = branch.elements.as_slice()
        && let ElementKind::Hole(Hole { name: None, ty, .. }) = &element.kind
        && matches!(ty.kind, TypeKind::Shape(_) | TypeKind::Alias(_))
    {
        return TypeDefinition {
            shape: nushell_shape(working_set, ty),
            completion: type_completion(working_set, ty),
            sequence: None,
            written: Arc::new(sequence),
        };
    }
    let shape = match sequence.branches.as_slice() {
        [branch] => match branch.elements.as_slice() {
            [element] => match &element.kind {
                ElementKind::Hole(Hole { name: None, ty, .. }) => nushell_shape(working_set, ty),
                _ => SyntaxShape::String,
            },
            _ => SyntaxShape::String,
        },
        _ => SyntaxShape::String,
    };
    let elements: Vec<Element> = sequence
        .branches
        .iter()
        .flat_map(|branch| branch.elements.iter().cloned())
        .collect();
    check_declaration(working_set, &elements, None);
    let sequence = Arc::new(sequence);
    TypeDefinition {
        shape,
        sequence: Some(Arc::clone(&sequence)),
        completion: None,
        written: sequence,
    }
}

/// Parse an `extern`'s name as a route: command and subcommand words, then flags of the parent
/// with an optional literal value, `<name: TYPE>` holes, and `--`. A first word that names a
/// sequence `type` scopes the section to that type.
///
/// `span` is the span of the name as written, quotes included.
pub(crate) fn parse_route(working_set: &mut StateWorkingSet, span: Span) -> Vec<RoutePart> {
    let bytes = working_set.get_span_contents(span);
    let span = if matches!(bytes.first(), Some(b'"' | b'\'' | b'`')) && bytes.len() >= 2 {
        Span::new(span.start + 1, span.end - 1)
    } else {
        span
    };
    let mut reader = Reader::new(working_set, span);
    let mut route = vec![];
    loop {
        reader.skip_whitespace();
        let Some(byte) = reader.peek() else {
            break;
        };
        let start = reader.pos;
        if byte == b'<' {
            let end = reader.closing_or_report(start, ">");
            let inner_start = start + 1;
            let inner = Span::new(
                reader.base + inner_start,
                reader.base + end.saturating_sub(1).max(inner_start),
            );
            let mut inner_reader = Reader::new(reader.working_set, inner);
            inner_reader.skip_whitespace();
            match inner_reader.parse_element(Level::Nested) {
                Some(Element {
                    kind: ElementKind::Hole(hole),
                    ..
                }) if hole.name.is_some() => route.push(RoutePart::Hole(hole)),
                _ => {
                    let span = reader.span(start, end);
                    reader.working_set.error(ParseError::InvalidSequence(
                        "Expected `<name: TYPE>` in a route".into(),
                        span,
                        "not a named hole".into(),
                        None,
                    ));
                }
            }
            reader.pos = end;
            continue;
        }
        while reader
            .peek()
            .is_some_and(|byte| !byte.is_ascii_whitespace())
        {
            reader.pos += 1;
        }
        let word = reader.spanned(start, reader.pos);
        if word.item == "--" {
            route.push(RoutePart::Terminator(word.span));
        } else if !route.is_empty() && word.item.starts_with(['-', '+', '/']) {
            route.push(RoutePart::Flag {
                flag: word,
                value: None,
            });
        } else if let Some(RoutePart::Flag {
            value: value @ None,
            ..
        }) = route.last_mut()
        {
            *value = Some(word);
        } else if route.is_empty()
            && let Some(id) = reader.working_set.find_type_alias(word.item.as_bytes())
            && reader.working_set.get_type_alias(id).sequence.is_some()
        {
            route.push(RoutePart::Type(Spanned {
                item: id,
                span: word.span,
            }));
        } else {
            route.push(RoutePart::Word(word));
        }
    }
    route
}
