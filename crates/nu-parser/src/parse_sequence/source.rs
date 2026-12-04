//! Reading what follows `@`, and checking a table source's columns.

use super::{ends_word, is_name_byte, is_separator, reader::Reader};
use crate::parse_shape_specs::parse_completer;
use nu_protocol::{
    BuiltinTable, Completion, Delegation, FixedColumn, Ledger, LedgerOp, ParseError, Span, Spanned,
    TableRef, TableSource, Type, Value, engine::StateWorkingSet,
};
use nu_utils::NuCow;

/// A word of a delegation source such as `(command --until [";" "+"] --repeat)`.
pub(super) struct SourceWord {
    text: String,
    span: Span,
    /// The items of a `[ … ]` word.
    list: Option<Vec<String>>,
}

impl Reader<'_, '_> {
    /// What follows `@`.
    pub(super) fn parse_source(&mut self) -> Option<Completion> {
        let at = self.pos;
        self.pos += 1;
        match self.peek() {
            Some(b'[') => {
                // A list of words offers those words, as written: `@[true false null]`. Records,
                // variables and subexpressions are Nushell's to evaluate.
                if let Some(end) = self.closing(self.pos)
                    && !(self.src[self.pos..end].iter()).any(|b| matches!(b, b'{' | b'(' | b'$'))
                {
                    return Some(Completion::List(NuCow::Owned(self.read_word_list())));
                }
                let end = self.closing_or_report(self.pos, "]");
                let bytes = self.src[self.pos..end].to_vec();
                let span = self.span(self.pos, end);
                self.pos = end;
                parse_completer(self.working_set, &bytes, span)
            }
            Some(b'"' | b'\'' | b'`') => {
                let start = self.pos;
                self.read_quoted()?;
                let bytes = self.src[start..self.pos].to_vec();
                let span = self.span(start, self.pos);
                parse_completer(self.working_set, &bytes, span)
            }
            Some(b'$') => self.parse_const_source(),
            Some(b'(') => self.parse_delegation(),
            Some(byte) if is_name_byte(byte) => self.parse_named_source(),
            _ => {
                let span = self.span(at, self.pos);
                self.working_set
                    .error(ParseError::Expected("completion source after `@`", span));
                None
            }
        }
    }

    /// `.column` and `(k: v, …)` after a source's name.
    pub(super) fn parse_projection(&mut self) -> (Option<Spanned<String>>, Vec<FixedColumn>) {
        let column = if self.peek() == Some(b'.') {
            self.pos += 1;
            let (start, end) = self.read_name();
            if start == end {
                let span = self.span(start, end);
                self.working_set
                    .error(ParseError::Expected("column name after `.`", span));
                None
            } else {
                Some(self.spanned(start, end))
            }
        } else {
            None
        };
        let fixed = if self.peek() == Some(b'(') {
            self.parse_fixed()
        } else {
            vec![]
        };
        (column, fixed)
    }

    pub(super) fn parse_fixed(&mut self) -> Vec<FixedColumn> {
        let (inner_end, end) = self.bracket_bounds(self.pos, ")");
        self.pos += 1;
        let mut fixed = vec![];
        loop {
            self.skip_trivia();
            if self.pos >= inner_end {
                break;
            }
            let (key_start, key_end) = self.read_name();
            self.skip_spaces();
            if key_start == key_end || self.peek() != Some(b':') {
                let span = self.span(self.pos, self.pos);
                self.working_set
                    .error(ParseError::Expected("`column: value`", span));
                break;
            }
            self.pos += 1;
            self.skip_spaces();
            let value = match self.peek() {
                Some(b'"' | b'\'' | b'`') => match self.read_quoted() {
                    Some((text, start, end)) => Spanned {
                        item: text,
                        span: self.span(start, end),
                    },
                    None => break,
                },
                _ => {
                    let start = self.pos;
                    while self.pos < inner_end && !ends_word(self.peek()) {
                        self.pos += 1;
                    }
                    self.spanned(start, self.pos)
                }
            };
            if value.item.is_empty() {
                self.working_set
                    .error(ParseError::Expected("a value", value.span));
                break;
            }
            fixed.push(FixedColumn {
                column: self.spanned(key_start, key_end),
                value,
            });
        }
        self.pos = end;
        fixed
    }

    /// `@NAME`, `@NAME.column`, `@NAME.column(k: v)`.
    pub(super) fn parse_named_source(&mut self) -> Option<Completion> {
        let (name_start, name_end) = self.read_name();
        let name = self.src[name_start..name_end].to_vec();
        let name_span = self.span(name_start, name_end);
        let (column, fixed) = self.parse_projection();
        let plain = column.is_none() && fixed.is_empty();
        if plain {
            match name.as_slice() {
                b"command" => {
                    return Some(Completion::Delegation(Delegation::Command {
                        until: vec![],
                        repeat: false,
                        lazy: false,
                    }));
                }
                b"remote" => {
                    return Some(Completion::Delegation(Delegation::Remote {
                        destination: None,
                    }));
                }
                _ => {}
            }
        }
        // An extern gives no values: `string@env` beside `extern env` is the builtin table.
        let provider = (self.working_set.find_decl(&name)).filter(|decl_id| {
            !self.working_set.get_decl(*decl_id).is_known_external()
                || BuiltinTable::from_name(&name).is_none()
        });
        let table = if let Some(decl_id) = provider {
            if plain {
                // A command named alone is a completer, as in a `def` signature.
                return Some(Completion::Command(decl_id));
            }
            TableRef::Provider(decl_id)
        } else if let Some(builtin) = BuiltinTable::from_name(&name) {
            TableRef::Builtin(builtin)
        } else {
            self.working_set
                .error(ParseError::UnknownCommand(name_span));
            return None;
        };
        let source = TableSource {
            table,
            table_span: name_span,
            column,
            fixed,
        };
        check_columns(self.working_set, &source);
        Some(Completion::Table(Box::new(source)))
    }

    /// `@$name`, `@$name.column`, `@$name.column(k: v)`: a `const` table.
    pub(super) fn parse_const_source(&mut self) -> Option<Completion> {
        let start = self.pos;
        self.pos += 1;
        let (_, name_end) = self.read_name();
        let name = self.src[start..name_end].to_vec();
        let name_span = self.span(start, name_end);
        let (column, fixed) = self.parse_projection();
        let value = self
            .working_set
            .find_variable(&name)
            .and_then(|var_id| self.working_set.get_variable(var_id).const_val.clone());
        let Some(value) = value else {
            self.invalid(
                "Not a constant",
                "a table source must be known when the declaration is parsed",
                start,
                name_end,
                "declare it with `const`",
            );
            return None;
        };
        if column.is_none()
            && fixed.is_empty()
            && let Value::List { vals, .. } = &value
            && !vals.iter().any(|val| matches!(val, Value::Record { .. }))
        {
            let words = vals.iter().map(|val| val.coerce_string()).collect();
            return match words {
                Ok(words) => Some(Completion::List(NuCow::Owned(words))),
                Err(err) => {
                    self.working_set
                        .error(err.wrap(self.working_set, name_span));
                    None
                }
            };
        }
        let source = TableSource {
            table: TableRef::Const(Box::new(value)),
            table_span: name_span,
            column,
            fixed,
        };
        check_columns(self.working_set, &source);
        Some(Completion::Table(Box::new(source)))
    }

    /// The words between the parentheses at the current position, whose contents end at
    /// `inner_end` and which end at `end`.
    pub(super) fn read_source_words(&mut self, inner_end: usize, end: usize) -> Vec<SourceWord> {
        let mut words = vec![];
        self.pos += 1;
        loop {
            self.skip_whitespace();
            if self.pos >= inner_end {
                break;
            }
            let start = self.pos;
            let (text, list) = match self.peek() {
                Some(b'"' | b'\'' | b'`') => match self.read_quoted() {
                    Some((text, _, _)) => (text, None),
                    None => break,
                },
                Some(b'[') => {
                    let items = self.read_word_list();
                    (self.text(start, self.pos), Some(items))
                }
                _ => {
                    while self.pos < inner_end
                        && !self.peek().is_some_and(|b| b.is_ascii_whitespace())
                    {
                        self.pos += 1;
                    }
                    (self.text(start, self.pos), None)
                }
            };
            words.push(SourceWord {
                text,
                span: self.span(start, self.pos),
                list,
            });
        }
        self.pos = end;
        words
    }

    /// The words of the `[ … ]` at the current position, each bare word as written and each
    /// quoted one unquoted, and past it.
    fn read_word_list(&mut self) -> Vec<String> {
        let (inner_end, end) = self.bracket_bounds(self.pos, "]");
        self.pos += 1;
        let mut items = vec![];
        loop {
            self.skip_trivia();
            if self.pos >= inner_end {
                break;
            }
            match self.peek() {
                Some(b'"' | b'\'' | b'`') => match self.read_quoted() {
                    Some((text, _, _)) => items.push(text),
                    None => break,
                },
                _ => {
                    let start = self.pos;
                    while self.pos < inner_end && !self.peek().is_some_and(is_separator) {
                        self.pos += 1;
                    }
                    items.push(self.text(start, self.pos));
                }
            }
        }
        self.pos = end;
        items
    }

    /// `(command …)`, `(argv-of …)`, `(script …)`, `(remote …)`, `(labels …)`.
    pub(super) fn parse_delegation(&mut self) -> Option<Completion> {
        let open = self.pos;
        let (inner_end, end) = self.bracket_bounds(open, ")");
        let words = self.read_source_words(inner_end, end);
        let Some((head, args)) = words.split_first() else {
            self.invalid("An empty source", "", open, end, "");
            return None;
        };
        let spanned = |word: &SourceWord| Spanned {
            item: word.text.clone(),
            span: word.span,
        };
        let unexpected = |reader: &mut Self, word: &SourceWord| {
            let span = word.span;
            reader.working_set.error(ParseError::InvalidSequence(
                format!("Unexpected `{}` in `({} …)`", word.text, head.text),
                span,
                "not understood here".into(),
                None,
            ));
        };
        let completion = match head.text.as_str() {
            "command" => {
                let (mut until, mut repeat, mut lazy) = (vec![], false, false);
                let mut args = args.iter();
                while let Some(word) = args.next() {
                    match word.text.as_str() {
                        "--until" => match args.next() {
                            Some(word) => {
                                until = word.list.clone().unwrap_or_else(|| vec![word.text.clone()])
                            }
                            None => unexpected(self, word),
                        },
                        "--repeat" => repeat = true,
                        "--lazy" => lazy = true,
                        _ => unexpected(self, word),
                    }
                }
                Completion::Delegation(Delegation::Command {
                    until,
                    repeat,
                    lazy,
                })
            }
            "argv-of" => {
                let Some(command) = args.first().filter(|word| !word.text.starts_with('-')) else {
                    self.invalid(
                        "`(argv-of …)` needs a command",
                        "",
                        open,
                        end,
                        "`(argv-of ld --split \",\")`",
                    );
                    return None;
                };
                if self
                    .working_set
                    .find_decl(command.text.as_bytes())
                    .is_none()
                {
                    self.working_set
                        .error(ParseError::UnknownCommand(command.span));
                }
                let mut split = None;
                let mut rest = args[1..].iter();
                while let Some(word) = rest.next() {
                    match (word.text.as_str(), rest.next()) {
                        ("--split", Some(by)) => split = Some(by.text.clone()),
                        _ => unexpected(self, word),
                    }
                }
                Completion::Delegation(Delegation::ArgvOf {
                    command: spanned(command),
                    split,
                })
            }
            "script" => match args {
                [shell] => Completion::Delegation(Delegation::Script {
                    shell: spanned(shell),
                }),
                _ => {
                    self.invalid("`(script …)` takes a shell", "", open, end, "`(script sh)`");
                    return None;
                }
            },
            "remote" => match args {
                [] => Completion::Delegation(Delegation::Remote { destination: None }),
                [destination] => Completion::Delegation(Delegation::Remote {
                    destination: Some(spanned(destination)),
                }),
                [_, extra, ..] => {
                    unexpected(self, extra);
                    return None;
                }
            },
            "labels" => {
                let Some((name, flags)) = args.split_first() else {
                    self.invalid("`(labels …)` needs a ledger name", "", open, end, "");
                    return None;
                };
                let op = match flags {
                    [] => LedgerOp::Available,
                    [flag] if flag.text == "--declare" => LedgerOp::Declare,
                    [flag] if flag.text == "--consume" => LedgerOp::Consume,
                    [flag, ..] => {
                        unexpected(self, flag);
                        return None;
                    }
                };
                Completion::Ledger(Ledger {
                    name: spanned(name),
                    op,
                })
            }
            _ => {
                self.working_set.error(ParseError::InvalidSequence(
                    format!("Unknown source `({} …)`", head.text),
                    head.span,
                    "not a source form".into(),
                    Some(
                        "a parenthesized source is `(command …)`, `(argv-of …)`, \
                         `(script …)`, `(remote …)` or `(labels …)`"
                            .into(),
                    ),
                ));
                return None;
            }
        };
        Some(completion)
    }
}

/// The table a source written `@name` names in `working_set`: a `$const` table, a provider, or
/// a builtin table (a command of the name comes first, as when the source is parsed).
pub fn table_named(working_set: &StateWorkingSet, name: &str) -> Option<TableRef> {
    if name.starts_with('$') {
        let var_id = working_set.find_variable(name.as_bytes())?;
        let value = working_set.get_constant(var_id).ok()?;
        return Some(TableRef::Const(Box::new(value.clone())));
    }
    match working_set.find_decl(name.as_bytes()) {
        Some(decl_id) => Some(TableRef::Provider(decl_id)),
        None => BuiltinTable::from_name(name.as_bytes()).map(TableRef::Builtin),
    }
}

/// The columns of a table source and their types, when they are known while parsing: from a
/// provider's declared output (`-> table<name: string, kind: string>`) or a `const` table.
pub fn table_columns(
    working_set: &StateWorkingSet,
    table: &TableRef,
) -> Option<Vec<(String, Type)>> {
    let columns: Vec<(String, Type)> = match table {
        TableRef::Provider(decl_id) => working_set
            .get_decl(*decl_id)
            .signature()
            .input_output_types
            .iter()
            .flat_map(|(_, output)| match output {
                Type::Table(columns) => columns.iter().cloned().collect::<Vec<_>>(),
                Type::List(item) => match &**item {
                    Type::Record(columns) => columns.iter().cloned().collect(),
                    _ => vec![],
                },
                _ => vec![],
            })
            .collect(),
        TableRef::Const(value) => match &**value {
            Value::List { vals, .. } => {
                let mut columns: Vec<(String, Type)> = vec![];
                for val in vals {
                    if let Value::Record { val: record, .. } = val {
                        for (column, value) in record.iter() {
                            if !columns.iter().any(|(name, _)| name == column) {
                                columns.push((column.clone(), value.get_type()));
                            }
                        }
                    }
                }
                columns
            }
            _ => vec![],
        },
        TableRef::Builtin(_) => vec![],
    };
    (!columns.is_empty()).then_some(columns)
}

pub(super) fn source_name(working_set: &StateWorkingSet, source: &TableSource) -> String {
    String::from_utf8_lossy(working_set.get_span_contents(source.table_span)).into_owned()
}

/// Report a column or fixed key that the source's known columns don't have.
pub(super) fn check_columns(working_set: &mut StateWorkingSet, source: &TableSource) {
    let Some(columns) = table_columns(working_set, &source.table) else {
        return;
    };
    let named = source
        .column
        .iter()
        .chain(source.fixed.iter().map(|fixed| &fixed.column));
    let mut errors = vec![];
    for column in named {
        if !columns.iter().any(|(name, _)| *name == column.item) {
            errors.push(ParseError::UnknownSourceColumn {
                source_name: source_name(working_set, source),
                column: column.item.clone(),
                columns: columns
                    .iter()
                    .map(|(name, _)| name.as_str())
                    .collect::<Vec<_>>()
                    .join(", "),
                span: column.span,
            });
        }
    }
    for error in errors {
        working_set.error(error);
    }
}
