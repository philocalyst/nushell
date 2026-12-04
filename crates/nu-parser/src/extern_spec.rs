//! Lowering of `extern` declarations and `type` sequences written in the completion language
//! onto [`nu_completion`] specs.
//!
//! Every reading of every `extern` of a command family (the command, its subcommands and its
//! flag-keyed sections) becomes one [`Spec`]; the readings of a family share one
//! [`SeqGrammar`], into which every `type` they reach is lowered as a named rule (so types may
//! refer to each other and to themselves) and every inline sequence, `list<T>` and `record<…>`
//! as an anonymous one.
//!
//! How the written forms lower:
//! - Flags become option slots spelled as written; `--[no-]x` adds `--no-x` and an `overrides`
//!   rule; `-I*` may be given again; a spelling with holes (`-I<dir>`, `"-c:<stream: T>"`) reads
//!   its word with a rule of its own; `--color[=]` takes only an attached value; `--files:
//!   ...path` takes words up to the next option; `--arg: [k: T, v: U]` takes that many words.
//! - Groups are cardinality: `(a | b)` exactly one, `( … )?` at most one, `( … )+` at least
//!   one, `(a | b)*` the last one wins; each branch is represented by its first flag.
//! - A word slot's sequence reads characters, a rest slot's reads words; several rests read as
//!   one words sequence, one after the other.
//! - Sources: `@[a b]` words, `@src.col(k: v)` a table column narrowed by fixed cells and by the
//!   other named holes of the same declaration, builtins as system domains, delegations as
//!   command lines, `argv-of`, scripts and remote worlds, `(labels …)` as ledgers.
//! - A bare `@name` is a provider without a column: it offers its only column, the one named
//!   like the hole, or `value`, so that a custom completer's list or records work unchanged.
//!   Its parameters are bound by name like any provider's.
//! - A section scoped to a word-level type (`"ff-output -f mp4"`) is folded into the type's
//!   rule: an instance that gives the opening flag and value may also give the section's flags
//!   after it.

use nu_completion::{
    Arity, Domain, ExternMeta as SpecMeta, Granularity, Hole as SeqHole, HoleId, Join, Lexeme,
    Param, RouteKey, Rule, RuleKind, SeqAtom, SeqFlag, SeqGrammar, SeqId, Slot, SlotKind, Spec,
    Table, TableDomain, TableSource, Terminator, Values, WordItem,
};
use nu_protocol::{
    BuiltinCompletion, BuiltinTable, Completion, DeclId, Delegation, Element, ElementKind,
    ExternMeta, FlagSpec, FlagValue, Hole, Repeat, RoutePart, Sequence, SequenceBuiltin, Signature,
    Span, SpellingPart, SyntaxShape, TableRef, TypeAliasId, Value, engine::StateWorkingSet,
};
use nu_utils::NuCow;
use std::{
    collections::{BTreeSet, HashMap},
    sync::Arc,
};

/// The parameters a provider is handed by the host rather than by the line.
const ASKED: [&str; 3] = ["token", "place", "buffer"];
/// The most readings one extern is split into by groups that alternate flags with positionals.
const BODY_VARIANTS: usize = 64;

/// The `extern` declarations of a working set that are written in the completion language,
/// lowered: what the completion router reads them by.
#[derive(Debug, Default)]
pub struct DeclaredExterns {
    /// One spec per reading of every command family that uses the language.
    pub specs: Vec<Arc<Spec>>,
}

impl DeclaredExterns {
    /// The `extern`s visible in `working_set`. A command family (an extern, its subcommands and
    /// its sections) is lowered when any of its readings uses the completion language; others
    /// keep Nushell's own completion of their signatures.
    pub fn of(working_set: &StateWorkingSet) -> Self {
        let mut seen = BTreeSet::new();
        let mut families: HashMap<String, Vec<Signature>> = HashMap::new();
        let mut scoped: HashMap<TypeAliasId, Vec<Signature>> = HashMap::new();
        working_set.traverse_commands(|name, decl_id| {
            if !seen.insert(name.to_vec()) {
                return;
            }
            let decl = working_set.get_decl(decl_id);
            if !decl.is_known_external() {
                return;
            }
            let signature = decl.signature();
            let Some(meta) = signature.extern_meta.as_deref() else {
                return;
            };
            match meta.route.first() {
                // A module's `main` is the command it is used as (`use ps.nu`).
                Some(RoutePart::Word(word)) => {
                    let family = match word.item.as_str() {
                        "main" => String::from_utf8_lossy(name)
                            .split_whitespace()
                            .next()
                            .unwrap_or("main")
                            .to_owned(),
                        _ => word.item.clone(),
                    };
                    families.entry(family).or_default().push(signature)
                }
                Some(RoutePart::Type(alias)) => {
                    let alias = alias.item;
                    scoped.entry(alias).or_default().push(signature)
                }
                _ => {}
            }
        });
        let mut out = Self::default();
        let mut names: Vec<&String> = families.keys().collect();
        names.sort();
        for name in names {
            let family = &families[name];
            let declared = family.iter().any(|signature| {
                (signature.extern_meta.as_deref())
                    .is_some_and(|meta| uses_completion_language(working_set, meta))
            });
            if !declared {
                continue;
            }
            let specs = lower_family(working_set, name, family, &scoped);
            out.specs.extend(specs.into_iter().map(Arc::new));
        }
        out
    }

    /// Whether a family of the command `command` is declared.
    pub fn covers(&self, command: &str) -> bool {
        (self.specs.iter()).any(|spec| spec.route().first().is_some_and(|w| w == command))
    }
}

/// Lower every reading of the `extern` signatures of the command family `head`, with the
/// sections `scoped` to the types they use. Each route begins with `head`, which a module's
/// `main` is used as.
pub fn lower_family(
    working_set: &StateWorkingSet,
    head: &str,
    family: &[Signature],
    scoped: &HashMap<TypeAliasId, Vec<Signature>>,
) -> Vec<Spec> {
    let mut lowerer = Lowerer {
        head,
        working_set,
        grammar: SeqGrammar::default(),
        rules: HashMap::new(),
        pending: Vec::new(),
        scoped,
    };
    let mut readings = Vec::new();
    for signature in family {
        let Some(meta) = signature.extern_meta.as_deref() else {
            continue;
        };
        for earlier in &meta.readings {
            if let Some(meta) = earlier.extern_meta.as_deref() {
                readings.extend(lowerer.readings(meta));
            }
        }
        readings.extend(lowerer.readings(meta));
    }
    lowerer.define_pending();
    let grammar = Arc::new(lowerer.grammar);
    readings
        .into_iter()
        .map(|reading| {
            let mut spec = Spec::of_extern(
                reading.route,
                reading.slots,
                reading.meta,
                Arc::clone(&grammar),
            );
            for (slot, domain) in reading.domains {
                spec.bind(slot, domain);
            }
            for rule in reading.rules {
                spec.add_rule(rule);
            }
            spec
        })
        .collect()
}

/// Whether an `extern` needs the completion language to be completed: it has readings,
/// sections, route holes or attributes of the language, or its body uses anything beyond a
/// classic signature (`--long(-s): type@completer`, `name?: type`, `...rest: type`).
pub fn uses_completion_language(working_set: &StateWorkingSet, meta: &ExternMeta) -> bool {
    !meta.readings.is_empty()
        || (meta.route.iter()).any(|part| !matches!(part, RoutePart::Word(_)))
        || !meta.aliases.is_empty()
        || meta.prefix
        || meta.no_terminator
        || meta.global
        || meta.expand.is_some()
        || meta.bundle
        || !meta.at_most_one.is_empty()
        || !meta.last_wins.is_empty()
        || (meta.body.iter()).any(|element| element_uses_language(working_set, element))
}

/// Whether an element of an `extern` body uses the completion language.
pub(crate) fn element_uses_language(working_set: &StateWorkingSet, element: &Element) -> bool {
    match &element.kind {
        ElementKind::Hole(hole) => shape_uses_language(working_set, &hole.shape),
        ElementKind::Flag(flag) => {
            let text = flag.leading_text();
            let classic = match text.strip_prefix("--") {
                Some(long) => !long.is_empty(),
                None => text.starts_with('-') && text.chars().count() == 2,
            };
            !classic
                || flag.is_glued()
                || flag.negatable.is_some()
                || flag.optional_attached.is_some()
                || flag.repeatable.is_some()
                || match &flag.value {
                    FlagValue::Switch => false,
                    FlagValue::Value(ty) => shape_uses_language(working_set, &ty.item),
                    FlagValue::Glued { .. } | FlagValue::Variadic(_) | FlagValue::Words(_) => true,
                }
        }
        ElementKind::Literal(_)
        | ElementKind::Group(_)
        | ElementKind::BackRef(_)
        | ElementKind::Terminator => true,
    }
}

fn shape_uses_language(working_set: &StateWorkingSet, shape: &SyntaxShape) -> bool {
    let mut seen = Vec::new();
    shape_uses_language_inner(working_set, shape, &mut seen)
}

fn shape_uses_language_inner(
    working_set: &StateWorkingSet,
    shape: &SyntaxShape,
    seen: &mut Vec<TypeAliasId>,
) -> bool {
    match shape {
        SyntaxShape::WithCompletion(inner, completion) => {
            matches!(
                completion.item,
                Completion::Table(_) | Completion::Delegation(_) | Completion::Ledger(_)
            ) || shape_uses_language_inner(working_set, inner, seen)
        }
        SyntaxShape::TypeRef(id) => {
            if seen.contains(id) {
                return true;
            }
            seen.push(*id);
            shape_uses_language_inner(working_set, &working_set.get_type_alias(*id).shape, seen)
        }
        SyntaxShape::Sequence(_) | SyntaxShape::SequenceBuiltin(_) | SyntaxShape::ExternArgv(_) => {
            true
        }
        SyntaxShape::List(inner) => !matches!(inner.as_ref(), SyntaxShape::Any),
        SyntaxShape::Record(fields) => !fields.is_empty(),
        _ => false,
    }
}

/// The rows of a `const` table or list, or of what a provider answered: records give their
/// columns, other values a `value` column. `None` if it is no list or its rows don't fit a
/// table.
pub fn table_of_value(value: &Value) -> Option<Table> {
    let Value::List { vals, .. } = value else {
        return None;
    };
    let mut columns: Vec<String> = Vec::new();
    for val in vals {
        match val {
            Value::Record { val, .. } => {
                for column in val.columns() {
                    if !columns.contains(column) {
                        columns.push(column.clone());
                    }
                }
            }
            _ if !columns.iter().any(|c| c == "value") => columns.push("value".into()),
            _ => {}
        }
    }
    let cell = |val: Option<&Value>| {
        val.and_then(|v| v.coerce_str().ok())
            .map(|s| s.into_owned())
            .unwrap_or_default()
    };
    let rows = vals.iter().map(|val| match val {
        Value::Record { val, .. } => columns.iter().map(|c| cell(val.get(c))).collect(),
        other => (columns.iter())
            .map(|c| match c.as_str() {
                "value" => cell(Some(other)),
                _ => String::new(),
            })
            .collect(),
    });
    Table::new(columns.clone(), rows).ok()
}

/// One reading before its grammar is complete.
struct Reading {
    route: Vec<String>,
    slots: Vec<Slot>,
    domains: Vec<(usize, Domain)>,
    rules: Vec<Rule>,
    meta: SpecMeta,
}

impl Reading {
    fn push(&mut self, slot: Slot, domain: Option<Domain>) -> usize {
        self.slots.push(slot);
        let at = self.slots.len() - 1;
        if let Some(domain) = domain {
            self.domains.push((at, domain));
        }
        at
    }
}

/// Where the walk of an extern body is: past a literal `--`, and the rests met so far, which
/// are lowered together at the end: those before a literal `--`, and those after it.
#[derive(Default)]
struct BodyWalk {
    after_terminator: bool,
    rests: Vec<(Hole, String)>,
    rests_after_terminator: Vec<(Hole, String)>,
}

/// The names the holes and flags of one declaration bind by, which the rows of its sources
/// are narrowed by.
#[derive(Debug, Clone, Default)]
struct Scope {
    keys: Vec<String>,
}

impl Scope {
    fn add(&mut self, key: &str) {
        if !key.is_empty() && !self.keys.iter().any(|k| k == key) {
            self.keys.push(key.to_owned());
        }
    }

    /// The keys of `elements`, through inline sequences, lists and records but not into named
    /// types, which are declarations of their own.
    fn of(elements: &[Element]) -> Self {
        let mut scope = Self::default();
        for element in elements {
            element.visit(&mut |element| match &element.kind {
                ElementKind::Hole(hole) => scope.hole(hole),
                ElementKind::Flag(flag) => scope.flag(flag),
                _ => {}
            });
        }
        scope
    }

    fn of_sequence(sequence: &Sequence) -> Self {
        let elements: Vec<Element> = (sequence.branches.iter())
            .flat_map(|branch| branch.elements.iter().cloned())
            .collect();
        Self::of(&elements)
    }

    fn hole(&mut self, hole: &Hole) {
        if let Some(key) = hole.join_key() {
            self.add(key);
        }
        self.shape(&hole.shape);
    }

    fn flag(&mut self, flag: &FlagSpec) {
        self.add(&flag.name());
        for part in &flag.spelling {
            if let SpellingPart::Hole(hole) = part {
                self.hole(hole);
            }
        }
        match &flag.value {
            // The value is an unnamed hole: it also binds by its source's column
            // (`-u: list<string@procs.user>` holds users).
            FlagValue::Value(ty) | FlagValue::Variadic(ty) => {
                if let Some(column) = ty.item.table_column() {
                    self.add(column);
                }
                self.shape(&ty.item);
            }
            FlagValue::Words(holes) => holes.iter().for_each(|hole| self.hole(hole)),
            FlagValue::Switch | FlagValue::Glued { .. } => {}
        }
    }

    fn shape(&mut self, shape: &SyntaxShape) {
        match shape {
            SyntaxShape::WithCompletion(inner, _) | SyntaxShape::List(inner) => self.shape(inner),
            SyntaxShape::Record(fields) => {
                for (key, field_shape) in fields {
                    self.add(key);
                    self.shape(field_shape);
                }
            }
            SyntaxShape::Sequence(sequence) => {
                for key in Self::of_sequence(sequence).keys {
                    self.add(&key);
                }
            }
            _ => {}
        }
    }
}

struct Lowerer<'a> {
    /// The command the family's routes begin with.
    head: &'a str,
    working_set: &'a StateWorkingSet<'a>,
    grammar: SeqGrammar,
    /// The rule each `type` reached is lowered to.
    rules: HashMap<TypeAliasId, SeqId>,
    /// Types declared but not yet defined.
    pending: Vec<TypeAliasId>,
    scoped: &'a HashMap<TypeAliasId, Vec<Signature>>,
}

impl Lowerer<'_> {
    /// The readings of an extern: one, or one per branch of a group that alternates flags with
    /// positionals (`(--from-file(-f): path | filter: jq-expr)`). A section scoped to a type is
    /// lowered with the type instead.
    fn readings(&mut self, meta: &ExternMeta) -> Vec<Reading> {
        if matches!(meta.route.first(), Some(RoutePart::Type(_))) {
            return Vec::new();
        }
        (body_variants(&meta.body).iter())
            .map(|body| self.reading(meta, body))
            .collect()
    }

    /// One reading of an extern, whose body is `body`.
    fn reading(&mut self, meta: &ExternMeta, body_elements: &[Element]) -> Reading {
        let expand = meta.expand.as_ref().map(|decl| decl.item);
        let mut reading = Reading {
            route: Vec::new(),
            slots: Vec::new(),
            domains: Vec::new(),
            rules: Vec::new(),
            meta: SpecMeta {
                aliases: meta.aliases.iter().map(|a| a.item.clone()).collect(),
                prefix_match: meta.prefix,
                no_terminator: meta.no_terminator,
                global: meta.global,
                expand,
                bundle: meta.bundle,
                last_wins: meta.last_wins.iter().map(|s| s.item.clone()).collect(),
                ..SpecMeta::default()
            },
        };
        let mut scope = Scope::of(body_elements);
        for part in &meta.route {
            if let RoutePart::Hole(hole) = part {
                scope.hole(hole);
            }
        }
        let mut body = BodyWalk::default();
        for part in &meta.route {
            match part {
                RoutePart::Word(_) if reading.route.is_empty() => {
                    reading.route.push(self.head.to_owned())
                }
                RoutePart::Word(word) => reading.route.push(word.item.clone()),
                RoutePart::Type(_) => {}
                RoutePart::Flag { flag, value } => reading.meta.keys.push(RouteKey::Flag {
                    name: flag.item.clone(),
                    value: value.as_ref().map(|v| v.item.clone()),
                }),
                RoutePart::Hole(hole) => {
                    let slot = self.positional(&mut reading, hole, &scope, false, false);
                    reading.meta.keys.push(RouteKey::Hole(slot));
                }
                RoutePart::Terminator(_) => body.after_terminator = true,
            }
        }
        self.elements(&mut reading, body_elements, &scope, &mut body, None);
        self.rests(&mut reading, &body.rests, false, &scope);
        self.rests(&mut reading, &body.rests_after_terminator, true, &scope);
        for group in &meta.at_most_one {
            let slots: Vec<usize> = (group.item.iter())
                .filter_map(|spelling| option_slot(&reading.slots, spelling))
                .collect();
            let label = format!("@at-most-one [{}]", group.item.join(" "));
            let rule = Rule::new(RuleKind::AtMostOne, slots).labelled(label);
            reading.rules.push(rule);
        }
        reading
    }

    /// Lower `elements` of an extern body; `group` is the cardinality of the group they are
    /// in. Returns the option slots they lowered, which stand for them in the group's rules.
    fn elements(
        &mut self,
        reading: &mut Reading,
        elements: &[Element],
        scope: &Scope,
        body: &mut BodyWalk,
        group: Option<Repeat>,
    ) -> Vec<usize> {
        let mut options = Vec::new();
        let optional = matches!(group, Some(Repeat::Optional | Repeat::ZeroOrMore));
        let repeated = matches!(group, Some(Repeat::ZeroOrMore | Repeat::OneOrMore));
        for element in elements {
            match &element.kind {
                ElementKind::Flag(flag) => {
                    let slot = self.flag(reading, flag, &element.description, scope, repeated);
                    options.push(slot);
                }
                ElementKind::Hole(hole) if hole.rest => {
                    let rests = match body.after_terminator {
                        true => &mut body.rests_after_terminator,
                        false => &mut body.rests,
                    };
                    rests.push((hole.clone(), element.description.clone()));
                }
                ElementKind::Hole(hole) => {
                    let after = body.after_terminator;
                    let slot = self.positional(reading, hole, scope, optional, after);
                    if !element.description.is_empty() {
                        reading.slots[slot].description = Some(element.description.clone());
                    }
                }
                ElementKind::Literal(word) => {
                    let kind = match optional {
                        true => SlotKind::Optional,
                        false => SlotKind::Required,
                    };
                    let slot = Slot {
                        post_terminator: body.after_terminator,
                        ..Slot::valued(word.clone(), kind)
                    };
                    reading.push(slot, Some(Domain::Words(vec![WordItem::plain(word)])));
                }
                ElementKind::Group(inner) => {
                    let branches: Vec<Vec<usize>> = (inner.body.branches.iter())
                        .map(|branch| {
                            let repeat = Some(inner.repeat);
                            self.elements(reading, &branch.elements, scope, body, repeat)
                        })
                        .filter(|options| !options.is_empty())
                        .collect();
                    options.extend(branches.iter().flatten());
                    let label = self.text(element.span);
                    reading
                        .rules
                        .extend(cardinality(inner.repeat, &branches, &label));
                }
                ElementKind::Terminator => body.after_terminator = true,
                // A back-reference at the top of an extern repeats a word; nothing offers it.
                ElementKind::BackRef(_) => {}
            }
        }
        options
    }

    /// An option slot (and its negation) for `flag`, returning the slot.
    fn flag(
        &mut self,
        reading: &mut Reading,
        flag: &FlagSpec,
        description: &str,
        scope: &Scope,
        repeated: bool,
    ) -> usize {
        let short = flag.short.as_ref().map(|s| format!("-{}", s.item));
        let mut slot = Slot::option(flag.leading_text(), short, false);
        slot.once = flag.repeatable.is_none() && !repeated;
        if !description.is_empty() {
            slot.description = Some(description.to_owned());
        }
        let key = flag.name();
        let mut domain = None;
        match &flag.value {
            FlagValue::Switch | FlagValue::Glued { .. } => {}
            FlagValue::Value(ty) => {
                slot.arity = match flag.optional_attached {
                    Some(_) => Arity::OptionalAttached,
                    None => Arity::Value,
                };
                domain = self.slot_domain(&ty.item, None, Some(&key), scope);
                slot.cwd = self.names_cwd(&ty.item);
            }
            FlagValue::Variadic(ty) => {
                slot.arity = Arity::Value;
                slot.values = Values::UntilOption;
                domain = self.slot_domain(&ty.item, None, Some(&key), scope);
            }
            FlagValue::Words(holes) => {
                slot.arity = Arity::Value;
                slot.values = Values::Words(holes.len());
                let atoms = (holes.iter())
                    .map(|hole| self.word_hole(hole_name(hole), &hole.shape, scope))
                    .collect();
                let id = self.grammar.anonymous(SeqAtom::Group(atoms));
                domain = Some(Domain::Sequence {
                    id,
                    granularity: Granularity::Words,
                });
            }
        }
        if flag.is_glued() {
            let spelled = self.spelling_atom(flag, scope);
            slot.glued = Some(self.grammar.anonymous(spelled));
            slot.name = flag.text();
        }
        let at = reading.push(slot, domain);
        if flag.negatable.is_some()
            && let Some(name) = flag.leading_text().strip_prefix("--")
        {
            let negation = Slot {
                negated_of: Some(at),
                once: reading.slots[at].once,
                ..Slot::option(format!("--no-{name}"), None, false)
            };
            let no = reading.push(negation, None);
            let rule =
                Rule::new(RuleKind::Overrides, vec![at, no]).labelled(format!("--[no-]{name}"));
            reading.rules.push(rule);
        }
        at
    }

    /// The word a spelling with holes is (`-c:v`, `-I/usr/include`): its texts and holes.
    fn spelling_atom(&mut self, flag: &FlagSpec, scope: &Scope) -> SeqAtom {
        let parts = (flag.spelling.iter())
            .map(|part| match part {
                SpellingPart::Text(text) => SeqAtom::lit(text.item.clone()),
                SpellingPart::Hole(hole) => self.hole_atom(hole_name(hole), &hole.shape, scope),
            })
            .collect();
        SeqAtom::Group(parts)
    }

    /// A positional slot for `hole`.
    fn positional(
        &mut self,
        reading: &mut Reading,
        hole: &Hole,
        scope: &Scope,
        optional: bool,
        after_terminator: bool,
    ) -> usize {
        let name = hole_name(hole)
            .map_or_else(|| format!("arg{}", reading.slots.len()), ToOwned::to_owned);
        let kind = match hole.optional || optional {
            true => SlotKind::Optional,
            false => SlotKind::Required,
        };
        let domain = self.word_domain(&hole.shape, Some(&name), scope);
        let slot = Slot {
            post_terminator: after_terminator,
            cwd: self.names_cwd(&hole.shape),
            ..Slot::valued(name, kind)
        };
        reading.push(slot, domain)
    }

    /// The rest slot of the `rests` on one side of a literal `--`: one rest of an ordinary
    /// type or a delegation is read word by word; a rest of a sequence type, or several rests,
    /// as one words sequence (`find [...start: path, ...expr: find-expr]`).
    fn rests(
        &mut self,
        reading: &mut Reading,
        rests: &[(Hole, String)],
        after_terminator: bool,
        scope: &Scope,
    ) {
        let Some((first, description)) = rests.first() else {
            return;
        };
        let name = hole_name(first).unwrap_or("rest").to_owned();
        let mut slot = Slot {
            post_terminator: after_terminator,
            ..Slot::valued(name.clone(), SlotKind::Rest)
        };
        if !description.is_empty() {
            slot.description = Some(description.clone());
        }
        let domain = if rests.len() > 1 || self.is_sequence(&first.shape) {
            let atoms = (rests.iter())
                .map(|(hole, _)| self.rest_atom(hole, scope))
                .collect();
            let id = self.grammar.anonymous(SeqAtom::Group(atoms));
            Some(Domain::Sequence {
                id,
                granularity: Granularity::Words,
            })
        } else {
            (self.word_domain(&first.shape, Some(&name), scope))
                .map(|domain| remote(domain, &first.shape, reading))
        };
        reading.push(slot, domain);
    }

    /// What one rest reads among the words of a words sequence: any number of its type, a
    /// sequence type's instances reading words (`...outputs: ff-output`), any other type's
    /// one word each. An inline sequence without flags or rests is the characters of each
    /// word (`...env: [name: string@env "=" text]` reads `A=1 B=2`).
    fn rest_atom(&mut self, hole: &Hole, scope: &Scope) -> SeqAtom {
        let inner = hole.shape.strip_completion();
        if let SyntaxShape::TypeRef(id) = inner
            && let Some(rule) = self.alias_rule(*id)
        {
            return SeqAtom::star(SeqAtom::TypeRef(rule));
        }
        match inner {
            SyntaxShape::Sequence(sequence) if reads_one_word(sequence) => {
                SeqAtom::star(self.word_hole(hole_name(hole), &hole.shape, scope))
            }
            SyntaxShape::Sequence(sequence) => SeqAtom::star(self.sequence_atom(sequence, scope)),
            _ => SeqAtom::star(self.word_hole(hole_name(hole), &hole.shape, scope)),
        }
    }

    /// Whether `shape` reads a sequence (the characters of a word, or the words of a rest).
    fn is_sequence(&self, shape: &SyntaxShape) -> bool {
        let mut seen = Vec::new();
        self.is_sequence_inner(shape, &mut seen)
    }

    fn is_sequence_inner(&self, shape: &SyntaxShape, seen: &mut Vec<TypeAliasId>) -> bool {
        match shape.strip_completion() {
            SyntaxShape::TypeRef(id) => {
                if seen.contains(id) {
                    return true;
                }
                seen.push(*id);
                self.is_sequence_inner(&self.working_set.get_type_alias(*id).shape, seen)
            }
            SyntaxShape::Sequence(_) => true,
            SyntaxShape::Record(fields) => !fields.is_empty(),
            SyntaxShape::List(inner) => {
                !matches!(inner.strip_completion(), SyntaxShape::ExternArgv(_))
                    && !matches!(inner.as_ref(), SyntaxShape::Any)
            }
            _ => false,
        }
    }

    /// What a word slot of type `shape` offers: its sequence read as characters, or its source.
    /// `key` is what the slot binds by; a positional's name also names the items of its list
    /// (`hosts: list<string>`), a flag's does not (`-u: list<string@procs.user>` holds users).
    fn word_domain(
        &mut self,
        shape: &SyntaxShape,
        key: Option<&str>,
        scope: &Scope,
    ) -> Option<Domain> {
        self.slot_domain(shape, key, key, scope)
    }

    fn slot_domain(
        &mut self,
        shape: &SyntaxShape,
        name: Option<&str>,
        key: Option<&str>,
        scope: &Scope,
    ) -> Option<Domain> {
        match shape.strip_completion() {
            SyntaxShape::List(inner)
                if let SyntaxShape::ExternArgv(command) = inner.strip_completion() =>
            {
                Some(Domain::ArgvOf {
                    command: command.clone(),
                    split: ",".into(),
                })
            }
            SyntaxShape::SequenceBuiltin(_) => Some(Domain::Text),
            _ if self.is_sequence(shape) => {
                let id = self.rule_of(shape, name, scope);
                Some(Domain::Sequence {
                    id,
                    granularity: Granularity::Chars,
                })
            }
            _ => self.source(shape, key, scope),
        }
    }

    /// The rule a sequence-reading type is lowered to.
    fn rule_of(&mut self, shape: &SyntaxShape, name: Option<&str>, scope: &Scope) -> SeqId {
        if let SyntaxShape::TypeRef(id) = shape.strip_completion()
            && let Some(rule) = self.alias_rule(*id)
        {
            return rule;
        }
        let atom = self.hole_atom(name, shape, scope);
        self.grammar.anonymous(atom)
    }

    /// The rule of a sequence `type`, declared now and defined once every reading is lowered.
    fn alias_rule(&mut self, id: TypeAliasId) -> Option<SeqId> {
        if let Some(rule) = self.rules.get(&id) {
            return Some(*rule);
        }
        let alias = self.working_set.get_type_alias(id);
        if !self.is_sequence(&alias.shape) {
            return None;
        }
        let name = match self.grammar.find(&alias.name) {
            Some(_) => format!("{}#{}", alias.name, id.get()),
            None => alias.name.clone(),
        };
        let rule = self.grammar.declare(&name);
        self.rules.insert(id, rule);
        self.pending.push(id);
        Some(rule)
    }

    /// Define every type declared, and those their bodies reach.
    fn define_pending(&mut self) {
        while let Some(id) = self.pending.pop() {
            let shape = self.working_set.get_type_alias(id).shape.clone();
            let mut body = match &shape {
                SyntaxShape::Sequence(sequence) => {
                    let scope = Scope::of_sequence(sequence);
                    self.sequence_atom(sequence, &scope)
                }
                other => {
                    let mut scope = Scope::default();
                    scope.shape(other);
                    self.hole_atom(None, other, &scope)
                }
            };
            if let Some(sections) = self.scoped.get(&id) {
                body = self.with_scoped_sections(body, sections);
            }
            self.grammar.define(self.rules[&id], body);
        }
    }

    /// Fold the sections scoped to a type into its rule: besides the rule as written, an
    /// instance may give a section's opening flag (with its value) where the type's repeated
    /// group of flags is, and after it the section's flags along with the group's.
    /// A type of several branches (`[…] | […]`) gets them in each branch.
    fn with_scoped_sections(&mut self, body: SeqAtom, sections: &[Signature]) -> SeqAtom {
        let items = match body {
            SeqAtom::Alt(branches) => {
                return SeqAtom::Alt(
                    (branches.into_iter())
                        .map(|branch| self.with_scoped_sections(branch, sections))
                        .collect(),
                );
            }
            SeqAtom::Group(ref items) => items,
            _ => return body,
        };
        let Some((at, repeated)) = items.iter().enumerate().find_map(|(i, item)| match item {
            SeqAtom::Repeat { atom, .. } => Some((i, (**atom).clone())),
            _ => None,
        }) else {
            return body;
        };
        let mut variants = vec![body.clone()];
        for section in sections {
            let Some(meta) = section.extern_meta.as_deref() else {
                continue;
            };
            let Some((flag, value)) = meta.route.iter().find_map(|part| match part {
                RoutePart::Flag { flag, value } => Some((flag, value)),
                _ => None,
            }) else {
                continue;
            };
            let opens = SeqAtom::Flag(self.grammar.add_flag(SeqFlag {
                spelling: flag.item.clone(),
                value: None,
                description: None,
            }));
            let value = match value {
                Some(value) => SeqAtom::lit(value.item.clone()),
                None => SeqAtom::Hole(self.grammar.add_hole(SeqHole::new(None, Lexeme::Free))),
            };
            let mut alternatives = match &repeated {
                SeqAtom::Alt(items) => items.clone(),
                other => vec![other.clone()],
            };
            let scope = Scope::of(&meta.body);
            for element in &meta.body {
                alternatives.push(self.element_atom(element, &scope));
            }
            let mut variant = items[..at].to_vec();
            variant.push(SeqAtom::star(repeated.clone()));
            variant.push(SeqAtom::Group(vec![opens, value]));
            variant.push(SeqAtom::star(SeqAtom::Alt(alternatives)));
            variant.extend(items[at + 1..].iter().cloned());
            variants.push(SeqAtom::Group(variant));
        }
        SeqAtom::Alt(variants)
    }

    /// The atom of a sequence: its branches, as alternatives.
    fn sequence_atom(&mut self, sequence: &Sequence, scope: &Scope) -> SeqAtom {
        let mut branches: Vec<SeqAtom> = (sequence.branches.iter())
            .map(|branch| self.elements_atom(&branch.elements, scope))
            .collect();
        match branches.len() {
            1 => branches.pop().expect("one branch"),
            _ => SeqAtom::Alt(branches),
        }
    }

    /// The elements of a branch in order. An unnamed `text` before a `"."` that something
    /// follows reads up to the last dot, as a file name's stem does: `[text "." ext]` reads
    /// `my.clip.webm` as `my.clip` and `webm`. Other separators (`s/…/…/`, `host ":" port`)
    /// keep `text` up to their first occurrence.
    fn elements_atom(&mut self, elements: &[Element], scope: &Scope) -> SeqAtom {
        let mut items: Vec<SeqAtom> = (elements.iter())
            .map(|element| self.element_atom(element, scope))
            .collect();
        let mut i = 0;
        while i + 2 < items.len() {
            if items[i] == SeqAtom::Text
                && let SeqAtom::Literal(lit) = &items[i + 1]
                && lit == "."
            {
                let stem = SeqAtom::Group(items.drain(i..i + 2).collect());
                items.insert(i, SeqAtom::plus(stem));
            }
            i += 1;
        }
        SeqAtom::Group(items)
    }

    fn element_atom(&mut self, element: &Element, scope: &Scope) -> SeqAtom {
        match &element.kind {
            ElementKind::Literal(text) => SeqAtom::lit(text.clone()),
            ElementKind::Hole(hole) if hole.rest => {
                SeqAtom::star(self.word_hole(hole_name(hole), &hole.shape, scope))
            }
            ElementKind::Hole(hole) => self.hole_atom(hole_name(hole), &hole.shape, scope),
            ElementKind::Flag(flag) => self.flag_atom(flag, &element.description, scope),
            ElementKind::Group(group) => {
                let inner = self.sequence_atom(&group.body, scope);
                match group.repeat {
                    Repeat::Once => inner,
                    Repeat::Optional => SeqAtom::opt(inner),
                    Repeat::ZeroOrMore => SeqAtom::star(inner),
                    Repeat::OneOrMore => SeqAtom::plus(inner),
                }
            }
            ElementKind::BackRef(name) => SeqAtom::BackRef(name.item.clone()),
            ElementKind::Terminator => SeqAtom::lit("--"),
        }
    }

    /// A flag inside a sequence (`[-name: glob]`): each of its spellings, then its value. A
    /// spelling with holes is a word read by a rule of its own (`-c:v`).
    fn flag_atom(&mut self, flag: &FlagSpec, description: &str, scope: &Scope) -> SeqAtom {
        let description = (!description.is_empty()).then(|| description.to_owned());
        let mut after = Vec::new();
        let mut value = None;
        let key = flag.name();
        match &flag.value {
            FlagValue::Switch | FlagValue::Glued { .. } => {}
            // `-exec: string@(command --until [";" "+"])`: a command and its arguments, every
            // word of them the command's, up to one of the words that end it.
            FlagValue::Value(ty)
                if let Some(Completion::Delegation(Delegation::Command {
                    until, lazy, ..
                })) = ty.item.completion().map(|c| &c.item)
                    && !until.is_empty() =>
            {
                let command = SeqHole::new(Some(&key), Lexeme::Free).offering(Domain::Command {
                    until: Vec::new(),
                    lazy: *lazy,
                    repeat: false,
                });
                let command = SeqAtom::Hole(self.grammar.add_hole(command));
                after.push(SeqAtom::plus(command));
                let ends = until
                    .iter()
                    .map(|word| SeqAtom::lit(word.clone()))
                    .collect();
                after.push(SeqAtom::Alt(ends));
            }
            FlagValue::Value(ty) => {
                let atom = self.word_hole(Some(&key), &ty.item, scope);
                value = Some(self.hole_id(atom));
            }
            FlagValue::Variadic(ty) => {
                after.push(SeqAtom::star(self.word_hole(Some(&key), &ty.item, scope)));
            }
            FlagValue::Words(holes) => {
                for hole in holes {
                    after.push(self.word_hole(hole_name(hole), &hole.shape, scope));
                }
            }
        }
        let spelled = if flag.is_glued() {
            let spelled = self.spelling_atom(flag, scope);
            let rule = self.grammar.anonymous(spelled);
            let word = SeqAtom::Hole(self.grammar.add_hole(SeqHole::new(None, Lexeme::Seq(rule))));
            match value {
                Some(value) => SeqAtom::Group(vec![word, SeqAtom::Hole(value)]),
                None => word,
            }
        } else {
            let mut spellings: Vec<SeqAtom> = (flag.spellings().into_iter())
                .map(|spelling| {
                    SeqAtom::Flag(self.grammar.add_flag(SeqFlag {
                        spelling,
                        value,
                        description: description.clone(),
                    }))
                })
                .collect();
            match spellings.len() {
                1 => spellings.pop().expect("one spelling"),
                _ => SeqAtom::Alt(spellings),
            }
        };
        match after.is_empty() {
            true => spelled,
            false => SeqAtom::Group(std::iter::once(spelled).chain(after).collect()),
        }
    }

    /// A hole that is one word among words: a sequence type's word is read by its rule.
    fn word_hole(&mut self, name: Option<&str>, shape: &SyntaxShape, scope: &Scope) -> SeqAtom {
        if !self.is_sequence(shape) {
            return self.hole_atom(name, shape, scope);
        }
        let rule = self.rule_of(shape, name, scope);
        SeqAtom::Hole(self.grammar.add_hole(SeqHole::new(name, Lexeme::Seq(rule))))
    }

    /// The hole `atom` is, or a new one reading it.
    fn hole_id(&mut self, atom: SeqAtom) -> HoleId {
        match atom {
            SeqAtom::Hole(id) => id,
            other => {
                let rule = self.grammar.anonymous(other);
                self.grammar.add_hole(SeqHole::new(None, Lexeme::Seq(rule)))
            }
        }
    }

    /// A named hole reading `atom` with a rule of its own, or `atom` itself when unnamed.
    fn named(&mut self, name: Option<&str>, atom: SeqAtom) -> SeqAtom {
        if name.is_none() {
            return atom;
        }
        let rule = self.grammar.anonymous(atom);
        SeqAtom::Hole(self.grammar.add_hole(SeqHole::new(name, Lexeme::Seq(rule))))
    }

    /// A hole of type `shape` inside a sequence.
    fn hole_atom(&mut self, name: Option<&str>, shape: &SyntaxShape, scope: &Scope) -> SeqAtom {
        match shape.strip_completion() {
            SyntaxShape::SequenceBuiltin(builtin) => match (name, builtin) {
                (None, SequenceBuiltin::Ws) => SeqAtom::Ws,
                (None, SequenceBuiltin::Text) => SeqAtom::Text,
                (_, SequenceBuiltin::Quoted) => self.named(name, SeqAtom::Quoted),
                (Some(_), _) => {
                    let mut hole = SeqHole::new(name, Lexeme::Free);
                    hole.domain = self.source(shape, name, scope);
                    SeqAtom::Hole(self.grammar.add_hole(hole))
                }
            },
            SyntaxShape::TypeRef(id) if let Some(rule) = self.alias_rule(*id) => match name {
                Some(_) => {
                    SeqAtom::Hole(self.grammar.add_hole(SeqHole::new(name, Lexeme::Seq(rule))))
                }
                None => SeqAtom::TypeRef(rule),
            },
            SyntaxShape::Sequence(sequence) => {
                let atom = self.sequence_atom(sequence, scope);
                self.named(name, atom)
            }
            // `list<ld>`: the comma-separated words are `ld`'s command line.
            SyntaxShape::List(inner)
                if let SyntaxShape::ExternArgv(command) = inner.strip_completion() =>
            {
                self.argv_of(name, command)
            }
            SyntaxShape::ExternArgv(command) => self.argv_of(name, command),
            // `a,b,c`: each item binds by the list's name, or its source's column. An item of a
            // sequence type is a hole read by its rule, so that its holes join within the item
            // (`bob@staging,alice@⌶` offers alice's hosts).
            SyntaxShape::List(inner) if !matches!(inner.as_ref(), SyntaxShape::Any) => {
                let item = match self.is_sequence(inner) {
                    true => {
                        let rule = self.rule_of(inner, name, scope);
                        let item = SeqHole::new(name, Lexeme::Seq(rule)).instance();
                        SeqAtom::Hole(self.grammar.add_hole(item))
                    }
                    false => self.hole_atom(name, inner, scope),
                };
                let more = SeqAtom::Group(vec![SeqAtom::lit(","), item.clone()]);
                SeqAtom::Group(vec![item, SeqAtom::star(more)])
            }
            // `k=v`: one of the fields, its value binding by its key.
            SyntaxShape::Record(fields) if !fields.is_empty() => {
                let pairs = (fields.iter())
                    .map(|(key, field_shape)| {
                        let value = self.hole_atom(Some(key), field_shape, scope);
                        SeqAtom::Group(vec![SeqAtom::lit(format!("{key}=")), value])
                    })
                    .collect();
                self.named(name, SeqAtom::Alt(pairs))
            }
            _ => {
                let (base_shape, completion) = self.shape_and_completion(shape);
                let lexeme = match (&completion, &base_shape) {
                    (Some(Completion::List(words)), _) => Lexeme::OneOf(list_words(words)),
                    (_, SyntaxShape::Int) => Lexeme::Int,
                    (_, SyntaxShape::Boolean) => Lexeme::OneOf(vec!["true".into(), "false".into()]),
                    _ => Lexeme::Free,
                };
                let mut hole = SeqHole::new(name, lexeme);
                if !matches!(completion, Some(Completion::List(_))) {
                    hole.domain = self.source(shape, name, scope);
                }
                SeqAtom::Hole(self.grammar.add_hole(hole))
            }
        }
    }

    /// A hole whose text, split at commas, is `command`'s command line.
    fn argv_of(&mut self, name: Option<&str>, command: &str) -> SeqAtom {
        let hole = SeqHole::new(name, Lexeme::Free).offering(Domain::ArgvOf {
            command: command.to_owned(),
            split: ",".into(),
        });
        SeqAtom::Hole(self.grammar.add_hole(hole))
    }

    /// The shape and completion of an ordinary type: its own, or those of the alias it names.
    fn shape_and_completion(&self, shape: &SyntaxShape) -> (SyntaxShape, Option<Completion>) {
        let mut current = shape;
        let mut completion: Option<Completion> = None;
        let mut seen = Vec::new();
        loop {
            match current {
                SyntaxShape::WithCompletion(inner, comp) => {
                    if completion.is_none() {
                        completion = Some(comp.item.clone());
                    }
                    current = inner;
                }
                SyntaxShape::TypeRef(id) => {
                    if seen.contains(id) {
                        return (SyntaxShape::String, completion);
                    }
                    seen.push(*id);
                    current = &self.working_set.get_type_alias(*id).shape;
                }
                other => return (other.clone(), completion),
            }
        }
    }

    /// What an ordinary type offers: its `@source`, else what its shape implies (paths,
    /// directories, booleans).
    fn source(&mut self, shape: &SyntaxShape, key: Option<&str>, scope: &Scope) -> Option<Domain> {
        let (base_shape, completion) = self.shape_and_completion(shape);
        if let Some(completion) = completion {
            return self.completion_domain(&completion, key, scope);
        }
        match base_shape {
            SyntaxShape::Filepath | SyntaxShape::GlobPattern => Some(Domain::Path),
            SyntaxShape::Directory => Some(Domain::Dir),
            SyntaxShape::Boolean => Some(Domain::Words(vec![
                WordItem::plain("true"),
                WordItem::plain("false"),
            ])),
            _ => None,
        }
    }

    fn completion_domain(
        &mut self,
        completion: &Completion,
        key: Option<&str>,
        scope: &Scope,
    ) -> Option<Domain> {
        let key = key.map(|k| k.trim_start_matches(['-', '+', '/']));
        Some(match completion {
            Completion::List(words) => {
                Domain::Words(list_words(words).into_iter().map(WordItem::plain).collect())
            }
            // A bare `@name`: a provider offering its only column, the one named like the
            // hole, or `value`.
            Completion::Command(decl) => Domain::Table(TableDomain {
                source: TableSource::Provider(*decl),
                column: None,
                fixed: Vec::new(),
                joins: joins(scope, key, None),
                params: self.params(*decl),
            }),
            Completion::Table(source) => {
                let column = source.column.as_ref().map(|c| c.item.clone());
                let fixed = (source.fixed.iter())
                    .map(|f| (f.column.item.clone(), f.value.item.clone()))
                    .collect();
                let joins = joins(scope, key, column.as_deref());
                let (source, params) = match &source.table {
                    TableRef::Provider(decl) => (TableSource::Provider(*decl), self.params(*decl)),
                    TableRef::Const(value) => (
                        TableSource::Const(Arc::new(table_of_value(value)?)),
                        Vec::new(),
                    ),
                    TableRef::Builtin(builtin) => return Some(builtin_domain(*builtin)),
                };
                Domain::Table(TableDomain {
                    source,
                    column,
                    fixed,
                    joins,
                    params,
                })
            }
            Completion::Builtin(builtin) => match builtin {
                BuiltinCompletion::Path { dirs: true, .. } => Domain::Dir,
                BuiltinCompletion::Path { dirs: false, .. } => Domain::Path,
                BuiltinCompletion::EnvVar => Domain::System(BuiltinTable::Env),
                BuiltinCompletion::Process => Domain::System(BuiltinTable::Processes),
                _ => return None,
            },
            Completion::Delegation(delegation) => match delegation {
                Delegation::Command {
                    until,
                    repeat,
                    lazy,
                } => Domain::Command {
                    until: (until.iter())
                        .map(|word| Terminator {
                            word: word.clone(),
                            after: None,
                        })
                        .collect(),
                    lazy: *lazy,
                    repeat: *repeat,
                },
                Delegation::ArgvOf { command, split } => Domain::ArgvOf {
                    command: command.item.clone(),
                    split: split.clone().unwrap_or_else(|| ",".into()),
                },
                Delegation::Script { .. } | Delegation::Remote { .. } => Domain::Script {
                    world: None,
                    with: Vec::new(),
                },
            },
            Completion::Ledger(ledger) => Domain::Ledger {
                name: ledger.name.item.clone(),
                op: ledger.op,
            },
        })
    }

    /// The parameters of a provider that the line binds by name: a flag by its long name or
    /// its letter (the letter alone names a short-only flag).
    fn params(&self, decl: DeclId) -> Vec<Param> {
        let signature = self.working_set.get_decl(decl).signature();
        let positionals = (signature.required_positional.iter())
            .chain(&signature.optional_positional)
            .chain(&signature.rest_positional)
            .map(|p| Param::from(p.name.as_str()));
        let flags = (signature.named.iter())
            .filter(|f| f.long != "help")
            .map(|f| match (f.long.is_empty(), f.short) {
                (true, Some(short)) => Param::from(short.to_string().as_str()),
                _ => Param {
                    name: f.long.clone(),
                    short: f.short.map(String::from),
                },
            });
        (positionals.chain(flags))
            .filter(|param| !ASKED.contains(&param.name.as_str()))
            .collect()
    }

    /// Whether a value of `shape` names the directory the rest of the call works in
    /// (`-C: directory@cwd`).
    fn names_cwd(&self, shape: &SyntaxShape) -> bool {
        matches!(
            self.shape_and_completion(shape).1,
            Some(Completion::Table(source)) if matches!(source.table, TableRef::Builtin(BuiltinTable::Cwd))
        )
    }

    /// The source text at `span`.
    fn text(&self, span: Span) -> String {
        String::from_utf8_lossy(self.working_set.get_span_contents(span)).into_owned()
    }
}

/// `...command: string@(remote destination)`: the command runs in the world the slot named
/// `destination` points to.
fn remote(domain: Domain, shape: &SyntaxShape, reading: &Reading) -> Domain {
    match (shape.completion().map(|c| &c.item), domain) {
        (
            Some(Completion::Delegation(Delegation::Remote {
                destination: Some(destination),
            })),
            Domain::Script { with, .. },
        ) => Domain::Script {
            world: (reading.slots.iter()).position(|s| s.name == destination.item),
            with,
        },
        (_, domain) => domain,
    }
}

/// The rules a group's cardinality makes of the option slots of its branches. A branch of one
/// flag stands for itself; when a branch has several, each of its flags excludes those of the
/// other branches, and the group's requirement counts any of them.
fn cardinality(repeat: Repeat, branches: &[Vec<usize>], label: &str) -> Vec<Rule> {
    let rule = |kind, slots: Vec<usize>| Rule::new(kind, slots).labelled(label);
    let all: Vec<usize> = branches.iter().flatten().copied().collect();
    // A group of one branch only groups, unless it repeats at least once.
    if branches.len() < 2 && repeat != Repeat::OneOrMore {
        return Vec::new();
    }
    if branches.iter().all(|branch| branch.len() == 1) {
        let kind = match repeat {
            Repeat::Once if all.len() > 1 => RuleKind::ExactlyOne,
            Repeat::Optional if all.len() > 1 => RuleKind::AtMostOne,
            Repeat::OneOrMore if !all.is_empty() => RuleKind::AtLeastOne,
            Repeat::ZeroOrMore if all.len() > 1 => RuleKind::Overrides,
            _ => return Vec::new(),
        };
        return vec![rule(kind, all)];
    }
    let mut rules = Vec::new();
    if matches!(repeat, Repeat::Once | Repeat::Optional) {
        for (i, branch) in branches.iter().enumerate() {
            for other in &branches[i + 1..] {
                for (&a, &b) in branch
                    .iter()
                    .flat_map(|a| other.iter().map(move |b| (a, b)))
                {
                    rules.push(rule(RuleKind::AtMostOne, vec![a, b]));
                }
            }
        }
    }
    match repeat {
        Repeat::Once | Repeat::OneOrMore => rules.push(rule(RuleKind::AtLeastOne, all)),
        Repeat::ZeroOrMore => {
            let firsts = branches.iter().filter_map(|b| b.first().copied()).collect();
            rules.push(rule(RuleKind::Overrides, firsts));
        }
        Repeat::Optional => {}
    }
    rules
}

/// The bodies of an extern's readings: the body as written, or, for each group that
/// alternates flags with positionals (`(--from-file(-f): path | filter: jq-expr)`), one body
/// per branch, since a positional cannot be ruled out by a flag the way a flag can.
fn body_variants(elements: &[Element]) -> Vec<Vec<Element>> {
    split_mixed(elements, 0, BODY_VARIANTS)
}

/// [`body_variants`] from the element at `from` on, giving at most `budget` readings: a mixed
/// group with more branches than the budget leaves is kept whole (lowered by its cardinality).
fn split_mixed(elements: &[Element], from: usize, budget: usize) -> Vec<Vec<Element>> {
    let mixed = (elements.iter().enumerate().skip(from)).find_map(|(at, element)| {
        let ElementKind::Group(group) = &element.kind else {
            return None;
        };
        let branches = &group.body.branches;
        let holds = |is: fn(&ElementKind) -> bool| {
            (branches.iter()).any(|branch| branch.elements.iter().any(|e| is(&e.kind)))
        };
        (matches!(group.repeat, Repeat::Once | Repeat::Optional)
            && branches.len() > 1
            && holds(|kind| matches!(kind, ElementKind::Hole(_) | ElementKind::Literal(_)))
            && holds(|kind| matches!(kind, ElementKind::Flag(_))))
        .then_some((at, branches))
    });
    let Some((at, branches)) = mixed else {
        return vec![elements.to_vec()];
    };
    if branches.len() > budget {
        return split_mixed(elements, at + 1, budget);
    }
    let share = budget / branches.len();
    let mut out = Vec::new();
    for branch in branches {
        let mut chosen = elements[at].clone();
        if let ElementKind::Group(group) = &mut chosen.kind {
            group.body.branches = vec![branch.clone()];
        }
        let body: Vec<Element> = (elements[..at].iter().cloned())
            .chain(std::iter::once(chosen))
            .chain(elements[at + 1..].iter().cloned())
            .collect();
        out.extend(split_mixed(&body, at + 1, share));
    }
    out
}

/// Whether an inline sequence is word-sized: it has no flags and no rests.
fn reads_one_word(sequence: &Sequence) -> bool {
    let mut one_word = true;
    sequence.visit(&mut |element| match &element.kind {
        ElementKind::Flag(_) => one_word = false,
        ElementKind::Hole(hole) if hole.rest => one_word = false,
        _ => {}
    });
    one_word
}

fn hole_name(hole: &Hole) -> Option<&str> {
    hole.name.as_ref().map(|name| name.item.as_str())
}

fn option_slot(slots: &[Slot], spelling: &str) -> Option<usize> {
    slots.iter().position(|s| {
        s.kind == SlotKind::Option && (s.name == spelling || s.short.as_deref() == Some(spelling))
    })
}

/// The columns rows are narrowed by: the keys of the declaration other than the hole's own
/// and the column offered.
fn joins(scope: &Scope, own: Option<&str>, column: Option<&str>) -> Vec<Join> {
    (scope.keys.iter())
        .filter(|k| Some(k.as_str()) != own && Some(k.as_str()) != column)
        .map(|k| Join {
            column: k.clone(),
            key: k.clone(),
        })
        .collect()
}

fn builtin_domain(builtin: BuiltinTable) -> Domain {
    match builtin {
        BuiltinTable::Cwd => Domain::Dir,
        BuiltinTable::None => Domain::Text,
        table => Domain::System(table),
    }
}

fn list_words(words: &NuCow<&'static [&'static str], Vec<String>>) -> Vec<String> {
    match words {
        NuCow::Borrowed(words) => words.iter().map(|w| (*w).to_owned()).collect(),
        NuCow::Owned(words) => words.clone(),
    }
}
