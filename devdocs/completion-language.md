# The completion language

This document is for people who work on Nushell's completion: what the language for describing
external commands is, how it is implemented, which crate owns which part, and the limits it
runs under. It describes the code as it is. Where something is not done yet, it says so under
[Remaining gaps](#remaining-gaps).

## Overview

External commands have grammars that Nushell's signature language cannot describe: `ssh
user@host:port`, `ffmpeg -c:v libx264 out.webm`, `find . ( -name '*.tmp' -o -type f ) -exec rm {} +`,
tmux's nested `#{?#{==:#{pane_current_command},vim},a,b}`, `ps aux` next to `ps -ef`, `iptables -m
state --state NEW`. Their completions also depend on each other: the codecs worth offering after
`-c:v` depend on the output file's extension, which may be to the *right* of the cursor; a
cluster id depends on `--profile`, given before the subcommand.

The completion language describes such commands with the keywords Nushell already has. There
are no new keywords:

- `extern` declares a command, its flags, positionals and readings.
- `type` (the type-alias keyword) names a *sequence*: a small grammar of literals and typed holes.
- `def` writes a *provider*: an ordinary command whose output (a list or a table) completion
  offers from.
- `const` holds a fixed table.
- `TYPE@SOURCE`, the existing completer syntax, says where a hole's values come from.

```nu
type ssh-target = [(user: string@ssh-hosts.user "@")? host: string@ssh-hosts.host (":" port: int)?]

extern ssh [
  destination: ssh-target
  -J: list<ssh-target>
  -o*: record<ControlMaster: string@[yes no ask auto autoask], Compression: bool, IdentityFile: path>
  -i*: path, -p: int, -v*
  ...command: string@(remote destination)
]
```

The same declarations drive three things: completion (what can be written at the cursor),
highlighting of the user's command lines (each piece of `bob@host:22` painted by what reads it),
and editor support while the specs are written (highlighting, completion, hover, go-to and
diagnostics for the language itself).

An extern that uses nothing of the language (only `--long(-s)`, `-s`, positionals with
ordinary types and `@completer`s) is not touched: it keeps Nushell's own completion, including
custom completers with their context argument. One reading of a command that uses the language
brings its whole family (the command, its subcommands and sections) into the new engine.

### Architecture

| Crate | Owns |
|---|---|
| `nu-completion` | The engine, independent of the rest of Nushell (it depends only on `nu-utils`). `earley.rs`: sequences parsed by an Earley chart over characters or words, keeping every reading; derivations for highlighting. `spec.rs`: the lowered IR (`Spec`, `Slot`, `Domain`, `TableDomain`, `ExternMeta`, `Rule`). `scan.rs`: reads a call's words into options, operands, tails, with spellings inferred from the declaration. `rules.rs`: cardinality (at most one, at least one, overrides). `router.rs`: routes a call to its readings and sections and answers at the cursor through the `Catalog` trait. `values.rs`: answers holes from sequences, tables and joins. `refresh.rs`: `Refresh`, `SourceKey`, `FileReads` and `TableCache` (kept rows, staleness, runs, cancellation). `highlight.rs`: cutting a call into pieces for painting. `script.rs`: word/script routing for delegated command lines. |
| `nu-parser` | Reading the language: `parse_sequence/` (`reader.rs` sequences, flags and types; `source.rs` what follows `@` and column checks; `definition.rs` extern bodies, type definitions and routes, plus the projection onto an ordinary `Signature`; `check.rs` declaration diagnostics). `extern_spec.rs` lowers the visible externs and types onto `nu_completion::Spec`s (`DeclaredExterns::of`). `flatten/sequence.rs` cuts externs and types into `FlatShape` parts for highlighting. `cursor.rs` finds what is being written when the cursor is inside a spec (`Wants::Spec`). |
| `nu-protocol` | The AST of the language (`completion_spec.rs`: `Sequence`, `Element`, `Hole`, `FlagSpec`, `ExternMeta`, `RoutePart`, `RefreshPolicy`; `Completion::{Table, Delegation, Ledger}` in `signature.rs`), the new parse errors, `Signature.extern_meta` and `.refresh`, `TypeAlias.sequence`/`.written`. On `EngineState` it holds only file-read tracing (`watch_file_reads`, `record_file_read`, used by `open`, `ls` and `glob` in `nu-command`) and a type-erased completion store shared by every clone of the engine state. |
| `nu-cli` | The `Catalog` implementation (`completions/declared.rs`: `NuCatalog`, `Families`), which runs providers and expansions; the session's `TableCache` (owned here and kept in the engine's completion store) and the bridge that runs sources through it (`completions/tables.rs`); value completions from the user's own pipeline (`completions/data.rs`); the shipped wrappers (`completions/wrappers.nu`: `sudo`, `doas`, `env`, `nice`, `nohup`, `time`, `timeout`, `watch`, `xargs`, `exec`, `strace`, `valgrind`); completing the language while it is written (`completions/language.rs`); the streaming completer (`completions/completer.rs`); the REPL highlighter's refinement of declared calls (`syntax_highlight.rs`); and the `completion why/preview/inspect/check/admit` commands (`commands/completion.rs`). |
| `nu-lsp` | Hover and go-to for the language (`language.rs`), semantic tokens for specs and for declared calls (`semantic_tokens.rs`). Completion reuses `nu-cli`'s engine; diagnostics are the parser's. |
| `nu-cmd-lang` | The attributes: `@refresh`, `@alias`, `@prefix`, `@no-terminator`, `@expand`, `@bundle`, `@at-most-one`, `@last-wins`. |
| `nu-std` | `std/completions`: `ssh-hosts` and an `ssh` extern written in the language. |

The flow for one completion request:

1. The line editor asks `nu-cli`'s completer. A call whose head has a family declared in the
   language (a user extern, or a shipped wrapper not overridden by one) is answered by the
   router; anything else goes through Nushell's usual paths.
2. `DeclaredExterns::of(working_set)` lowers every visible family that uses the language. The
   result is memoised in the engine's completion store, keyed by the counts of declarations and
   type aliases and the active overlays; a working-set delta that declares anything is lowered
   afresh.
3. The router reads the call's words (including those right of the cursor), keeps every reading
   the input has not ruled out, opens sections, and answers each hole at the cursor. Table holes
   ask the catalog, which runs providers through the `TableCache`.
4. The completer streams late rows into the open menu as runs finish.

## Concepts

### Sequences

A sequence is a bracketed list of elements. The same form is the body of an `extern` and the
right-hand side of a `type`.

| Element | Meaning |
|---|---|
| `"@"`, `'#{'` | A literal. |
| `name: TYPE`, `name: TYPE@SOURCE` | A named hole: a typed value. Its name is a key: it joins tables and binds provider parameters. |
| `TYPE`, `TYPE@SOURCE` | An anonymous hole. If it offers a table column, the column's name is its key (`int@procs.pid` keys as `pid`). |
| `( … )` | A group. |
| `( … )?` | Optional. |
| `( … )*`, `( … )+` | Repetition. |
| `a \| b` | Alternatives, inside a group or at the top of a `type` right-hand side. |
| `$name` | A back-reference: the same text an earlier hole `name` matched. |
| `ws` | Optional whitespace (for jq- or awk-style programs). In a words sequence it reads nothing. |
| `text` | One or more characters, up to the next literal that can follow it. |
| `quoted` | A quoted string. |
| a `type` name | That type's sequence. Types may refer to each other and to themselves, in any order. |

```nu
type tmux-format = [(text | "#{" tmux-expr "}")*]
type tmux-expr = string@tmux-variables
               | ["#{" tmux-expr "}"]
               | ["?" tmux-expr "," tmux-format "," tmux-format]
               | [("==" | "!=") ":" tmux-expr "," tmux-expr]

type sed-subst = ["s" d: string@["/" "|"] text $d text $d]
```

`ws`, `text` and `quoted` win over a user type of the same name inside sequences; they are not
reserved elsewhere.

**Granularity.** A sequence in a word-sized slot (a flag value, a positional, a hole inside a
word) reads the *characters* of that word. A sequence in a rest slot (`...expr: find-expr`) reads
*whole words*; a hole whose type is itself a sequence then reads the characters of its one word.
One exception: an inline sequence rest without flags or nested rests reads the characters of each
word, so `...env: [name: string@none "=" text]` reads `A=1 B=2` before a command. Flags
(`-name: glob`) may appear inside a words sequence (find expressions, ffmpeg outputs).

**How free text ends.** A hole without a fixed set of words, or `text`, ends where a literal
that can follow it at that position begins, at the end of the input, or at the cursor. It does
not begin where an item of the same chart set expects a literal or flag that the input begins
with, so `#{` is never swallowed as text. A `text` followed by `"."` reads up to the *last* dot
(`my.song.mp3` binds `ext=mp3`); other separators end it at their first occurrence. Keyword-like
literals (alphanumeric) match only at identifier boundaries. In a words sequence, free holes
yield to structure: a word the chart expects as a literal or flag is not read as free text.

**Order.** At the top level of an `extern`, flags may come in any order and positionals come in
order. Inside a `type`, a sequence is strictly ordered unless it is written as a repeated group of
alternatives, `( -a | -b: x | … )*`. Hover says which applies.

**Word sugar** (in a word slot):

- `list<T>` reads `a,b,c`. `list<CMD>`, where `CMD` is an extern, reads the comma-separated
  words as `CMD`'s own command line (`"-Wl,<args>": list<ld>`).
- `record<k: T, …>` reads `key=value`: keys complete from the record's fields, values from each
  field's type. As a rest, `...ops: record<…>` reads several such words (`dd if=a of=b`).
- Each item of a `list<T>` of a sequence type joins only within itself: in `ssh -J
  bob@staging,alice@⌶` the host offered is alice's.

**Readings in the chart.** Parsing keeps every reading at once, with no backtracking; readings
are ranked most structured first. The token under the cursor is read as a wildcard that the rest
of the input must still be able to follow, so values to the right of the cursor bind holes and
narrow what is offered at it.

### Flags in an extern

Flags are spelled the way the program spells them. This applies to `extern` only; a `def` keeps
Nushell's rules and reports the extern-only syntax as `nu::parser::extern_only_syntax`.

| Spelling | Meaning |
|---|---|
| `--long(-s)`, `--long`, `-s` | As in an ordinary signature. |
| `-exec`, `+sb`, `/MIR` | Single-dash long, plus-led and slash-led options. |
| `--[no-]track` | A negatable pair. The two override each other (last one wins); `--no-track` gives the key `track` the value `false`. |
| `--color[=]: T` | The value is optional and only `=`-attached (getopt `::`). |
| `-I*: directory` | Repeatable. Other flags are offered once, unless they sit in a `( … )*` or `( … )+` group. |
| `--files: ...path` | Several words, up to the next flag. |
| `--arg: [name: T, value: U]` | A fixed number of words. (A bracketed value whose top level is comma-separated named holes is a word list; anything else is a sequence over one word's characters.) |
| `-I<dir>: directory` | A glued value: a hole without a type of its own *is* the value, typed after `:`. `-I/usr/include`, no next word. |
| `-std=<std>: string@[c11 c17]`, `+<toolchain>: string@…`, `-<adjustment>: int` | More glued values. A glued spelling claims a word only if its rule can read it: `nice -10` is the adjustment, `nice --adj` is the start of `--adjustment`. |
| `"-c:<stream: string@[v a s d]>": string@ff-codecs.codec` | A hole with its own type is part of the flag's *name*; the type after `:` is the next word (`-c:v libvpx`). Quote spellings that contain `:` or spaces; a quoted spelling may be followed by `*`. |
| `--` (alone, in the body) | Positionals before it are read before a `--` on the line, those after it after. Each side may have its own rest. |

A hole name in a spelling (`dir`, `stream`, `toolchain`) is a key like any other.

Only the classic spellings are projected onto the Nushell `Signature` that the call parser
uses (`--long(-s)`, `--long`, `-s`, and both halves of `--[no-]x`); the others pass through as
unknown arguments. `extern --strict` with such a spelling is a parse error. Several rests are
allowed; only the first is projected. Positionals after a literal `--` are projected as
optional.

**Clustering is inferred.** The scanner tries, for each dashed word: the exact spelling; then
the longest declared glued prefix family (`-I…`, `-std=…`, `-c:…`); then a unique long-option
prefix if `@prefix` is set; then a cluster of one-letter flags. A word that starts like `/MIR`
but names no option stays an operand.

**The `--` terminator** ends options unless the extern has `@no-terminator`.

**Tails.** A rest of `string@command` (or `@(remote …)`, `@(script …)`) is where options stop:
everything from the command word on is another command line, completed and highlighted as one.
`(command --lazy)` lets the wrapper's known options still bind after the fixed positionals. A
typed optional positional before a tail binds only a word of its type, so `nice adjustment?: int`
does not eat the command. A dashed word never starts a command tail: in `sudo -e`, the reading
with `...command` rules itself out instead.

### Readings

`extern "<name>" [ … ]`: the name is a route. It is the command, then subcommand words, then
flags declared on the parent with optional literal values, then holes.

- **The same name twice** in one block or module gives two readings. Both stay live until the
  input rules one out: `ps` BSD vs UNIX syntax, `sudo` running a command vs `sudo -e` editing
  files, a `--help` reading. A module's `export extern main` may be written twice the same way.
  A nested block's extern shadows instead of adding a reading.
- **Subcommands**: `"git switch"`, `"tmux new-window"`. Parent options written before the
  subcommand route to it (`git -C repo switch`).
- **Flag-keyed sections**: `"iptables -m state"`, `"iptables -p tcp"`. The flag must be declared on
  the parent (a typo is `RouteFlagNotDeclared`). A section opens when its flag has that value; it
  stays open, and its flags join the parent's. With `@last-wins [-m]` on the parent, a later `-m`
  closes the earlier section. The literal values in section names are offered for the flag
  (`iptables -m ⌶` offers `state`).
- **Type-scoped sections**: `"ff-output -f mp4"` opens inside an instance of the type
  `ff-output` when that instance has `-f mp4`. The flag must be declared in the type's sequence.
  Sections open in every branch of the type that repeats flags.
- **Holes and `--` in a name**: `"git checkout <branch: string@git-refs.name>"` and `"git checkout --"`
  are readings of `git checkout` whose route ends in a positional, or in `--`.
- **Groups mixing flags and positionals**: `(--from-file(-f): path | filter: jq-filter)` splits the
  extern into one reading per branch. The split is bounded at 64 readings; a group with more
  branches than the remaining budget stays whole and is enforced by its cardinality.

Readings are ruled out by an unknown option, an extra word, a value its sequence cannot read, a
broken rule, or a value written elsewhere on the line (not at the cursor) that its `const` table,
or rows a provider already gave in the call's directory, does not contain. Providers are never
run to check a written value. If every reading is ruled out, all of them answer. A reading whose
joins leave nothing is dropped when another one offers something. Readings that answer alike are
merged; otherwise answers are labelled by reading (`reading 1 of 2` in `completion why`).

### Rules are cardinality

| Intent | Write |
|---|---|
| exactly one | `(--create \| --extract \| --list)` |
| at most one | `(--create(-c): string \| --detach(-d))?` |
| at least one | `(-e: string \| -f: path)+` |
| last one wins | `--[no-]track`, or `(--a \| --b)*` |
| stands alone | a second reading: `extern tar [(--help \| --version)]` |

A branch with several flags counts every one: in `((--a --b) | --c)?`, `--a` excludes `--c`
and `--c` excludes both. `@at-most-one [--oneline --format]` is sugar for overlapping conflict
sets; `@last-wins [-m]` makes a repeatable section opener replace the earlier section. Both
attributes may name only declared spellings. Every rule is labelled with its source text, so
`completion why` says `blocked=--detach by=(--create(-c): string | --detach(-d))?`.

### Attributes

| Attribute | On | Meaning |
|---|---|---|
| `@alias [neww]` | extern | Other names of a subcommand. |
| `@prefix` | extern | Unique prefixes of long options and subcommand words bind (`tmux new-w`). |
| `@no-terminator` | extern | `--` is an ordinary word. |
| `@expand PROVIDER` | extern | Expand the first word after the command through a provider (git aliases), then route the expansion. A word that is a subcommand's `@alias` is not expanded. |
| `@bundle` | extern | The first word is a bundle of letters (`tar xbf 20 archive.tar`); letters that take values take the next words, in order. |
| `@at-most-one [...]`, `@last-wins [...]` | extern | See rules above. |
| `@refresh …` | def | When a provider's rows go stale; see [Refresh](#refresh-and-the-cache). |

Extern-only attributes on a `def`, and `@refresh` on an extern, are parse errors.

### Sources

What follows `@`:

| Source | Meaning |
|---|---|
| `@[a b c]`, `@"cmd"` | A list of words, as in an ordinary signature. |
| `@$table`, `@$table.column` | A `const` table (or a `const` list of scalars). |
| `@provider`, `@provider.column` | A `def` whose output is a list or a table. |
| `@hosts` `@users` `@groups` `@signals` `@processes` `@env` | Builtin tables. A builtin name is not hidden by an extern of the same name (`string@env` inside `extern env`). |
| `@cwd` | On a `directory` hole: paths later in the call (and in its subcommands) are completed relative to it (`tar -C dir`, `git -C repo add`). |
| `@none` | No values: the hole is typed but not completed. |
| `@command`, `@(command --until [";"] --repeat --lazy)` | The rest of the line is a command line. |
| `@(argv-of CMD --split ",")` | The word is `CMD`'s command line, split at `,` (as `list<CMD>`). |
| `@(script sh)` | The word is shell code. |
| `@remote`, `@(remote destination)` | The rest is a command run on the host the hole `destination` names. |
| `@(labels NAME)`, `@(labels NAME --declare)`, `@(labels NAME --consume)` | A ledger: labels declared elsewhere on the line, minus those consumed (ffmpeg filter-graph stream labels). |

**Columns.** `@source.column` offers that column; the other columns show beside it in the menu,
`description` as the description. `@source` alone, in an extern written in the language, offers
the only column, else the column named like the hole, else `value`: a classic custom completer's
list of strings, `{value, description}` records or `{completions: …}` record work unchanged.
Lists of scalars become a `value` column; records' fields become columns; cells are coerced to
text, and a missing cell is empty.

**Fixed columns.** `@source.column(k: v, …)` keeps only rows whose `k` is `v`:
`@git-refs.name(kind: branch)`.

**Implicit joins.** A source's column named like another key of the same declaration (a hole, a
flag's long name, a flag value's source column, a record key) filters the rows to the values
written there, anywhere on the line, before or after the cursor. Equality and list membership
are one test (`ps -u alice,bob -p ⌶`). Keys compare with `-` and `_` alike. Inline sequences
join with the whole extern; a named `type`'s holes join only within its own reading; a nested
sequence at the cursor joins with every reading of the word around it. Columns the table lacks
are ignored. `completion why` prints each join (`join=ff-codecs.codec where stream=v, ext=webm rows=1`).

**Provider parameters.** Outer values reach a provider only through its parameters. A
positional or flag of the provider binds by name to a hole or option of the current reading, of
the call, or of an ancestor route (`--profile` written before `databricks clusters start`). A
provider flag binds by its long name or its short letter, so `def panes [--socket(-L): string]` is
bound by tmux's `-L`. A list parameter gets every value written, a scalar the last. A parameter
nothing in the declaration can bind is `UnboundProviderParameter`. Three parameter names are
reserved for the engine:

| Parameter | Gets |
|---|---|
| `token: record` | The word being completed (`text`, span). A provider that declares it filters its own rows: the router does not prefix-match them, and a `-`-led word reaches it. |
| `place` | The call's words and the cursor's position among them. |
| `buffer: string` | The whole line. |

Composition is ordinary Nushell: providers parse CLI output with `from json`, `parse`,
`split column`, `detect columns`, `open`, and combine with `join`. A provider's declared output
type (`: nothing -> table<name: string, kind: string>`, or `list<record<…>>`) lets the parser
check `.column` and fixed keys (`UnknownSourceColumn`) and the types of joined holes
(`JoinTypeMismatch`), and lets editors complete column names. An undeclared output is not
checked.

### Delegation

- `...command: string@command`: the rest of the line is a command line of its own, completed,
  routed and highlighted from its first word. `sudo find . -⌶` completes find.
- `(command --until [";" "+"])`: a command that ends at one of those words (find's `-exec`). In a
  type, `-exec: string@(command --until [";" "+"])` reads every word up to the terminator as the
  command's.
- `(command --until [";"] --repeat)`: a list of commands of the same head (tmux's `neww ; split-window`).
  The leading options of the line apply to each command (`tmux -L sock neww ; split-window -t ⌶`
  asks the provider with `-L sock`).
- `(command --lazy)`: the wrapper's known options still bind after its positionals.
- `list<CMD>` and `(argv-of CMD --split S)`: a word holds another command's arguments.
- `string@(script sh)`: a word of shell code.
- `string@(remote destination)`: the command runs on a remote host. Completion never offers local
  files there. The world is keyed by the `host` the destination's sequence binds (`bob@staging:22`
  is `staging`), and answers only when that destination is admitted with `completion admit`;
  otherwise the section says `world-unresolved` and falls through to the extern's fallback
  completer if it has one (std's `ssh` keeps `@complete ssh-remote`).
- `@expand PROVIDER`: the provider is handed `word` if it declares it and answers with a string, a
  list of words, a record by name, or a table of `name`/`expansion` (or its first two columns).

## Syntax reference

```text
extern NAME [ ELEMENT … ]                 NAME: "cmd sub… (FLAG VALUE?)… (<hole: T>)… (--)?"
type NAME = SEQUENCE | SEQUENCE …          or  type NAME = TYPE@SOURCE

SEQUENCE   := [ ELEMENT … ]
ELEMENT    := "literal" | name: TYPE | TYPE | ( ALT ) | ( ALT )? | ( ALT )* | ( ALT )+
            | $name | FLAG | --                                    (separated by spaces, commas or newlines)
ALT        := ELEMENT … ( | ELEMENT … )*
TYPE       := int | string | path | directory | glob | bool | …   (Nushell shapes)
            | ws | text | quoted | TYPENAME | SEQUENCE
            | list<TYPE> | list<EXTERN> | record<k: TYPE, …>
            | TYPE@SOURCE
REST       := ...name: TYPE
FLAG       := SPELLING MARKERS (: VALUE)?
SPELLING   := --long(-s) | --long | -s | -long | +x | /X | --[no-]long
            | -X<name> | -X<name: TYPE> | "QUOTED SPELLING"
MARKERS    := [=]? *?
VALUE      := TYPE | ...TYPE | [name: TYPE, …]
SOURCE     := [words] | "cmd" | $const(.col)? | provider(.col)?((k: v, …))?
            | hosts | users | groups | signals | processes | env | cwd | none
            | command | remote
            | (command --until [..] --repeat --lazy) | (argv-of CMD --split S)
            | (script SH) | (remote HOLE) | (labels NAME --declare|--consume)
```

| Attribute | Arguments |
|---|---|
| `@refresh` | `once`, `live`, a duration (`30sec`), `--watch [paths]`; a duration and `--watch` combine. `live --watch` is an error. |
| `@alias` | `[names]` |
| `@expand` | a provider |
| `@at-most-one`, `@last-wins` | `[spellings]` |
| `@prefix`, `@no-terminator`, `@bundle` | none |

`type` right-hand sides are in the language when they start with `[`, have a top-level `|`, or
contain `@` (outside quotes), or name another sequence type. A `type` that is a single `T@source`
keeps `T`'s shape and lends its source to `def` parameters of that type. Sequence types are
predeclared, so they may be used above their definition and may be mutually recursive; ordinary
aliases keep declare-before-use. `type x = a | b` spanning several lines with leading `|` is one
statement.

Declaration diagnostics (all errors): `UnknownSourceColumn`,
`JoinTypeMismatch`, `RouteFlagNotDeclared`, `UnboundProviderParameter`, `AdjacentText` (`text text`),
`InvalidSequence` (malformed sequences and spellings, such as a `$name` or `(remote NAME)` naming
no hole, an unknown `(…)` source form, or a glued spelling hole with no type), and
`ExternOnlySyntax` on a `def` that uses any of the above.

## Examples

Each block below parses as written. `⌶` marks the cursor; `→` shows what is offered. Inside
Nushell, `(`, `{}`, `;` and `#` are Nushell's own syntax, so the user writes `'('`, `'{}'`, `';'` and
`'#{…}'`; the extern reads the quoted words like any others.

### ssh

```nu
def ssh-hosts []: nothing -> table<user: string, host: string> {
  open ~/.ssh/config | lines | parse --regex '^\s*Host\s+(?<host>[^*\s]+)' | insert user $env.USER
}
type ssh-target = [(user: string@ssh-hosts.user "@")? host: string@ssh-hosts.host (":" port: int)?]
extern ssh [
  destination: ssh-target
  -J: list<ssh-target>
  -o*: record<ControlMaster: string@[yes no ask auto autoask], Compression: bool, IdentityFile: path>
  -i*: path, -p: int, -v*
  ...command: string@(remote destination)
]
```

```text
ssh alice@⌶                    → hosts with user alice
ssh ⌶                          → users and hosts (either may begin the word)
ssh -o Contr⌶                  → ControlMaster=
ssh -o ControlMaster=a⌶        → ask auto autoask
ssh -J bob@staging,alice@⌶     → alice's hosts (each list item joins within itself)
ssh -o Compression=yes -p 22 -⌶ → -o again, but not -p
ssh bob@staging:22 git ch⌶     → git's subcommands from its extern, no local files,
                                 once `completion admit staging` (world keyed by host)
```

### tmux: formats, targets, command lists

```nu
def tmux-variables [] { [pane_current_command pane_id session_name window_index window_name] }
type tmux-format = [(text | "#{" tmux-expr "}")*]
type tmux-expr = string@tmux-variables
               | ["#{" tmux-expr "}"]
               | ["?" tmux-expr "," tmux-format "," tmux-format]
               | [("==" | "!=") ":" tmux-expr "," tmux-expr]

def tmux-panes [--socket(-L): string] {
  let socket = if $socket != null { [-L $socket] } else { [] }
  ^tmux ...$socket list-panes -a -F "#{session_name}\t#{window_index}\t#{pane_index}\t#{pane_title}"
  | lines | split column "\t" session window pane description
}
type tmux-target = [session: string@tmux-panes.session (":" window: string@tmux-panes.window ("." pane: string@tmux-panes.pane)?)?]

@prefix
extern tmux [-L: string, ...commands: string@(command --until [";"] --repeat)]
@alias [neww]
extern "tmux new-window" [-d, -t: tmux-target, -F: tmux-format]
extern "tmux split-window" [-h, -t: tmux-target]
```

The `["#{" tmux-expr "}"]` branch is what lets a condition be a nested format: `#{?#{==:…},a,b}`.

```text
tmux neww -F "#{?#{==:#{pane_c⌶"     → pane_current_command
tmux neww -t work:⌶                  → windows of session work
tmux new-w -⌶                        → -F -d -t            (@prefix)
tmux neww -d ';' split-window -⌶     → -h -t
tmux -L sock neww ';' split-window -t ⌶ → sessions of socket sock
```

### find

```nu
type find-expr = [find-term (("-o" | "-a")? find-term)*]
type find-term = ["!" find-term] | ["(" find-expr ")"] | [-name: glob] | [-type: string@[f d l]]
               | [-newer: path] | [-exec: string@(command --until [";" "+"])] | [-print] | [-delete]
extern find [...start: path, ...expr: find-expr]
```

```text
find . -ty⌶                          → -type
find . -type ⌶                       → d f l
find . '(' -name x -o -⌶             → -delete -exec -name -newer -print -type
find . -exec l⌶                      → commands (the rest up to ';' or '+' is a command line)
find . -exec ls ';' -⌶               → find's expression again, -o included
```

### ffmpeg: codecs joined with the output file

```nu
@refresh once
def ff-encoders [] {
  ^ffmpeg -hide_banner -encoders | lines | skip until {|l| $l =~ '^ -+$' } | skip 1
  | parse --regex '^ (?<k>[VAS])\S+ (?<codec>\S+)\s+(?<description>.*)$'
  | insert stream {|r| {V: v, A: a, S: s} | get $r.k } | reject k
}
const ff_containers = [[ext codec]; [webm libvpx-vp9] [webm libopus] [mp4 libx264] [mp4 aac] [mp3 libmp3lame]]
@refresh once
def ff-codecs []: nothing -> table<ext: string, stream: string, codec: string, description: string> {
  ff-encoders | join $ff_containers codec
}

extern "ff-output -f mp4" [-movflags: string@[faststart frag_keyframe]]
type ff-output = [
  ("-c:<stream: string@[v a s d]>": string@ff-codecs.codec | -f: string@[mp4 webm mp3])*
  out: [text "." ext: string@ff-codecs.ext]
]
extern ffmpeg [-i*: path, -y, ...outputs: ff-output]
```

```text
ffmpeg -i in.mkv -c:⌶                  → a d s v
ffmpeg -i in.mkv -c:v ⌶ out.webm       → libvpx-vp9      (stream=v, ext=webm from the right)
ffmpeg -i in.mkv -c:a ⌶ my.song.mp3    → libmp3lame      (text reads to the last dot)
ffmpeg -i in.mkv out.⌶                 → mp3 mp4 webm
ffmpeg -i in.mkv -f mp4 -mov⌶          → -movflags       (section scoped to this output)
ffmpeg -i in.mkv -f webm -mov⌶         → nothing
```

### git: refs, rules, aliases, the `--` reading

```nu
@refresh --watch [.git/HEAD .git/refs .git/packed-refs]
def git-refs []: nothing -> table<name: string, kind: string, description: string> {
  ^git for-each-ref --format '%(refname:short)%09%(refname)%09%(subject)'
  | lines | split column "\t" name ref description
  | insert kind {|r|
      if ($r.ref | str starts-with refs/heads/) { 'branch' } else if ($r.ref | str starts-with refs/tags/) { 'tag' } else { 'remote' }
    }
  | select name kind description
}
def git-aliases [] {
  ^git config --get-regexp '^alias\.' | lines | parse 'alias.{name} {expansion}'
}

@expand git-aliases
extern git [-C: directory@cwd, --version]
extern "git switch" [branch?: string@git-refs.name(kind: branch), (--create(-c): string | --detach(-d))?, --[no-]track(-t)]
extern "git checkout" [branch?: string@git-refs.name, --force(-f)]
extern "git checkout --" [...files: path]
```

```text
git switch ⌶            → branches only (fixed column kind: branch)
git checkout ⌶          → branches, tags and remotes; or, after `--`, files
git co m⌶               → refs, through the alias co = checkout
git -C repo switch d⌶   → refs of repo
git switch -c x --⌶     → --no-track --track      (--detach is blocked by the group)
```

The rows are kept until `.git/HEAD`, a file under `.git/refs`, or `.git/packed-refs` changes,
relative to the directory the provider ran in.

### iptables: flag-keyed sections

```nu
def ipt-chains [] { [[table chain]; [filter INPUT] [filter OUTPUT] [nat PREROUTING]] }
extern iptables [--table(-t): string@ipt-chains.table, --append(-A): string@ipt-chains.chain, --match(-m)*: string, --protocol(-p): string]
extern "iptables -m state" [--state: list<string@[NEW ESTABLISHED RELATED INVALID]>]
extern "iptables -m comment" [--comment: string]
extern "iptables -p tcp" [--dport: int, --sport: int]
```

```text
iptables -t nat -A ⌶                   → PREROUTING          (joined by --table)
iptables -m ⌶                          → comment state       (from the section names)
iptables -m state --state NEW,⌶        → ESTABLISHED INVALID NEW RELATED
iptables -p tcp --dp⌶                  → --dport
iptables --dp⌶                         → nothing
iptables -m state -m comment --⌶       → --state and --comment (with @last-wins [-m]: --comment only)
```

### ps: two readings

```nu
def procs [] {
  ^ps -axo pid=,user=,comm= | lines | str trim | parse --regex '(?<pid>\d+)\s+(?<user>\S+)\s+(?<name>.*)'
}
extern ps [-e, -f, -u: list<string@procs.user>, -p: list<int@procs.pid>]
extern ps [bundle: [(string@[a u x e f l w])+], ...pids: int@procs.pid]
```

```text
ps -u alice -p ⌶        → alice's pids             (UNIX reading; -u joins by user)
ps -u alice,bob -p ⌶    → alice's and bob's pids
ps aux ⌶                → every pid                (BSD reading)
ps au⌶                  → x and the other letters
ps -⌶                   → -e -f -p -u              (completion why: reading 1 of 2)
```

### jq: a parameter bound right of the cursor

```nu
def jq-keys [file?: path] { if $file == null { [] } else { open $file | columns | wrap key } }
type jq-filter = [ws "." key: string@jq-keys]
extern jq [--raw-output(-r), filter: jq-filter, file?: path]
```

```text
jq .⌶ data.json         → the keys of data.json   (file binds the provider's parameter)
jq -r .⌶ 'other.json'   → the keys of other.json
```

`open` is traced, so the rows stay fresh until `data.json` changes.

### databricks: a JSON provider joined by `--profile`

```nu
def dbx-profiles [] { open ~/.databrickscfg | lines | parse '[{name}]' }
def dbx-clusters [--profile: string]: nothing -> table<cluster_id: string, cluster_name: string, state: string> {
  let profile = if $profile != null { [--profile $profile] } else { [] }
  ^databricks clusters list --output json ...$profile | from json | select cluster_id cluster_name state
}
extern databricks [--profile(-p): string@dbx-profiles.name, --output(-o): string@[text json]]
extern "databricks clusters start" [cluster_id: string@dbx-clusters.cluster_id(state: TERMINATED)]
```

```text
databricks -p ⌶                                → profiles
databricks --profile work clusters start ⌶     → terminated clusters of profile work
databricks -p work clusters start ⌶            → the same (bound through the short flag)
```

The provider runs an external command, so without `@refresh` its rows are fresh for 2 seconds,
then shown stale while they are fetched again.

### cargo: `+toolchain`

```nu
def cargo-toolchains [] { ^rustup toolchain list | lines | parse --regex '^(?<value>\S+)' }
def cargo-bins [] {
  ^cargo metadata --format-version 1 --no-deps | from json
  | get packages.targets | flatten | where ("bin" in $it.kind) | select name
}
extern cargo [+<toolchain>: string@cargo-toolchains, --verbose(-v)]
extern "cargo run" [--bin: string@cargo-bins.name, --release]
```

```text
cargo +n⌶                     → toolchains starting with n
cargo +nightly run --bin ⌶    → the package's binaries
cargo -⌶                      → --verbose -v
```

### kubectl: `kind/name`

```nu
def kube-resources [--namespace: string] {
  let namespace = if $namespace != null { [--namespace $namespace] } else { [] }
  ^kubectl get all --output json ...$namespace | from json | get items
  | each {|item| {kind: ($item.kind | str downcase), name: $item.metadata.name} }
}
type kube-ref = [kind: string@kube-resources.kind "/" name: string@kube-resources.name]
extern kubectl [--namespace(-n): string@[default kube-system]]
extern "kubectl get" [resource: kube-ref]
```

```text
kubectl get ⌶                     → kinds
kubectl get pod/⌶                 → pod names           (joined by kind in the same word)
kubectl -n kube-system get pod/⌶  → pods of kube-system (namespace binds the parameter)
```

### dd: a record rest

```nu
extern dd [...ops: record<if: path, of: path, bs: string@[512 1K 4M], status: string@[none noxfer progress]>]
```

```text
dd ⌶                → bs= if= of= status=     (inserted without a trailing space)
dd if=x status=⌶    → none noxfer progress
```

### env: assignments before a command

The shipped `env` wrapper reads an optional lone `-` (an empty environment, as `-i`) and
`NAME=value` words before its command:

```nu
extern env [
  ("-")?
  ...env: [name: string@none "=" text]
  --unset(-u): string@env
  --chdir(-C): directory@cwd
  ...command: string@command
]
```

```text
env HOME=1 git ch⌶    → git's subcommands (the command starts at git)
env -u ⌶              → environment variables
env -i - A=1 gi⌶      → programs
env -⌶                → env's options and the lone -  (a literal spelled with a dash is
                        offered only once a dash is typed)
```

## Editor support

### Highlighting specs

`flatten/sequence.rs` cuts an extern's name and body, a `type`'s right-hand side and the extern
attributes into existing `FlatShape`s, so themes need no new keys:

| Part | Shape |
|---|---|
| a literal, a route's words, a section's flag value, a column, a fixed `(k: v)` | `String` |
| a flag's spelling (with its quotes) and short form, a route's flags, `--` | `Flag` |
| `\|` between alternatives | `Pipe` |
| `? * +` after a group, `[no-]`, `[=]`, a flag's `*`, the `@` of a source | `Operator` |
| `$name` | `Literal` |
| a provider after `@` | `InternalCall` |
| a `const` table `@$t` | `Variable` |
| a builtin source, a `(command …)` form's head | `Keyword` |
| the words of `@[a b]` | `String`, the brackets `List` |
| everything else: brackets, names, colons, types | `Signature` |

The parts are sorted, do not overlap, and cover the expression. The `Signature` parts are what
the REPL already cuts into names, types and operators. `def` signatures are unchanged.

### Highlighting command lines

When the REPL highlights a line, each call whose head has a declared family (an external call,
or a known extern) is routed the way completion routes it, and each of its words is cut by what
reads it (`nu_completion::highlight`):

- route words and nested command names (`find` in `sudo find`, `rm` in `-exec rm '{}' +`) are
  painted as commands;
- option spellings, glued spellings' leading literals (`-c:`, `-Wl,`) and sequence flags as
  flags; an attached value's `=` as an operator;
- alphanumeric sequence literals (`-o`, `if=`) as keywords, punctuation literals (`@`, `:`, `#{`,
  `,`, `!`), `--` and command terminators (`;`, `+`) as operators;
- holes' values by type (string, int, bool, path, directory);
- unnamed free text and `text` stay unpainted.

Pieces are mapped inside quotes, so `'#{?#{==:#{pane_current_command},vim},a,b}'` is painted inside
its quotes, and the bracket pairs a sequence writes (`#{`…`}`, find's `'('`…`')'`) are added to the
REPL's matching-bracket pairs.

The pass is syntax only. The catalog it gets forwards families and nothing else, so no provider,
expansion, kept-rows lookup, world lookup or system table is consulted, and no user code runs.
Each call has a 5 ms budget (`highlight::BUDGET`), checked inside the Earley chart every 1024
items; past it the call keeps the colouring it would have without declarations. Only one reading
is painted: the first that what is written does not rule out (checked against `const` tables
only). On a line being typed, words past what parses are left alone, and an unclosed bracket
pairs with nothing.

### Completion while writing specs

The cursor reader (`nu_parser::cursor`, `Wants::Spec(SpecPart)`) recognises positions inside an
extern body, an extern name or a `type` right-hand side, and `nu-cli`'s `completions/language.rs`
answers them:

| At | Offers |
|---|---|
| `string@git-r⌶` | custom commands and builtin sources; `@$mo⌶` offers `const` tables |
| `string@git-refs.⌶` | the provider's declared output columns, or a `const` table's columns |
| `string@git-refs.name(k⌶` | the same columns, as keys to fix |
| `string@$modes.name(kind: ⌶` | the values of that column of a `const` table |
| `extern "iptables -⌶` | the parent's flags, over all its readings |
| `[to: ssh-t⌶`, `list<ssh-⌶` | type names: builtin shapes, `ws`/`text`/`quoted`, visible aliases |

### LSP

- **Hover** on a type shows its written right-hand side with referenced aliases expanded once,
  whether it reads characters or words, and whether it is ordered or any-order. On a source: its
  kind, its `table<…>` schema, the offered column and fixed cells, and the joins inferred (the
  declaration's keys that are also columns). On a route: subcommand, section and what opens it,
  or type section. On a flag: its spellings and markers.
- **Go to definition** from a source to the provider or `const`, from a type name to its `type`
  statement, from a section's flag to the parent's spelling.
- **Semantic tokens**: extern and type statements emit their flattened parts (FUNCTION,
  PARAMETER, STRING, OPERATOR, KEYWORD, VARIABLE); declared calls emit the same pieces as the REPL
  (commands and subcommands FUNCTION, flags PARAMETER, keywords KEYWORD, operators OPERATOR, ints
  NUMBER, other values STRING). Tokens are sorted and overlaps dropped (first wins) before delta
  encoding.
- **Diagnostics** are the parser's language errors listed under the syntax reference.

## Refresh and the cache

Providers and value completions share one cache, the session's `TableCache`, owned by `nu-cli`
and kept in the engine state's completion store, so the line editor and the `completion` commands
see the same rows.

**Keys.** A source is kept by `SourceKey`: what it is (the provider's name plus a hash of its body
and parameter names and shapes, or `pipeline <text>` for a value completion), the values bound to
its parameters (and, for providers that declare `token`, `place` or `buffer`, what those hold),
the directory it runs in (the call's `@cwd` directory, else the working directory), and a
signature of the environment (string and list variables, hashed order-independently, minus `PWD`,
`OLDPWD`, `CMD_DURATION_MS` and `LAST_EXIT_CODE`; plus the config epoch).

**Policies** (`Refresh`):

| `@refresh` | Policy |
|---|---|
| `once` | Kept until the key changes. |
| `live` | Never kept from one request to the next; a run serves only the requests that wanted it. |
| `30sec` | Stale that long after it was fetched. |
| `--watch [paths]` | Stale when one of the paths changes (relative to the directory the provider ran in). May be combined with a duration. |

Without `@refresh`, a provider whose body (looked through custom commands four deep) only
computes, uses constants, or reads with `open`, `ls` and `glob` is `once`; anything that runs an
external command or a builtin that reads the system rather than files (`ps`, `sys`) gets a 2 s
time-to-live. `const` tables never change until the declarations are reloaded.

**Traced reads.** While a source runs, `open` records each file, `ls` the directory it lists (or
each pattern's glob-free base), `glob` its base. Plain reads stamp shallowly (a directory's own
entries); `**` or `*/x` globs and `--watch` paths stamp deeply, at most 2048 entries. A change to a
stamped file makes the rows stale under every policy. A run that reads more than 64 files is not
traced at all and gets the 2 s time-to-live. Stamps are taken and checked outside the cache's lock.
Tracing costs nothing outside completion runs.

**States.** A lookup finds the rows `Fresh`, `Stale`, or `Missing` (and `Live` rows are reported
as such):

- fresh rows are offered at once;
- stale rows are offered at once while a background run fetches them again (`refreshing`);
- missing rows start a run that the request waits 100 ms for. Past that, the request is answered
  without them, the run goes on, and the completer answers again when it finishes (up to four
  more times per request, looking for a newer request every 50 ms), so late rows stream into the
  open menu.

A failure is asked again after 2 s at the latest. `completion why`, `preview` and `inspect`, and
blocking completion from scripts, are patient: they wait up to 10 s.

**Runs.** One run per key at a time, each on its own thread, at most 32 provider evaluations at
once. A shared deadline thread stops runs past 10 s (`RUN_LIMIT`). Each lookup belongs to a
request: the line editor's requests supersede each other, and when a new one begins, runs that
no newer editor request wants and no script request waits for are cancelled through the
interrupt signal of the evaluation. Script requests never cancel anything. Up to 256 sources are
kept; the least recently used goes first. Provider values are clipped like value-completion
data.

**`completions.cache_size = 0`** keeps nothing across requests: every source behaves as `live`.

**Value completions** (`ls | where name == ⌶`, `open data.json | get ⌶`, `$rows | where type ==
⌶` after `let rows = (ls)`) use the same cache with the user's own pipeline as the provider. Since
nothing asked for it to run, the pipeline is vetted on its parse first: only builtins on an
allow-list, aliases and custom commands looked through to bodies held to the same rule, no
closures, external commands, redirections or assignments, `open` of one local file of a literal
name under 1 MiB, and the `Purity` the parser computes. The run is bounded (2000 rows, 100 000
cells) and its policy comes from the same rules as a provider's, so `ls | where name == ⌶` sees a
new file and `open data.json | get ⌶` sees rewritten keys.

## Contracts and limits

| Limit | Value | Where |
|---|---|---|
| Highlighting one call | 5 ms, then today's colouring | `highlight::BUDGET` |
| Foreground wait for a missing source | 100 ms (10 s for scripts and the `completion` commands) | `tables::FOREGROUND`, `host::budget` |
| A source run in all | 10 s | `tables::RUN_LIMIT` |
| Untraced, failed or external-command sources | fresh for 2 s | `tables::UNTRACED_TTL` |
| Concurrent provider evaluations | 32 | `declared::PROVIDER_LIMIT` |
| Kept sources | 256, LRU | `refresh::CAPACITY` |
| Traced reads per run | 64, else untraced | `refresh::TRACED_READS` |
| Entries stamped per watched directory | 2048 | `refresh::DIRECTORY_ENTRIES` |
| Streamed re-answers per request | 4, polled every 50 ms | `completer::STREAMED`, `STREAM_SLICE` |
| Readings from mixed groups | 64 per extern | `extern_spec::BODY_VARIANTS` |
| Readings reported per parse or candidate | 32 | `earley::MAX_READINGS` |
| Chart items per parse | 200 000, then `Overflow` | `earley::MAX_ITEMS` |
| Input per parse | 4096 bytes of a word, or words of a line | `earley::MAX_INPUT` |
| Rows of a table | 4096 | `table::MAX_ROWS` |
| Nested command lines | 8 deep | `router::MAX_DEPTH` |
| Provider bodies inspected for the default policy | 4 deep | `tables::BODIES` |

Contracts:

- Providers should be read-only. Completion runs a provider named by an extern without asking,
  as custom completers are run; it may run it on any keystroke, cancel it, or run it again in the
  background. Use `@refresh` to bound how often.
- Highlighting never runs a provider, an expansion, a system lookup or any other user code, and
  never reads the cache.
- Values written elsewhere on the line are checked only against `const` tables and rows a
  provider already gave (read without touching the LRU order or starting a run). Tables with
  parameters or without a column are never checked.
- Completion never offers local files for a remote command, and answers a remote world only for
  an admitted destination.
- An extern family that uses nothing of the language keeps Nushell's own completion. A
  language extern of the same head replaces a shipped wrapper. The shipped wrappers are lowered
  once per process against a default engine, independent of any session.

## Debugging

| Command | Shows |
|---|---|
| `completion why <line> --cursor N` | Line by line: the readings (`reading 1 of 2`), sections opened, the joins applied with row counts, rules that blocked flags and by which group, the verdict of each section (`no-match`, `join-empty`, `refreshing`, `world-unresolved`, deferred paths or command lines), and `source: <provider> (fresh\|stale\|refreshing\|live)`. |
| `completion preview <line> --cursor N` | Each offer and the line it would produce, with its source's refresh state. |
| `completion inspect <line> --cursor N` | A record: `matched`, `offers` (value, insert, description, replace range), `sections` (owner, part, verdict, count, notes, source, refresh), and `cache`: every kept source with freshness, policy, age and watched files. |
| `completion check` | Every extern written in the language, each reading lowered (slots, rules), and every kept source with its refresh summary. |
| `completion admit <destination> [world] [--deny]` | Map a remote destination to a completion world, or deny it. |

All of them read the whole line, including text right of the cursor, as the line editor does.
They run as script requests: they wait for sources and never cancel the line editor's runs.

```nu
completion why 'ffmpeg -i in.mkv -c:v  out.webm' --cursor 22
completion inspect 'git switch ' | get cache
```

## Remaining gaps

- **Reads of external commands are not traced.** A provider that runs `^git` or `^kubectl` is
  fresh for 2 s unless it says `@refresh`; `--watch` is the way to tie it to files.
- **No prefetch.** Sources are run when a request needs them, never ahead of time.
- **Bare `@completer` in a classic extern** keeps Nushell's custom completer path, which does not
  go through the table cache.
- **`hide` does not invalidate the lowered externs.** The memo is keyed by declaration and alias
  counts and active overlays; hiding a command changes visibility without changing any of these.
- **Highlighting paints one reading**: the first that what is written does not rule out, by
  syntax and `const` tables only. Values are not checked against provider rows.
- **Script and remote tails paint only their command word.** A lazy command's known wrapper
  options inside its tail are painted as words of the nested command.
- **A line using an `@expand` alias is not painted** (expansion would run a provider).
- **Double-quoted words with escapes** are read raw when highlighting (positions are right; escapes
  are treated as text).
- **Nushell's own syntax** (`(`, `{}`, `;`, `#`) must be quoted in command lines. A bare `{}` is a
  record expression and is painted by Nushell, not by the extern.
- **`@prefix`** applies to long options and subcommand words, not to short options.
- **Semantic tokens for specs** are emitted for single-line extern and type statements only.
- **All language diagnostics are errors**; there are no warnings yet.
- **The `sudo` terminal rule**: options such as `-e`, `-K`, `-v`, `-V` are modelled as a second
  reading and a `"sudo -e"` section, which covers `sudo -e file`; other wrappers with options that
  end the command tail need the same treatment by hand.
