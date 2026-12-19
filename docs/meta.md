# Source transformations with `/meta`

An ordinary function can compute replacement source and extra module items.
In `@(d::getter) export struct Account { ... }`, the compiler calls
`d::getter` at compile time with the declaration as text. It then checks the
result in the module where you wrote the invocation.

**Compile trusted projects only.** Checking, dumping, running and building
can execute transformations and their C dependencies. External effects such
as file writes can persist after a failed build.

## Generate a getter

Put the following generator in `derive.lang`. It reads a [type declaration](#derive-from-a-type-declaration)
and uses the first field's name to build the getter.

```some-lang derive.lang
import /meta as m;

// The first field must have type i64.
export fn getter(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
    let decl = m::parse_type_decl(f)?;
    if (decl.is_enum || len(&decl.fields[..]) == 0) {
        return Result::Err(m::error_at(f, "expected a record with a field"));
    }
    let @getter = m::text("fn get");
    m::emit_generics(&mut getter, &decl, "");
    m::emit(&mut getter, "(v: &");
    m::emit_type_path(&mut getter, &decl);
    m::emit(&mut getter, ") -> i64 { (*v).");
    m::emit(&mut getter, &decl.fields[0].name);
    m::emit(&mut getter, " }");
    m::append([move getter])
}
```

Use the function in a sibling `main.lang`.

```some-lang
import /fmt as fmt;
import ./derive as d;

@(d::getter)
export struct Account { private id: i64; }

fn main() -> void {
    let user = Account { id: 42 };
    @(fmt::println) { get(&user) };
}
```

Run these commands from the directory containing both files.

```sh
some-lang dump expanded main.lang
some-lang run main.lang
```

```output
42
```

`m::append` keeps the `Account` declaration and adds the following function
at the end of the expanded module. It can read the private field because it
belongs to the same module as `Account`.

```text
fn get(v: &Account) -> i64 { (*v).id }
```

Try changing `id: i64` to `id: bool` and `id: 42` to `id: true`.
`dump expanded` still shows the generated entry source. Running
`some-lang check main.lang` reports a type mismatch at `@(d::getter)` and
shows `(*v).id` in the generated code. The getter still promises an `i64`.

## Inputs and results

The expression inside `@(...)` must produce a callable of type
`fn(&m::Fragment) -> Result<m::Expansion, m::Error>`. It can name an
imported function or supply a closure. There are two ways to pass input.

- At module scope, place the header before a declaration or import. The
  input includes any `export` modifier and the terminating brace or semicolon.
- At an item, expression, type or pattern position, write
  `@(transform) { ... }` or `@(transform) r#"..."#`. The fragment contains the
  interior text, including whitespace. Braces must balance outside some-lang
  strings and comments. Use the raw form for text with unmatched braces.

The compiler groups a replacement expression as one operand. The generated
expression can refer to local names in the target scope. The transformation
cannot read those locals at compile time. See the
[expression expansion example](../skills/some-lang/references/12-meta.md#121-expanding-expressions).

| Library operation | Effect |
| --- | --- |
| `m::keep()` | Preserve the input and add nothing. |
| `m::replace(f)` | Replace the current fragment with `f`. At an item site, empty text deletes the declaration. |
| `m::append(items)` | Preserve the input and add an `Array<m::Fragment>` at module scope. |
| `Result::Ok(m::Expansion { primary: Option::Some(move f), items: move extras })` | Replace the input and append items in one step. Use `Option::None` to preserve the input. |
| `Result::Err(m::error(message))` | Reject the transformation with a UTF-8 message at the header. |
| `Result::Err(m::error_at(f, message))` | Locate the error at the first available source region of `f`, falling back to the header. |
| `m::report(f, message)` | Record an error and continue the current invocation to collect more diagnostics. Any reported error rejects the result. |

## Stacking and expansion order

In `@(first) @(second) { input }`, `first` runs before `second`. The second
call receives the first call's primary output, or the original input if
`first` kept it. Intermediate text can be incomplete. The final primary
must parse as zero or more items at module scope, or exactly one expression,
type or pattern at the corresponding site. Extra items bypass the rest of
the stack and accumulate at module scope in site and header order.

The compiler processes the outermost sites in source order, one round at
a time. Each header sees the imports exposed at the start of that round,
including aliases and re-exports. For example, `@(first) import ./tools as t;`
hides the import during this round. If `first` keeps it, headers discovered
in the next round can use `t`. A site inside a declaration runs only if the
outer transformation leaves it in the output.

Each invocation runs in a fresh interpreter. Consecutive uses of the same
named transformation in one round can reuse its checked code. The imports
determine which interface implementations the header can use.
Put reusable generators in an imported module
so they can compile without the unfinished target's declarations or generic
parameters. Importing the unfinished target back from the generator creates
a cycle. A site nested inside a header expression expands in that header's
own compilation unit. Its extra items stay there.

## Choose which output to transform

Suppose `a` receives `X`, replaces it with `Y` and appends two fragments
`P` and `Q`. Choose a form based on what `b` needs to see.

| Header | Calls to `b` |
| --- | --- |
| `@(a) @(b)` | Once on `Y`, or `X` if `a` kept its input. |
| [`@(m::map_items(a, b))`](../std/meta/README.md#map_items) | Once on `P`, then once on `Q`. Each fragment can contain several declarations. |
| [`@(m::then_all(a, b))`](../std/meta/README.md#then_all) | Once on `Y`, `P` and `Q` joined with newlines. Keeping this input puts the whole group in the primary output. |

For independent rules that keep their input, use
[`@(m::derive([a, b]))`](../std/meta/README.md#derive). Both rules receive
`X`. A rule that replaces `X` makes the composition fail.

An outer site such as `@(b) { @(a) { X } }` sees the unexpanded call to
`a`. To inspect the full [`Expansion`](../std/meta/README.md#expansion-struct)
directly, write `@(|f| inspect(a(f)?))`. Here `inspect` takes an owned
`m::Expansion` and returns `Result<m::Expansion, m::Error>`.

## Fragments and source locations

A `Fragment` owns UTF-8 text and may carry source locations. Use `move` to
transfer one. The following operations use ordinary library code.

| Operation | Result |
| --- | --- |
| `m::text(data: &[u8])` | A new fragment copied from the bytes. |
| `m::from_bytes(data: Array<u8>)` | A new fragment taking ownership of the array. |
| `m::bytes(f: &Fragment)` | An immutable byte slice borrowing `f`. |
| `m::into_bytes(f: Fragment)` | The owned byte array, discarding source locations. |
| `m::slice(f: &Fragment, start: usize, end: usize)` | A copy of the half-open byte range with its origins. |
| `m::concat(parts: Array<Fragment>)` | The parts in order, preserving their origins. |
| `m::rewrite(f, span, move part)` | Replace a byte range with a fragment, preserving the source information on either side. An empty span inserts at its start. |
| `m::emit(&mut out, data)` | Append a UTF-8 byte slice as source text. |
| `m::emit(&mut out, &part)` | Append a borrowed fragment with its origins. The same part can be used again. |
| `m::emit_string(&mut out, data)` | Append one quoted some-lang string literal. Quotes, backslashes, tabs, line breaks, carriage returns and NUL bytes are escaped. |

Invalid UTF-8, invalid ranges and slicing through a code point abort.
For a loop, start with `let @out = m::text("");` and extend it with `emit`.
The getter passes the field name as a borrowed fragment. Passing
`m::bytes(&decl.fields[0].name)` would produce the same spelling but lose
the link to `id` in the original declaration. Use `emit_string` when the
generated program should receive the bytes as data, such as a SQL query.

To reject a particular field, pass its name fragment to
`m::error_at(&decl.fields[0].name, "unsupported field")`. To flag several fields,
call `m::report` for each one. For newly written text with no copied range,
the compiler points to the responsible header and can show the generated
code under `generated by`. Diagnostics, runtime traces and native debug
locations follow the source through successive rounds.

## Quoting code in a generator

`@(m::quote)` is itself a [library transformation](../std/meta/quote.lang).
It runs when the generator is compiled and expands into calls to `m::emit`.
The resulting code builds a `Fragment` when the generator runs. The
[square example](../skills/some-lang/references/12-meta.md#122-expression-precedence-and-evaluation-count)
uses `m::fresh` and `@(m::quote)` to evaluate the argument once.

Use `$name` for a local variable in the generator. The name must immediately
follow the dollar sign. Bind more complex values to locals first. Each
interpolation borrows the local, so a template can use it several times.
Dollar signs in strings, comments and the captured bodies of nested
transformations remain literal. The template adds no implicit whitespace.

| Value to interpolate | Emitted source |
| --- | --- |
| `Fragment` or `&Fragment` | Verbatim source with its original locations and fresh identities. |
| `m::expression(f)?` | A parsed expression grouped in parentheses to preserve precedence. |
| `m::ident(data)?` | One validated identifier. The returned `Ident` borrows its bytes. |
| `m::string_literal(data)` | A quoted string. `StringLiteral` borrows its bytes and escapes them when emitted. |

The [SQLite example](../tests/fixtures/meta_sql/query.lang) uses all three
of a fresh row name, checked column names and a quoted SQL string. Library
authors can support another value type `T` by implementing `m::emit` for `&T`.

The [SQL transformation](../std/sql/README.md#query) uses the same API to
translate `from … select` clauses to method calls. It preserves each clause
expression. [Column operators](../std/sql/README.md#predicate-operators)
build predicates in both clause expressions and method chains.
The [SQLite transformation](../std/sqlite/checked.md) prepares a single SQL
statement against an in-memory schema.

## Compiler services

The following services are available to expansion programs. A target
program may import a module containing such calls, but reaching them from
the target entry is an error. Calls exchange validated byte messages.
The compiler's entry wrapper manages `input()` and `finish(...)` internally.

### Identifier hygiene

`m::fresh(prefix)` returns a fragment carrying a distinct identifier identity.
The prefix accepts ASCII letters, digits and underscores. A hand-written
name with exactly the printed spelling cannot capture a fresh binding or
be captured by it. Call `fresh` once, then reuse the fragment in the
declaration and its uses. This works across appended items, stacked
transformations and later expansion rounds.

The identity belongs to the complete token. Passing the fragment to
`emit`, `concat`, `quote` or copying the entire identifier with `slice`
preserves it. Rebuilding from bytes, slicing through the name, or merging
it into a longer identifier gives ordinary lexical lookup. Identifiers
written literally in a template also use ordinary lookup at the expansion
site. Use `fresh` for internal bindings. `dump expanded` shows readable
spellings, so reparsing its text alone loses the identity information.

### Inspect tokens

`m::lex(f)?` returns a `Tokens` snapshot. Use `m::token_count(&tokens)`
and `m::token(&tokens, i)`. Each token has a `span` and a `kind` from
`TokenKind` (`Ident`, `Keyword`, `Primitive`, `Int`, `Float`, `String`,
`Fragment` or `Punct`). Use `m::span_source(f, token.span)` to copy the
original spelling. Comments and whitespace occupy gaps between tokens.
An explicit nested transformation body is a single `Fragment` token.
The lexer accepts extra ASCII punctuation for libraries implementing
their own syntax. Normal some-lang source still follows the language grammar.

`m::is_identifier(data)` checks a proposed name using this lexer.
It accepts a single binding name such as `member_id` or `Column2` and rejects
reserved words, primitive type names, the wildcard `_`, paths and surrounding
whitespace. Check names supplied by external metadata before emitting them.

## Derive from a type declaration

`m::parse_type_decl(f)?` reads exactly one struct or enum and returns a
`TypeDecl`. It owns its fragments, including their source locations. The
arrays follow declaration order.

| Member | Contents |
| --- | --- |
| `name` | The type name without generic arguments. |
| `params` | Each `TypeParam` has a `name`, the complete `declaration` including bounds, and a `has_bounds` flag. |
| `is_enum` | True for enums. Use this to distinguish empty declarations. |
| `fields` | Each struct `Field` has a `name`, a type fragment `ty`, and an `is_private` flag. Empty for enums. |
| `variants` | Each enum `Variant` has a `name` and a `payload` array of type fragments. Unit variants have an empty payload. Empty for structs. |

Match on `m::members(&decl)` for a borrowed view of the declaration.
`m::Members::Struct(fields)` supplies a `&[m::Field]` and
`m::Members::Enum(variants)` supplies a `&[m::Variant]`. The
[standard JSON derive](../std/json/derive.lang) uses these views
to generate the two cases independently.

Given `Pair<T: Copy, U>`, `m::emit_generics(&mut out, &decl, "Send")`
writes `<T: Copy + Send, U: Send>`. An empty bound keeps the declared bounds.
`m::emit_type_path(&mut out, &decl)` writes `Pair<T, U>`. Both helpers omit
the angle brackets for a type without parameters. If the bound contains
a fresh identifier, use `m::emit_generic_bounds(&mut out, &decl, &bound)`
with a fragment to preserve that identifier's identity. The JSON generator
uses this form for the fresh alias of its codec module.

## Inspect a syntax tree

`m::parse_item(f)`, `m::parse_expr(f)`, `m::parse_type(f)` and
`m::parse_pattern(f)` return `Result<m::Syntax, m::Error>`. They parse only
the supplied fragment. Nested sites appear as opaque `Expansion` nodes.
No generator runs and no type or name information is available from the
unfinished target. A caller can handle a parse error locally or use `?`
to return it.

A syntax snapshot stores nodes in preorder. Use `m::count(&tree)` and
`m::node(&tree, index)` to read a copyable `Node`. The root returned
by `m::root(&tree)` has index 0 and is its own parent. Access beyond the end aborts.

| Field | Meaning |
| --- | --- |
| `index`, `parent` | Current node and parent indices. |
| `next` | First index after this subtree. A leaf has `next == index + 1`. |
| `span` | A `Span` with half-open byte offsets `start` and `end` within the input fragment. |
| `kind` | The syntactic form, such as `m::Kind::Binary` or `m::Kind::Path`. |
| `role` | The relationship to the parent, such as `m::Role::Left`, `m::Role::Right` or `m::Role::Root`. |

Match directly on `n.kind` and `n.role`. In `a + b`, both operands have
kind `Path`. To select the second operand, use
`m::child(&tree, n, m::Role::Right)`, which returns the first matching
direct child as an `Option<Node>`. Missing roles return `Option::None`.
Use `m::source(f, n)` to copy the node's text from the same fragment.
For repeated roles such as function arguments, use
`let @items = m::children(&tree, n);` and `for (child in &mut items)`
to visit the immediate children. The iterator borrows the snapshot,
starts at `n.index + 1` and advances by each child's `next` until reaching
`n.next`.

For the `Account` declaration above, `m::parse_item` returns five nodes.
The names used by the getter occur at indices 1 and 3.

| Index | Kind | Role | Parent | `next` | Source |
| --- | --- | --- | --- | --- | --- |
| 0 | `Struct` | `Root` | 0 | 5 | `export struct Account { private id: i64; }` |
| 1 | `Name` | `Name` | 0 | 2 | `Account` |
| 2 | `PrivateField` | `Field` | 0 | 5 | `private id: i64` |
| 3 | `Name` | `Name` | 2 | 4 | `id` |
| 4 | `Primitive` | `Type` | 2 | 5 | `i64` |

For a record with several fields, jump from a field to its `next` index to
skip the name and the entire type, even when the type has nested arguments.
Check the node kind before using a fixed index. Generic parameters, for
instance, come before the first field.

| Parent kind | Children |
| --- | --- |
| `File` | Top-level declarations and imports in order. A single item is itself the root. |
| `Struct`, `Enum` | `Name`, then `Generic` parameters, then fields or variants. |
| `Generic` | `Name` followed by `Bound` nodes. The generic range includes its bounds. |
| `Field`, `PrivateField` in a struct | `Name`, then a type node. |
| `Variant` | `Name`, then one type per payload element. |
| `TypePath` | Segment names and their type arguments in order. |
| `Ref`, `MutRef`, `SliceType` | The inner type. |
| `ArrayType` | Element type followed by `Length`. |
| `Binary` | Left expression, `Operator`, right expression. |
| `Assign` | Destination, `Operator` and value. |
| `Interface` | Name, generic parameters, parameters, return type and optional `Operator` selector. |
| `Call` | Callee followed by argument expressions. An infix call lists the function path first, then its left and right operands. |

## SDK compatibility

Generators migrating from the string-based API should replace
`is_kind` calls with `match (node.kind)`, access ranges through
`node.span`, and pass `m::kind_name(node.kind)` or `m::role_name(node.role)`
to diagnostics. The [generated enums](../std/meta/kinds.lang) list the
complete vocabulary.

The compiler and SDK check protocol version 1 when a transformation
receives its input. Use a matching SDK with `--std-root`. A successful
snapshot starts with a zero byte and a little-endian 32-bit count.
Each 18-byte syntax record contains four little-endian 32-bit values
(`parent`, `next`, `start`, `end`) followed by one-byte kind and role tags.
Token records contain `start`, `end` and a token kind tag. Add new tags at
the end of the lists in [the schema generator](../tools/generate-meta-schema.py).
Run `python3 tools/generate-meta-schema.py` to regenerate both sides and
`python3 tools/generate-meta-schema.py --check` to check for drift.

## Execution and limits

Each invocation uses a fresh MIR interpreter and, for reachable C
bindings, a fresh C host. The compiler commits the result after successful
execution and cleanup. It can reuse a completed module's expanded source
within one build. Interpreter storage and C handles stay local to each call.

The compiler checks types and ownership before executing each transformation.
By default the interpreter skips the independent runtime checks for borrow
conflicts, relocation and cleanup. To compare an expansion with those checks
enabled, use `some-lang dump expanded --meta-checks main.lang`. The flag
applies to all transformations in the build, including nested headers.
Bounds checks, arithmetic failures, compiler service validation and execution
budgets apply in both modes.

For `run`, runtime ownership checks on the target program are enabled by
default. Use `some-lang run --no-run-checks main.lang` to skip them. You
can combine both flags to check only the compile-time execution.

The C host runs on the build machine, even when the final program targets
another architecture. A header inside a library can call a generator
imported from `./helper` and use the library's own CMake targets. The driver also
accepts `--c-shim`, `-I`, `-L` and `-l` during expansion. See
[project manifests](../skills/some-lang/references/13-projects.md#132-project-manifests)
for the manifest format.

| Scope | Limits |
| --- | --- |
| Compiler services per invocation | 1 MiB per request or reply, 16 MiB total traffic, 4096 extra item fragments and 64 diagnostics |
| Execution per invocation | 100 million MIR instructions, 4096 simultaneous activations and 60 seconds including C host compilation, communication, foreign calls and cleanup |
| Storage per invocation | 20 million cells allocated in total, with at most 3.2 million retained at once |
| Expansion | 32 rounds per module and 12 levels of recursive compilation |
| Whole build | 1024 invocations, 16 MiB of generated source and 64 MiB of module and wrapper snapshots |

Exceeding an execution or service budget stops expansion with a resource
limit diagnostic. Released allocations still count toward the cumulative
cell budget. During array growth, the old and new backing stores both
count toward the retained cell budget until the old one is released.
Message sizes include encoding and source locations.
A syntax tree can exceed the reply budget even when the input fits. If you
hit that limit, parse smaller fragments or inspect the input with `m::bytes`.

See [regular expression literals](../std/regex/README.md), the
[JSON guide](../std/json/README.md), the
[SQLite query generator](../tests/fixtures/meta_sql/query.lang) and the
[CRC table](../examples/metaprogramming/crc.lang) for complete examples.
