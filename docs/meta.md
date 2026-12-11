# Source transformations with `/meta`

An ordinary function can compute replacement source and extra module items.
In `@(d::getter) export struct Account { ... }`, the compiler calls
`d::getter` at compile time with the declaration as text. It then checks the
result in the module where you wrote the invocation.

**Compile trusted projects only.** Checking, dumping, running and building
can execute transformations and their C dependencies. External effects such
as file writes can persist after a failed build.

## Generate a getter

Put the following generator in `derive.lang`. It reads the record and field
names from the [syntax tree](#inspect-a-syntax-tree) and uses them to build
the getter.

```rust
import /meta as m;

// Add a getter for the first field of a non-generic record with an i64 field.
export fn getter(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
    let tree = m::parse_item(f)?;
    if (!m::is_kind(m::node(&tree, 0), "Struct") || m::count(&tree) < 5) {
        return Result::Err(m::error_at(f, "expected a record with a field"));
    }
    let field = m::node(&tree, 2);
    if (!m::is_kind(field, "Field") && !m::is_kind(field, "PrivateField")) {
        return Result::Err(m::error_at(f, "expected a non-generic record"));
    }
    let record_name = m::source(f, m::node(&tree, 1));
    let field_name = m::source(f, m::node(&tree, 3));
    let getter = m::concat([
        m::text("fn get(v: &"), move record_name, m::text(") -> i64 { (*v)."),
        move field_name, m::text(" }")
    ]);
    m::append([move getter])
}
```

Use the function in a sibling `main.lang`.

```rust
import ./derive as d;

@(d::getter)
export struct Account { private id: i64; }

fn main() -> void {
    let user = Account { id: 42 };
    print_i64(get(&user));
}
```

Run these commands from the directory containing both files.

```sh
some-lang dump expanded main.lang
some-lang run main.lang   # prints 42
```

`m::append` keeps the `Account` declaration and adds the following function
at the end of the expanded module. It can read the private field because it
belongs to the same module as `Account`.

```rust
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

The compiler groups a replacement expression as one operand. This program
prints `42` because the multiplication becomes `2 * (base + 1)`.

```rust
import /meta as m;

fn main() -> void {
    let base = 20;
    let answer = 2 * @(|f| m::replace(m::text("base + 1"))) {};
    print_i64(answer);
}
```

The closure emits the spelling `base`. The generated expression resolves
that name in `main`. Reading the value of `base` inside the closure itself
would fail because the target's locals are unavailable during expansion.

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

Each header compiles separately. Its imports determine which interface
implementations it can use. Put reusable generators in an imported module
so they can compile without the unfinished target's declarations or generic
parameters. Importing the unfinished target back from the generator creates
a cycle. A site nested inside a header expression expands in that header's
own compilation unit. Its extra items stay there.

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

Invalid UTF-8, invalid ranges and slicing through a code point abort.
When copying input, use `m::slice` or `m::source` to preserve its location.
For example, the getter copies the field name with `m::source`. Calling
`m::text(m::bytes(&field_name))` would produce the same spelling but lose
the link to `id` in the original declaration.

To reject a particular field, pass its name fragment to
`m::error_at(&field_name, "unsupported field")`. To flag several fields,
call `m::report` for each one. For newly written text with no copied range,
the compiler points to the responsible header and can show the generated
code under `generated by`. Diagnostics, runtime traces and native debug
locations follow the source through successive rounds.

## Compiler services

The following services are available to expansion programs. A target
program may import a module containing such calls, but reaching them from
the target entry is an error. Calls exchange validated byte messages.
The compiler's entry wrapper manages `input()` and `finish(...)` internally.

`m::fresh(prefix: &[u8])` returns a fragment spelling a fresh identifier.
The prefix accepts ASCII letters, digits and underscores. Names are distinct
across cooperating generators in one build. They can still collide with
user declarations, and all generated identifiers follow ordinary lookup.
If a helper declaration and an expression both need the same name, call
`m::fresh` once and reuse the spelling in both fragments.

### Inspect a syntax tree

`m::parse_item(f)`, `m::parse_expr(f)`, `m::parse_type(f)` and
`m::parse_pattern(f)` return `Result<m::Syntax, m::Error>`. They parse only
the supplied fragment. Nested sites appear as opaque `Expansion` nodes.
No generator runs and no type or name information is available from the
unfinished target. A caller can handle a parse error locally or use `?`
to return it.

A syntax snapshot stores nodes in preorder. Use `m::count(&tree)` and
`m::node(&tree, index)` to read a copyable `Node`. The root is index 0
and is its own parent. Access beyond the end aborts.

| Field | Meaning |
| --- | --- |
| `index`, `parent` | Current node and parent indices. |
| `next` | First index after this subtree. A leaf has `next == index + 1`. |
| `start`, `end` | Half-open byte range within the input fragment. |
| `kind` | Name of the syntactic form, a byte slice borrowing the snapshot. |

Use `m::is_kind(n, "Struct")` to test a label and `m::source(f, n)` to
copy the node's text from the same fragment. Iterate immediate children
by starting at `n.index + 1` and advancing by each child's `next` until
reaching `n.next`.

For the `Account` declaration above, `m::parse_item` returns five nodes.
This is why the getter reads indices 1 and 3 for the two names.

| Index | Kind | Parent | `next` | Source |
| --- | --- | --- | --- | --- |
| 0 | `Struct` | 0 | 5 | `export struct Account { private id: i64; }` |
| 1 | `Name` | 0 | 2 | `Account` |
| 2 | `PrivateField` | 0 | 5 | `private id: i64` |
| 3 | `Name` | 2 | 4 | `id` |
| 4 | `Primitive` | 2 | 5 | `i64` |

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
| `Call` | Callee followed by argument expressions. |

## Execution and limits

Each invocation uses a fresh checked MIR interpreter and, for reachable C
bindings, a fresh C host. The compiler commits the result after successful
execution and cleanup. It can reuse a completed module's expanded source
within one build. Interpreter storage and C handles stay local to each call.

The C host runs on the build machine, even when the final program targets
another architecture. A header inside a library can call a generator
imported from `./helper` and use the library's own CMake targets. The driver also
accepts `--c-shim`, `-I`, `-L` and `-l` during expansion. See
[local projects and packages](language-guide.md#local-projects-and-packages)
for the manifest format.

| Scope | Limits |
| --- | --- |
| Compiler services per invocation | 1 MiB per request or reply, 16 MiB total traffic, 4096 extra item fragments and 64 diagnostics |
| Execution per invocation | 5 million interpreter instructions, 512 activations, 2 million cells and 30 seconds including C host compilation, communication, foreign calls and cleanup |
| Expansion | 32 rounds per module and 12 levels of recursive compilation |
| Whole build | 1024 invocations, 16 MiB of generated source and 64 MiB of module and wrapper snapshots |

Exceeding an execution or service budget stops expansion with a resource
limit diagnostic. Message sizes include encoding and source locations.
A syntax tree can exceed the reply budget even when the input fits. If you
hit that limit, parse smaller fragments or inspect the input with `m::bytes`.

See the [JSON derives](../tests/fixtures/meta_json/derive.lang), the
[SQLite query generator](../tests/fixtures/meta_sql/query.lang) and the
[CRC table](../examples/metaprogramming/crc.lang) for complete examples.
