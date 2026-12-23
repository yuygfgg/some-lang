# Source transformations with `/meta`

A transformation receives a source fragment at compile time and returns
`Result<m::Expansion, m::Error>`. The compiler checks the generated code
in the calling module. Compile trusted projects only. Even `check` and
`dump` can execute transformations and their C dependencies.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Create and combine fragments](#create-and-combine-fragments) | [`Fragment`](#fragment-struct) · [`text`](#text) · [`from_bytes`](#from_bytes) · [`bytes`](#bytes) · [`into_bytes`](#into_bytes) · [`emit`](#emit) · [`concat`](#concat) · [`emit_string`](#emit_string) |
| [Spans and edits](#spans-and-edits) | [`Span`](#span-struct) · [`slice`](#slice) · [`span_source`](#span_source) · [`rewrite`](#rewrite) |
| [Quotation and identifiers](#quotation-and-identifiers) | [`quote`](#quote) · [`fresh`](#fresh) · [`is_identifier`](#is_identifier) · [`Ident`](#ident-struct) · [`ident`](#ident) · [`StringLiteral`](#stringliteral-struct) · [`string_literal`](#string_literal) · [`Expr`](#expr-struct) · [`expression`](#expression) |
| [Expansion and diagnostics](#expansion-and-diagnostics) | [`Expansion`](#expansion-struct) · [`keep`](#keep) · [`replace`](#replace) · [`append`](#append) · [`Error`](#error-struct) · [`error`](#error) · [`error_at`](#error_at) · [`report`](#report) |
| [Combine transformations](#combine-transformations) | [`derive`](#derive) · [`map_items`](#map_items) · [`then_all`](#then_all) |
| [Parse syntax](#parse-syntax) | [`Syntax`](#syntax-struct) · [`parse_item`](#parse_item) · [`parse_expr`](#parse_expr) · [`parse_type`](#parse_type) · [`parse_pattern`](#parse_pattern) · [`Node`](#node-struct) · [`count`](#count) · [`root`](#root) · [`node`](#node) · [`source`](#source) · [`Children`](#children-struct) · [`children`](#children) · [`child`](#child) |
| [Lexer](#lexer) | [`Tokens`](#tokens-struct) · [`Token`](#token-struct) · [`lex`](#lex) · [`token_count`](#token_count) · [`token`](#token) · [`TokenKind`](#tokenkind-enum) · [`token_kind_name`](#token_kind_name) · [`decode_token_kind`](#decode_token_kind) |
| [Type declarations](#type-declarations) | [`TypeDecl`](#typedecl-struct) · [`TypeParam`](#typeparam-struct) · [`Field`](#field-struct) · [`Variant`](#variant-struct) · [`Members`](#members-enum) · [`parse_type_decl`](#parse_type_decl) · [`members`](#members) · [`emit_generics`](#emit_generics) · [`emit_generic_bounds`](#emit_generic_bounds) · [`emit_type_path`](#emit_type_path) |
| [Syntax kinds](#syntax-kinds) | [`Kind`](#kind-enum) · [`kind_name`](#kind_name) · [`decode_kind`](#decode_kind) |
| [Child roles](#child-roles) | [`Role`](#role-enum) · [`role_name`](#role_name) · [`role_tag`](#role_tag) · [`decode_role`](#decode_role) |
| [Expansion entry points](#expansion-entry-points) | [`input`](#input) · [`finish`](#finish) |

[Double an expression once](#quote) · [Expansion rules](../../docs/meta.md) · [Standard library](../README.md) · [Metaprogramming tutorial](../../skills/some-lang/references/12-meta.md)

## Create and combine fragments

All source is UTF-8. Offsets count bytes from zero in a particular fragment. A copied
fragment keeps its source locations. Plain byte strings carry no location or generated
identity.

### `Fragment` struct

Owned source text with origin information for diagnostics and generated names. A fragment
can be syntactically incomplete while it is being assembled.

### `text`

Make generated source by copying bytes.

`fn text(data: &[u8]) -> Fragment`

**Args**
- `data` — Borrowed UTF-8 spelling to copy, such as `"let "` or `""`.

**Returns** — An independent fragment with no source origins. Empty text is useful as a
destination for `emit`.

**Failure** — Malformed UTF-8 aborts the transformation.

### `from_bytes`

Adopt a buffer of generated text.

`fn from_bytes(data: Array<u8>) -> Fragment`

**Args**
- `data` — Owned byte array to consume. It must be valid UTF-8.

**Returns** — A fragment reusing the buffer without origin information.

**Failure** — Malformed UTF-8 aborts the transformation.

### `bytes`

Inspect a fragment's spelling.

`fn bytes(f: &Fragment) -> &[u8]`

**Args**
- `f` — Fragment to keep borrowed.

**Returns** — Its complete UTF-8 bytes. Copying these bytes alone loses the origin information.

### `into_bytes`

Extract source bytes by consuming a fragment.

`fn into_bytes(f: Fragment) -> Array<u8>`

**Args**
- `f` — Fragment to dismantle.

**Returns** — The owned byte array. The origin map and fresh identities are discarded.

### `emit`

Append one part to a fragment in place.

`interface<T> fn emit(out: &mut Fragment, part: T) -> void`

**Args**
- `out` — Destination that accumulates generated code.
- `part` — A UTF-8 slice for literal source, a borrowed fragment to retain origins, or a
  borrowed `Ident`, `StringLiteral` or `Expr` for the corresponding emission rules.

**Effect** — Extends `out` without inserting whitespace. Appending a fragment shifts its
source locations into the destination. Invalid UTF-8 in raw text aborts.

### `concat`

Join owned fragments in order.

`fn concat(parts: Array<Fragment>) -> Fragment`

**Args**
- `parts` — Array of pieces to consume, including any desired separators.

**Returns** — One fragment preserving all piece origins. An empty array produces empty source.

### `emit_string`

Write a some-lang string literal into generated code.

`fn emit_string(out: &mut Fragment, data: &[u8]) -> void`

**Args**
- `out` — Fragment to extend.
- `data` — Unquoted UTF-8 contents. Include the actual bytes the resulting string should
  contain.

**Effect** — Appends surrounding quotes and escapes zeros, tabs, line endings, quotes and
backslashes. Malformed UTF-8 aborts.

[Quick lookup](#quick-lookup)

## Spans and edits

### `Span` struct

A half-open byte interval in one fragment. Place both endpoints on UTF-8 boundaries.

**Fields**
- `start: usize` — First included byte.
- `end: usize` — First excluded byte. Equal endpoints describe an empty interval.

### `slice`

Copy a source range with locations.

`fn slice(f: &Fragment, start: usize, end: usize) -> Fragment`

**Args**
- `f` — Original fragment.
- `start` — Inclusive byte position, no greater than `end`.
- `end` — Exclusive byte position, at most `len(bytes(f))`.

**Returns** — An independent fragment with intersecting origins adjusted to start at zero. A
fresh identity survives only when the whole name is included.

**Failure** — Invalid bounds or a split inside a scalar abort execution.

### `span_source`

Copy the spelling of a token or other span.

`fn span_source(f: &Fragment, span: Span) -> Fragment`

**Args**
- `f` — Original fragment that supplied the span.
- `span` — Byte interval to copy.

**Returns** — Same result and boundary checks as [`slice`](#slice) with `span.start` and
`span.end`.

### `rewrite`

Substitute a single source range.

`fn rewrite(f: &Fragment, span: Span, replacement: Fragment) -> Fragment`

**Args**
- `f` — Original fragment, left intact.
- `span` — Range to remove. Use an empty span for insertion.
- `replacement` — Owned replacement fragment. Use empty text for deletion.

**Returns** — A new fragment combining unchanged prefix, replacement and suffix. All three
contribute their origins.

**Failure** — Reversed, out-of-range or non-boundary offsets abort.

[Quick lookup](#quick-lookup)

## Quotation and identifiers

### `quote`

Turn a source template into code that builds a fragment.

`fn quote(f: &Fragment) -> Result<Expansion, Error>`

**Args**
- `f` — Template passed to `@(m::quote)`. Write `$name` with no gap to borrow a local
  variable. Comments and strings keep their literal contents.

**Returns** — `Ok(expansion)` generating an expression of type `Fragment`. Each
interpolation invokes `emit`. Reusing an expression fragment in two places can evaluate the
target expression twice.

**Errors** — Lexing failures and a standalone `$` without an adjacent binding name yield
`Err(e)`.

**Example — bind an expression once and reuse its value**

```some-lang ops.lang
import /meta as m;

export fn twice(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
    let expr = m::expression(f)?;
    let tmp = m::fresh("value");
    let code = @(m::quote) { { let $tmp = $expr; $tmp + $tmp } };
    m::replace(move code)
}
```

Import it from a sibling `main.lang`.

```some-lang
import /fmt as fmt;
import ./ops as ops;

fn main() -> void {
    let base = 20;
    let result = @(ops::twice) { base + 1 };
    @(fmt::println) { result };
}
```

```output
42
```

Save the transformation in `ops.lang` and the caller in `main.lang`.
Run `some-lang dump expanded main.lang` to inspect the generated binding.

### `fresh`

Request a distinct binding identity from the expansion service.

`fn fresh(prefix: &[u8]) -> Fragment`

**Args**
- `prefix` — Readable prefix made of ASCII letters, digits and underscores.

**Returns** — A marked identifier fragment. Reuse this same fragment at the definition and
every reference. Each new call creates a different identity even with the same prefix.

### `is_identifier`

Check whether bytes can spell one some-lang binding.

`fn is_identifier(data: &[u8]) -> bool`

**Args**
- `data` — Entire candidate, including any whitespace.

**Returns** — `true` for one ASCII identifier occupying the whole slice. Keywords, primitive
names, `_`, paths, non-ASCII bytes and surrounding spaces give `false`.

### `Ident` struct

A checked binding name borrowing its original bytes. Interpolation emits the identifier
without quotes. Ordinary scope lookup applies.

### `ident`

Check and wrap a proposed binding name.

`fn ident(data: &[u8]) -> Result<Ident, Error>`

**Args**
- `data` — Borrowed candidate as for [`is_identifier`](#is_identifier).

**Returns** — `Ok(name)` for template use, or `Err(e)` if the input fails the binding check.
This does not create a fresh identity.

### `StringLiteral` struct

A borrowed string payload. Emission writes a quoted and escaped some-lang literal, including
its surrounding quotes.

### `string_literal`

Prepare data for quoted interpolation.

`fn string_literal(data: &[u8]) -> StringLiteral`

**Args**
- `data` — Unquoted UTF-8 byte slice to borrow.

**Returns** — A `StringLiteral` retaining the slice. Validation and escaping happen when
emitted through `emit_string`.

### `Expr` struct

An owned expression fragment that emits inside parentheses. Parentheses preserve operator
grouping. They do not cache an evaluation.

### `expression`

Parse and wrap an expression for interpolation.

`fn expression(f: &Fragment) -> Result<Expr, Error>`

**Args**
- `f` — Fragment containing one expression.

**Returns** — `Ok(expr)` containing the source of the parsed root. For instance,
interpolating `a + b` after `2 *` gives `2 * (a + b)`.

**Errors** — `Err(e)` if expression parsing fails. Name resolution and type checking occur
after expansion.

[Quick lookup](#quick-lookup)

## Expansion and diagnostics

### `Expansion` struct

Specify both the source to pass to the next transformation and extra declarations for the
module.

**Fields**
- `primary: Option<Fragment>` — `None` keeps the current input. `Some(f)` replaces it with
  `f`. Empty replacement text can remove an item.
- `items: Array<Fragment>` — Additional module fragments in emission order. They bypass the
  remaining transformations on this site.

### `keep`

Leave a site unchanged.

`fn keep() -> Result<Expansion, Error>`

**Returns** — `Ok(expansion)` with no primary replacement and no extra items.

### `replace`

Substitute the primary fragment.

`fn replace(f: Fragment) -> Result<Expansion, Error>`

**Args**
- `f` — Owned replacement. The final result must fit the site's grammar.

**Returns** — `Ok(expansion)` with `Some(f)` and no extras. At an expression site the result
acts as a single operand.

### `append`

Preserve the input and add module items.

`fn append(items: Array<Fragment>) -> Result<Expansion, Error>`

**Args**
- `items` — Array of owned fragments in the order to emit.

**Returns** — `Ok(expansion)` with no primary replacement. An empty list has the same effect
as `keep()`.

### `Error` struct

A transformation diagnostic with an owned message and an optional input location. Return it
in `Result::Err` to reject expansion.

### `error`

Construct a diagnostic at the transformation header.

`fn error(message: &[u8]) -> Error`

**Args**
- `message` — UTF-8 explanation to copy.

**Returns** — An `Error` for the caller to return. Construction alone does not report it.

### `error_at`

Construct a diagnostic associated with source.

`fn error_at(f: &Fragment, message: &[u8]) -> Error`

**Args**
- `f` — Fragment containing the offending region. Slice narrowly to improve the location.
- `message` — UTF-8 explanation to copy.

**Returns** — An `Error` pointing at the first available input origin. Generated text
without such an origin falls back to the header.

### `report`

Collect a diagnostic and continue checking this invocation.

`fn report(f: &Fragment, message: &[u8]) -> void`

**Args** — Same as [`error_at`](#error_at).

**Effect** — Reports the error immediately. The transformation can collect more errors, but
any reported error prevents acceptance of its output.

[Quick lookup](#quick-lookup)

## Combine transformations

Each function returns a transformation for use inside `@(...)`. The component
transformations share one invocation. The first `Err` stops the composition.
The functions preserve source locations and [fresh names](#fresh).

### `derive`

Run independent transformations on the same declaration.

```text
fn derive(@rules: Array<fn(&Fragment) -> Result<Expansion, Error>>)
    -> fn(&Fragment) -> Result<Expansion, Error>
```

**Args** — `rules` can [keep](#keep) the input or [append](#append) declarations.

**Returns** — A transformation that keeps the input once and emits each rule's
additions in array order. An empty array gives the same result as `keep()`.

**Errors** — Any primary replacement, including empty text, gives a diagnostic.
Use [stacked transformations](../../docs/meta.md#stacking-and-expansion-order)
to pass a replacement to the next rule.

**Example — give a table row a JSON representation**

```some-lang
import /fmt as fmt;
import /meta as m;
import /sql;
import /json as json;
import /unwrap;

@(m::derive([table, json::derive]))
struct Note { id: i64; }

fn main() -> void {
    let note = json::parse::<Note>(r#"{"id":42}"#).unwrap();
    @(fmt::println) { note.id };
}
```

```output
42
```

### `map_items`

Transform each additional fragment separately.

```text
fn map_items(
    first: fn(&Fragment) -> Result<Expansion, Error>,
    transform: fn(&Fragment) -> Result<Expansion, Error>
) -> fn(&Fragment) -> Result<Expansion, Error>
```

**Args**
- `first` — Produce the primary result and zero or more additional fragments.
- `transform` — Run once per entry in `first`'s `items` array, in order. One
  entry can contain several declarations. An empty array skips this step.

**Returns** — A transformation that preserves the primary result of `first`.
For each entry it emits the kept or replaced fragment followed by that call's
additions. An empty replacement deletes the entry. The additions bypass
`transform`.

For example, `@(m::map_items(generate, json::derive))` adds JSON support to
the generated types if `generate` appends one struct or enum per fragment.

### `then_all`

Process the primary result and all additions together.

```text
fn then_all(
    first: fn(&Fragment) -> Result<Expansion, Error>,
    transform: fn(&Fragment) -> Result<Expansion, Error>
) -> fn(&Fragment) -> Result<Expansion, Error>
```

**Args**
- `first` — Produce the primary result and additional fragments.
- `transform` — Run once on the replacement from `first` or the original input
  if `first` kept it, followed by all additional fragments. A newline separates
  adjacent fragments so a line comment cannot hide the next one.

**Returns** — A transformation whose primary output is the combined source
when `transform` keeps it, or the replacement from `transform`. Only additions
from `transform` remain separate.

Use `@(m::then_all(generate, inspect))` at module scope to let `inspect` parse
the whole group with [`parse_item`](#parse_item). At an expression, type or
pattern site, the final primary output must fit that site's grammar.

[Quick lookup](#quick-lookup)

## Parse syntax

The compiler services in this section require an expansion context. Parsing preserves nested
expansions as opaque nodes. It performs no name resolution, type inference or execution of
nested transformations.

### `Syntax` struct

A snapshot of a preorder syntax tree. Retain the input fragment separately to recover text.
Indices refer to this snapshot only.

### `parse_item`

Parse module syntax.

`fn parse_item(f: &Fragment) -> Result<Syntax, Error>`

**Args**
- `f` — Module source to inspect. Include modifiers and any required terminators.

**Returns** — `Ok(tree)` with the single item as its root, or a `Kind::File` root for zero
or multiple items. A syntax failure gives `Err(e)`. Use `parse_type_decl` to require one
struct or enum.

### `parse_expr`

Parse an expression.

`fn parse_expr(f: &Fragment) -> Result<Syntax, Error>`

**Args**
- `f` — One complete expression, such as `a + b`.

**Returns** — `Ok(tree)` with its expression root or `Err(e)` for malformed expression syntax.

### `parse_type`

Parse a type spelling.

`fn parse_type(f: &Fragment) -> Result<Syntax, Error>`

**Args**
- `f` — A complete type, for example `Array<i64>`.

**Returns** — `Ok(tree)` for the type syntax or `Err(e)` for a syntax failure.

### `parse_pattern`

Parse a binding or match pattern.

`fn parse_pattern(f: &Fragment) -> Result<Syntax, Error>`

**Args**
- `f` — One pattern, such as `Option::Some(x)`.

**Returns** — `Ok(tree)` for the pattern or `Err(e)` for invalid pattern syntax.

### `Node` struct

A copyable descriptor of a syntax node.

**Fields**
- `index: usize` — Zero-based preorder position.
- `parent: usize` — Parent index. The root is its own parent.
- `next: usize` — First index after this subtree. A leaf has `next == index + 1`.
- `span: Span` — Byte range in the parsed fragment.
- `kind: Kind` — Syntactic form, such as `Kind::Binary`.
- `role: Role` — Relationship to the parent, such as `Role::Left`.

### `count`

Measure the tree.

`fn count(s: &Syntax) -> usize`

**Args**
- `s` — Syntax snapshot to inspect.

**Returns** — Total nodes including the root. This is the exclusive upper bound for `node`.

### `root`

Get the top-level node.

`fn root(s: &Syntax) -> Node`

**Args** — Same as [`count`](#count).

**Returns** — A copy of the node at index zero with `Role::Root`.

### `node`

Look up one node by preorder index.

`fn node(s: &Syntax, index: usize) -> Node`

**Args**
- `s` — Syntax snapshot to inspect.
- `index` — Zero-based position strictly below `count(s)`.

**Returns** — A copy of the descriptor. Follow `parent` upward or `next` to skip a subtree.

**Failure** — An invalid index aborts.

### `source`

Copy a syntax node's source spelling.

`fn source(f: &Fragment, n: Node) -> Fragment`

**Args**
- `f` — The exact fragment passed to the parser.
- `n` — Node from the corresponding tree.

**Returns** — A new fragment covering `n.span` with locations preserved. A node from another
tree can select unrelated bytes or invalid bounds.

### `Children` struct

An iterator borrowing a syntax snapshot. `it.next()` returns `Some(node)` for each direct
child in order, then `None`. It skips each child's descendants.

### `children`

Visit all direct children, including repeated roles.

`fn children(s: &Syntax, parent: Node) -> Children`

**Args**
- `s` — Snapshot to borrow.
- `parent` — Node from that snapshot whose children to enumerate.

**Returns** — A `Children` cursor. A leaf produces no items. Use this to visit every
argument of a call.

### `child`

Find the first direct child with a given role.

`fn child(s: &Syntax, parent: Node, role: Role) -> Option<Node>`

**Args**
- `s` — Snapshot to search.
- `parent` — Node in that snapshot.
- `role` — Relationship to match, such as `Role::Right`.

**Returns** — `Some(node)` for the first matching child or `None`. For `a + b`, `Right`
selects `b` even though both operands have kind `Path`.

[Quick lookup](#quick-lookup)

## Lexer

### `Tokens` struct

An indexed snapshot of token kinds and spans. The original fragment supplies the bytes
between tokens, including whitespace and comments.

### `Token` struct

One lexical unit.

**Fields**
- `kind: TokenKind` — Category of the token.
- `span: Span` — Half-open interval in the original fragment. Use `span_source` to copy its
  spelling.

### `lex`

Tokenize a source fragment with the compiler lexer.

`fn lex(f: &Fragment) -> Result<Tokens, Error>`

**Args**
- `f` — Source to inspect, possibly containing custom punctuation.

**Returns** — `Ok(tokens)` or a located `Err(e)` for lexical failure. This service accepts
additional ASCII punctuation for custom grammars.

### `token_count`

Count the tokens in a snapshot.

`fn token_count(tokens: &Tokens) -> usize`

**Args**
- `tokens` — Borrowed result of `lex`.

**Returns** — The number of indexed tokens. A fragment with only whitespace can have zero.

### `token`

Read one lexical unit.

`fn token(tokens: &Tokens, index: usize) -> Token`

**Args**
- `tokens` — Lexer snapshot.
- `index` — Zero-based index below `token_count(tokens)`.

**Returns** — A copy of the token kind and span.

**Failure** — An out-of-range index aborts.

### `TokenKind` enum

Distinguish lexical categories before parsing.

**Variants**
- `Ident` — Identifier spelling, including the wildcard spelling.
- `Keyword` — Reserved language word.
- `Primitive` — Built-in primitive type name.
- `Int` — Integer literal.
- `Float` — Floating-point literal.
- `String` — String literal, including its delimiters.
- `Fragment` — An explicit nested transformation body, treated as a unit.
- `Punct` — Operator or punctuation.

### `token_kind_name`

Get the spelling of a lexical category.

`fn token_kind_name(value: TokenKind) -> &[u8]`

**Args**
- `value` — A `TokenKind` variant.

**Returns** — Borrowed variant name, such as `"Ident"`.

### `decode_token_kind`

Decode a lexical category.

`fn decode_token_kind(tag: u8) -> TokenKind`

**Args**
- `tag` — Zero-based tag in [`TokenKind`](#tokenkind-enum) declaration order.

**Returns** — The corresponding `TokenKind`. An out-of-range tag aborts.

[Quick lookup](#quick-lookup)

## Type declarations

### `TypeDecl` struct

Owned description of a struct or enum. All member lists preserve declaration order.

**Fields**
- `name: Fragment` — Identifier of the declared type.
- `params: Array<TypeParam>` — Generic parameter declarations.
- `is_enum: bool` — `true` for an enum and `false` for a struct.
- `fields: Array<Field>` — Struct members, including private fields. Empty for an enum.
- `variants: Array<Variant>` — Enum cases. Empty for a struct.

### `TypeParam` struct

One declared generic parameter.

**Fields**
- `name: Fragment` — Bare parameter name to use as a type argument.
- `declaration: Fragment` — Complete parameter spelling including bounds.
- `has_bounds: bool` — Whether a bound is already present. An extra bound then uses `+`.

### `Field` struct

One struct member.

**Fields**
- `name: Fragment` — Field identifier.
- `ty: Fragment` — Declared type spelling.
- `is_private: bool` — Whether the declaration uses `private`.

### `Variant` struct

One enum case.

**Fields**
- `name: Fragment` — Variant identifier.
- `payload: Array<Fragment>` — Ordered payload type fragments. Unit variants have an empty
  array.

### `Members` enum

Borrow the appropriate member list from a `TypeDecl`.

**Variants**
- `Struct(&[Field])` — Fields in declaration order.
- `Enum(&[Variant])` — Variants in declaration order.

### `parse_type_decl`

Extract the parts used by a derive transformation.

`fn parse_type_decl(f: &Fragment) -> Result<TypeDecl, Error>`

**Args**
- `f` — One struct or enum declaration.

**Returns** — `Ok(decl)` owning its name, type parameters and members with source locations.
An empty member list is valid.

**Errors** — Propagates parsing errors. Other declarations give an error at the supplied source.

The [CRC example](../../examples/metaprogramming/main.lang) shows a complete source transformation.

### `members`

Choose the member list by declaration kind.

`fn members(decl: &TypeDecl) -> Members`

**Args**
- `decl` — Type declaration to borrow.

**Returns** — `Members::Struct(fields)` or `Members::Enum(variants)`. The returned slice
borrows the declaration.

### `emit_generics`

Write generic parameters for an implementation.

`fn emit_generics(out: &mut Fragment, decl: &TypeDecl, bound: &[u8]) -> void`

**Args**
- `out` — Fragment receiving the parameter list.
- `decl` — Declaration supplying parameters and their original bounds.
- `bound` — Extra bound as UTF-8 source applied to every parameter. Empty bytes preserve the
  existing bounds.

**Effect** — Appends angle brackets and declarations, or nothing for a nongeneric type.
Adding `Send` to `T: Copy` writes `<T: Copy + Send>`.

### `emit_generic_bounds`

Add a bound that carries source information.

`fn emit_generic_bounds(out: &mut Fragment, decl: &TypeDecl, bound: &Fragment) -> void`

**Args**
- `out` — Destination as in [`emit_generics`](#emit_generics).
- `decl` — Same declaration as `emit_generics`.
- `bound` — Extra bound as a fragment. Use this form for a fresh module alias.

**Effect** — Writes the same parameter list as `emit_generics` while preserving the bound's
locations and fresh names.

### `emit_type_path`

Write a reference to the declared type.

`fn emit_type_path(out: &mut Fragment, decl: &TypeDecl) -> void`

**Args**
- `out` — Fragment to extend.
- `decl` — Declaration supplying its name and parameter names.

**Effect** — Writes the type name with arguments but no bounds. For `Batch<T: Copy>` this
emits `Batch<T>`.

[Quick lookup](#quick-lookup)

## Syntax kinds

### `Kind` enum

Classify the form of one node. Consult [`Role`](#role-enum) to see how its parent uses it.

**Variants**
- `File` — Module containing items.
- `Import` — Import declaration.
- `Name` — Identifier component.
- `Struct` — Struct declaration.
- `Field` — Public field declaration, field use or record member.
- `PrivateField` — Private field declaration.
- `Enum` — Enum declaration.
- `Variant` — Enum case declaration.
- `Fn` — Function declaration.
- `Destructor` — Destructor declaration.
- `Gen` — Generator declaration.
- `Interface` — Interface operation declaration.
- `InterfaceAlias` — Alias for one or more interface bounds.
- `Impl` — Implementation of an operation.
- `Marker` — Marker interface declaration.
- `MarkerImpl` — Implementation of a marker.
- `Expansion` — Unexpanded transformation site.
- `Parameter` — Function or callable parameter.
- `Generic` — Generic parameter declaration.
- `Bound` — Constraint on a type.
- `Path` — Name path in an expression or declaration.
- `Primitive` — Primitive type.
- `Dyn` — Dynamic interface type.
- `TypePath` — Named type path.
- `Ref` — Shared reference type.
- `MutRef` — Exclusive reference type.
- `TupleType` — Tuple type.
- `SliceType` — Slice type.
- `ArrayType` — Fixed-size array type.
- `Length` — Array length syntax.
- `FnType` — Callable type.
- `Frame` — Generator frame type.
- `Wildcard` — Wildcard pattern.
- `Literal` — Literal pattern.
- `Binding` — Binding pattern.
- `TuplePattern` — Tuple destructuring pattern.
- `RecordPattern` — Struct destructuring pattern.
- `VariantPattern` — Enum case pattern.
- `Block` — Block of statements with optional tail.
- `Let` — Local binding.
- `Assign` — Assignment statement.
- `Drop` — Explicit drop.
- `Yield` — Generator suspension and yielded value.
- `Return` — Return from a callable.
- `Break` — Loop exit.
- `Continue` — Skip to the next loop iteration.
- `If` — Conditional expression.
- `Int` — Integer expression.
- `Float` — Floating-point expression.
- `String` — String expression.
- `Bool` — Boolean expression.
- `Tuple` — Tuple expression.
- `Array` — Array expression.
- `Record` — Struct construction.
- `Unsafe` — Unsafe block.
- `Match` — Pattern dispatch.
- `Arm` — One match arm.
- `While` — Conditional loop.
- `For` — Iteration loop.
- `Closure` — Closure expression.
- `Capture` — Explicit closure capture.
- `Unary` — Unary operation.
- `Operator` — Operator spelling.
- `Binary` — Binary operation.
- `Call` — Function or selector invocation.
- `Index` — Indexed access.
- `Slice` — Slice expression.
- `GenericExpr` — Expression with explicit generic arguments.
- `Cast` — Type conversion.
- `Try` — Error propagation with `?`.
- `Paren` — Parenthesized expression.
- `LawImport` — Import of Lean law definitions.
- `Law` — Combination of named laws.
- `Prove` — Proof declaration.
- `ProofMarker` — Named program position with an optional assertion.
- `Reach` — Requirement to reach a named position.
- `Holds` — Requirement to satisfy a named assertion on each visit.

### `kind_name`

Get the spelling of a node category.

`fn kind_name(value: Kind) -> &[u8]`

**Args**
- `value` — A `Kind` variant.

**Returns** — Borrowed variant name, for example `"Binary"`, without a module prefix.

### `decode_kind`

Decode a numeric syntax category.

`fn decode_kind(tag: u8) -> Kind`

**Args**
- `tag` — Zero-based tag in the variant order above.

**Returns** — The corresponding `Kind`. An out-of-range tag aborts.

[Quick lookup](#quick-lookup)

## Child roles

### `Role` enum

Identify the relationship from a syntax node to its parent.

**Variants**
- `Root` — Top node of a snapshot.
- `Item` — Module item.
- `Name` — Declared or referenced name.
- `GenericParam` — Declared generic parameter.
- `Field` — One record field.
- `Variant` — One enum case.
- `Type` — Type annotation or component type.
- `Payload` — One variant payload type.
- `Bound` — Type constraint.
- `Path` — Referenced name path.
- `Segment` — One component of a path.
- `TypeArgument` — One type argument.
- `Parameter` — One parameter of a callable.
- `ReturnType` — Function result type.
- `YieldType` — Generator item type.
- `Body` — Implementation or expression body.
- `Interface` — Interface being named or implemented.
- `Receiver` — Receiver type.
- `Element` — One element of a sequence or tuple.
- `Length` — Fixed array size.
- `Statement` — One statement in a block.
- `Tail` — Block result expression.
- `Pattern` — Pattern to bind or match.
- `Initializer` — Expression supplying an initial value.
- `Left` — Left operand or assignment target.
- `Right` — Right operand or assignment source.
- `Value` — Value supplied to a construct.
- `Condition` — Branch or loop condition.
- `Then` — Branch taken when true.
- `Else` — Branch taken when false.
- `Scrutinee` — Value inspected by a match.
- `Arm` — One match case.
- `Iterable` — Source of a loop's items.
- `Capture` — One closure capture.
- `Operator` — Operation symbol.
- `Operand` — Single operand.
- `Callee` — Expression being called.
- `Argument` — One call argument.
- `Base` — Value before a field, index, slice or generic argument list.
- `Qualifier` — Module qualifier for a selector.
- `Index` — Index expression.
- `Start` — Inclusive slice start.
- `End` — Exclusive slice end.

### `role_name`

Get the spelling of a relationship.

`fn role_name(value: Role) -> &[u8]`

**Args**
- `value` — A `Role` variant.

**Returns** — Borrowed variant name, such as `"Right"`.

### `role_tag`

Encode a relationship as a numeric tag.

`fn role_tag(value: Role) -> u8`

**Args** — Same as [`role_name`](#role_name).

**Returns** — Zero-based `u8` tag. `Root` is zero. Pass the result to `decode_role` for the
same variant.

### `decode_role`

Recover a relationship from a tag.

`fn decode_role(tag: u8) -> Role`

**Args**
- `tag` — Valid tag from `role_tag`.

**Returns** — The corresponding `Role`. An out-of-range tag aborts.

[Quick lookup](#quick-lookup)

## Expansion entry points

The compiler normally calls these exported functions for the transformation. User
transformations receive their fragment as an argument and return their result to the
wrapper.

### `input`

Read the current expansion input from the compiler.

`fn input() -> Fragment`

**Returns** — An owned fragment mapped to the invocation's original bytes. This service is
available only during expansion.

### `finish`

Submit the transformation outcome.

`fn finish(result: Result<Expansion, Error>) -> void`

**Args**
- `result` — Owned `Ok(expansion)` or `Err(diagnostic)` to send to the compiler.

**Effect** — Transfers the primary result and added items or reports the failure. A
successful result is committed only after execution and cleanup succeed.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Metaprogramming tutorial](../../skills/some-lang/references/12-meta.md)
