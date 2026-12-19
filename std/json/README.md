# Typed JSON with `/json`

Use `import /json as json;` to convert between some-lang values and JSON.
Use [`parse`](#parse) for a complete document or [`read`](#read) for one value at a cursor.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Read and write values](#read-and-write-values) | [`parse`](#parse) · [`read`](#read) · [`to_vec`](#to_vec) · [`to_string` (`.to_json`)](#to_string) · [`encode`](#encode) · [`decode`](#decode) |
| [Generate implementations](#generate-implementations) | [`Rule`](#rule-enum) · [`derive`](#derive) · [`derive_with`](#derive_with) · [`derive_encode`](#derive_encode) · [`derive_decode`](#derive_decode) |
| [Offsets and diagnostics](#offsets-and-diagnostics) | [`Error`](#error-struct) · [`Kind`](#kind-enum) · [`Cursor`](#cursor-struct) · [`cursor`](#cursor) · [`position`](#position) · [`error`](#error) |
| [Token operations](#token-operations) | [`space`](#space) · [`take`](#take) · [`expect`](#expect) · [`number`](#number) · [`string`](#string) · [`key`](#key) · [`matches`](#matches) · [`skip`](#skip) |
| [Containers and fields](#containers-and-fields) | [`begin`](#begin) · [`end`](#end) · [`more`](#more) · [`Fields`](#fields-struct) · [`fields`](#fields) · [`required`](#required) · [`optional`](#optional) · [`member_cursor`](#member_cursor) · [`empty`](#empty) |
| [Output helpers](#output-helpers) | [`write`](#write) · [`write_string`](#write_string) · [`utf8`](#utf8) |

[Wire representation](#wire-representation) · [Record example](#derive) · [Borrowed reply](#derive_encode) · [Standard library](../README.md) · [Owned UTF-8 strings](../string/README.md)

## Read and write values

The module `/json/codec` also exports all entries on this page except `Rule` and the four
derivation functions. Here `str` refers to [`/string`](../string/README.md).

### `parse`

Decode one complete document as `T`.

`fn parse<T: decode>(data: &[u8]) -> Result<T, Error>`

**Args**
- `data` — All JSON bytes. Leading and trailing JSON whitespace are permitted.

**Returns** — `Ok(value)` of the requested type. Choose the type with `parse::<T>` or a
result annotation.

**Errors** — Propagates the first decoding failure. `TrailingData` points to the first
non-whitespace byte after the value.

### `read`

Try one value without consuming a following delimiter.

`fn read<T: decode>(c: &mut Cursor) -> Result<T, Error>`

**Args**
- `c` — Cursor at or before the value. The call works on a copy until decoding succeeds.

**Returns** — `Ok(value)` of type `T` and an updated cursor after the value. Leading
whitespace is consumed.

**Errors** — On `Err(e)` the original position and depth remain unchanged, including any
leading whitespace.

### `to_vec`

Serialize one value to a fresh byte buffer.

`fn to_vec<T: encode>(v: &T) -> Result<Array<u8>, Error>`

**Args**
- `v` — Borrow the value implementing `encode`.

**Returns** — `Ok(bytes)` with the encoded value and no line ending. Built-in encoders use
compact JSON.

**Errors** — Propagates the encoder error and discards any partial output.

### `to_string`

Serialize to owned UTF-8 text.

`fn to_string<T: encode>(v: &T) -> Result<str::String, Error> = .to_json`

**Method** — `v.to_json()`.

**Args** — Same as [`to_vec`](#to_vec).

**Returns** — `Ok(s)` containing the serialized bytes as a `String`. This is JSON source,
including quotes around string values.

**Errors** — Propagates encoding errors and reports `InvalidUtf8` if a custom encoder
emitted malformed text.

### `encode`

Implement serialization of one value.

`interface<T> fn encode(v: &T, out: &mut Array<u8>) -> Result<void, Error>`

**Args**
- `v` — The borrowed value of type `T`.
- `out` — Array to extend. Existing bytes stay before the new value.

**Returns** — `Ok(())` after writing one complete JSON value. The surrounding container
supplies commas and key separators.

**Errors** — `Err(e)` can leave a partial value in `out`. Use `to_vec` for isolated output.

### `decode`

Implement conversion from JSON to a particular `T`.

`interface<T> fn decode(c: &mut Cursor) -> Result<T, Error>`

**Args**
- `c` — Mutable cursor. Account for exactly one value and leave the next separator for the
  enclosing decoder.

**Returns** — `Ok(value)` of the implementation's target type and an advanced cursor.

**Errors** — Return `Err(e)` for malformed or incompatible input. Direct calls can advance
on error. Use `read` to preserve position.

**Example — represent a wrapper as a single number**

```text
struct Code { value: u16; }

impl json::encode(v: &Code, out: &mut Array<u8>) {
    json::encode(&(*v).value, out)
}

impl json::decode(c: &mut json::Cursor) -> Result<Code, json::Error> {
    Result::Ok(Code { value: json::read::<u16>(c)? })
}
```

## Wire representation

| some-lang type | JSON representation |
| --- | --- |
| `void`, `bool` | `null`, or `true` / `false` |
| `i8` through `i64`, `u8` through `u64`, `usize` | An integer in range. A decimal point or exponent is rejected. An unsigned destination rejects a minus sign |
| `f32`, `f64` | A finite JSON number rounded to the destination precision. Encoding uses the decimal formatter from `/fmt`. Non-finite values and overflow are errors |
| `String` | A JSON string. Decoding resolves escapes, including UTF-16 surrogate pairs, and validates UTF-8 |
| `&[u8]` | Encode a borrowed UTF-8 slice as a string. Decode into `String` when input can contain escapes |
| `Array<T>` | A JSON array, including `Array<u8>` as an array of numbers |
| `Box<T>` | The representation of the contained value |
| `Option<T>` | `None` becomes `null`. `Some(x)` uses the representation of `x`. A JSON `null` always decodes as `None` |
| Derived struct | Object with one key per field, **including private fields** |
| Derived enum | Object with exactly one variant key. A unit variant has value `null`, one payload is the value itself, multiple payloads form an array of the declared length |

For example, `enum Event { Idle, Text(String), Point(i64, i64) }` uses
`{"Idle":null}`, `{"Text":"ok"}`, and `{"Point":[3,5]}`. Unknown tags are errors.
Use a dedicated wire type or a custom implementation to exclude private data.

[Quick lookup](#quick-lookup)

## Generate implementations

These transformations receive a [`/meta`](../meta/README.md) fragment and return a
compile-time expansion or a diagnostic. The generated operations report `json::Error` at run
time. See [wire representation](#wire-representation) for payload layouts.

### `Rule` enum

Configure `derive_with` for the annotated declaration.

**Variants**
- `Rename(&[u8], &[u8])` — First the declared field or variant name, then its UTF-8 wire
  name. Encoding and decoding both use the new spelling.
- `DenyUnknown` — Reject extra struct members. This rule is invalid for enums, which already
  require a known tag.

### `derive`

Generate both directions using declaration names.

`fn derive(input: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args**
- `input` — Source of one struct or enum, including its generic parameters and private fields.

**Returns** — `Ok(expansion)` keeping the type and adding `encode` and `decode`
implementations. Extra struct members are validated and skipped by default.

**Errors** — `Err(m::Error)` for an unsupported declaration. The compiler checks the
generated bounds and member operations.

**Example — reorder fields and supply a missing optional value**

```some-lang
import /fmt as fmt;
import /string;
import /json as json;

@(json::derive)
enum Status { Ready, Failed(i64) }

@(json::derive)
struct Report<T> {
    label: String;
    readings: Array<T>;
    status: Status;
    note: Option<String>;
}

fn normalize(data: &[u8]) -> Result<String, json::Error> {
    let report = json::parse::<Report<i64>>(data)?;
    report.json::to_json()
}

fn main() -> void {
    let input = r#"{"status":{"Ready":null}, "readings":[3,5], "label":"caf\u00e9"}"#;
    match (normalize(input)) {
        Result::Ok(s) => { @(fmt::println) { s }; },
        Result::Err(e) => { @(fmt::println) { "invalid report at byte {}", e.offset }; },
    }
}
```

```output
{"label":"café","readings":[3,5],"status":{"Ready":null},"note":null}
```

Keys can arrive in any order. The writer emits fields in declaration order.
Only a field declared as `Option<T>` can be absent. A field declared as `T`
remains required even if a caller later chooses `Option<i64>` for `T`.

### `derive_with`

Generate both operations with explicit wire rules.

`fn derive_with(input: &m::Fragment, rules: &[Rule]) -> Result<m::Expansion, m::Error>`

**Args**
- `input` — A struct or enum declaration.
- `rules` — Borrowed rules for this declaration only. An empty slice selects the defaults.

**Returns** — `Ok(expansion)` with the mapped names and requested handling of extra fields.

**Errors** — Unknown source names, repeated renames, duplicate wire names, invalid UTF-8 and
`DenyUnknown` on enums fail expansion.

**Example — accept `{"stationId":7}` and reject extra keys**

```text
@(|f| json::derive_with(f, &[
    json::Rule::Rename("station_id", "stationId"),
    json::Rule::DenyUnknown,
]))
struct Station { station_id: u32; label: Option<String>; }
```

### `derive_encode`

Generate only the writer for an outgoing value.

`fn derive_encode(input: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args** — Same as [`derive`](#derive).

**Returns** — `Ok(expansion)` adding an `encode` implementation with the corresponding
generic bounds. The declaration stays in scope. A borrowed text field can use `&[u8]`.

**Errors** — Invalid declaration syntax gives `Err(m::Error)`. Each encoded field must have
a writer.

**Example — encode a borrowed reply**

```some-lang
import /fmt as fmt;
import /string;
import /json as json;

@(|f| json::derive_with(f, &[json::Rule::Rename("station_id", "stationId")]))
struct Batch {
    station_id: u32;
    label: String;
    readings: Array<i64>;
}

@(json::derive_encode)
struct Receipt { id: u32; label: &[u8]; }

fn respond(data: &[u8]) -> Result<void, json::Error> {
    let batch = json::parse::<Batch>(data)?;
    let receipt = Receipt { id: batch.station_id, label: batch.label.as_bytes() };
    let reply = json::to_string(&receipt)?;
    @(fmt::println) { reply };
    Result::Ok(())
}

fn main() -> void {
    let line = r#"{"stationId":42,"label":"caf\u00e9","readings":[7,9]}"#;
    match (respond(line)) {
        Result::Ok(()) => {},
        Result::Err(e) => { @(fmt::println) { "invalid message at byte {}", e.offset }; },
    }
}
```

```output
{"id":42,"label":"café"}
```

The receipt borrows its label from `batch`. The serialized text owns its bytes.

### `derive_decode`

Generate only the reader for an incoming value.

`fn derive_decode(input: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args** — Same as [`derive`](#derive).

**Returns** — `Ok(expansion)` adding `decode` with its generic bounds. Use `String` for
escaped input text. Explicit `Option<T>` fields can be absent. A plain generic field remains
required.

**Errors** — Invalid declarations give `Err(m::Error)`. Each decoded payload needs a reader.

[Quick lookup](#quick-lookup)

## Offsets and diagnostics

### `Error` struct

Identify one failure without allocating an error string.

**Fields**
- `kind: Kind` — Category suitable for matching on `Kind`.
- `offset: usize` — Zero-based byte offset. Decoders use the original input, including an
  offset equal to its length at EOF. Encoder offsets refer to the offending slice or output
  position.

A missing field points at the closing brace. Duplicate or unknown keys point
at the opening quote. Numeric conversion overflow points at the first digit
or sign. During encoding, invalid UTF-8 points into the offending slice. A
non-finite float points at the destination offset in the output.

### `Kind` enum

Distinguish structural, conversion and schema failures.

**Variants**
- `Syntax` — Expected syntax was missing, such as a colon after a key.
- `TrailingData` — Extra non-whitespace input remained after a document, or a field decoder
  left bytes unread.
- `InvalidNumber` — Invalid number spelling for the requested numeric form.
- `OutOfRange` — Value outside the target range, including non-finite floating-point output.
- `InvalidString` — Malformed string content, escape or surrogate pair.
- `InvalidUtf8` — Malformed UTF-8 byte sequence.
- `MissingField` — Required field absent. The offset points to the closing brace.
- `DuplicateField` — A recognized key appeared twice, even with different escape spellings.
- `UnknownField` — An unrecognized key appeared in strict mode.
- `UnknownVariant` — An enum tag did not identify a declared variant.
- `DepthLimit` — Opening another array or object would exceed 128 nested containers.

### `Cursor` struct

A copyable position, nesting depth and borrowed input. Copies can advance independently.
Keep the original byte storage alive while using any copy.

### `cursor`

Begin a scan without parsing the input.

`fn cursor(data: &[u8]) -> Cursor`

**Args**
- `data` — Complete borrowed source byte slice.

**Returns** — A new cursor at byte zero with no open containers, even for empty input.

### `position`

Inspect progress.

`fn position(c: &Cursor) -> usize`

**Args**
- `c` — Cursor to inspect without advancing.

**Returns** — Current byte offset relative to the original slice. The end position equals
the accessible byte length.

### `error`

Construct a diagnostic at the current offset.

`fn error(c: &Cursor, kind: Kind) -> Error`

**Args**
- `c` — Cursor whose position to record.
- `kind` — The failure category to store.

**Returns** — An `Error` with the supplied kind and a snapshot of `position(c)`. The cursor
stays unchanged.

[Quick lookup](#quick-lookup)

## Token operations

### `space`

Skip JSON whitespace.

`fn space(c: &mut Cursor) -> void`

**Args**
- `c` — Cursor to advance.

**Effect** — Consumes spaces, tabs, LF and CR up to the first other byte or the end.

### `take`

Try an exact byte prefix after whitespace.

`fn take(c: &mut Cursor, token: &[u8]) -> bool`

**Args**
- `c` — Cursor to advance over whitespace and any matched bytes.
- `token` — Bytes to compare literally. Use a nonempty token to ensure progress.

**Returns** — `true` if all token bytes match. On `false`, leading whitespace stays
consumed. No delimiter check follows a match.

### `expect`

Require a token after whitespace.

`fn expect(c: &mut Cursor, token: &[u8]) -> Result<void, Error>`

**Args** — Same as [`take`](#take).

**Returns** — `Ok(())` after a match.

**Errors** — `Syntax` at the post-whitespace position on mismatch.

### `number`

Scan a number without converting it.

`fn number(c: &mut Cursor, integer: bool) -> Result<&[u8], Error>`

**Args**
- `c` — Cursor before the number. The scanner skips leading whitespace.
- `integer` — Set `true` for an integer token only. Set `false` to also allow a fraction and
  exponent.

**Returns** — `Ok(token)` borrowing the exact spelling from the input. The cursor stops at
the next byte. Magnitude is unchecked.

**Errors** — `InvalidNumber` for a leading zero followed by another digit, a missing digit
or a prohibited fraction or exponent. The cursor can advance before failure.

### `string`

Decode a JSON string into owned text.

`fn string(c: &mut Cursor) -> Result<str::String, Error>`

**Args**
- `c` — Cursor before the opening quote.

**Returns** — `Ok(s)` with escapes resolved and the cursor past the closing quote. A valid
surrogate pair produces one scalar.

**Errors** — `Syntax`, `InvalidString` or `InvalidUtf8`. The scanner commits its new
position only on success.

### `key`

Read an object member name and its separator.

`fn key(c: &mut Cursor) -> Result<str::String, Error>`

**Args**
- `c` — Cursor before a quoted key.

**Returns** — `Ok(name)` with the decoded key and the cursor directly after the colon.

**Errors** — Propagates string failures. A missing colon yields `Syntax` after the key has
been consumed.

### `matches`

Compare a decoded key with a wire name.

`fn matches(key: &str::String, name: &[u8]) -> bool`

**Args**
- `key` — Unescaped, owned string returned by `key`.
- `name` — Candidate name as plain bytes, without JSON quotes.

**Returns** — `true` for byte-for-byte equality. Comparison is case sensitive.

### `skip`

Validate and discard one value of any shape.

`fn skip(c: &mut Cursor) -> Result<void, Error>`

**Args**
- `c` — Cursor before a value to ignore.

**Returns** — `Ok(())` after advancing past the complete value. Skipped numbers need valid
syntax but need not fit a machine type.

**Errors** — Malformed strings, numbers, containers or excessive depth yield an error
without advancing the caller's cursor.

[Quick lookup](#quick-lookup)

## Containers and fields

### `begin`

Enter a nested array or object.

`fn begin(c: &mut Cursor, token: &[u8]) -> Result<void, Error>`

**Args**
- `c` — Cursor before the opening delimiter.
- `token` — The expected opener, `"["` or `"{"`.

**Returns** — `Ok(())` after consuming the token and increasing depth by one.

**Errors** — `DepthLimit` at depth 128 or `Syntax` on mismatch.

### `end`

Close a container without requesting another item.

`fn end(c: &mut Cursor, token: &[u8]) -> Result<void, Error>`

**Args**
- `c` — Cursor before the closing delimiter.
- `token` — The matching `"]"` or `"}"` selected by the caller.

**Returns** — `Ok(())` after consuming the token and decreasing depth.

**Errors** — `Syntax` on mismatch or when no container is open. A matched token is consumed
before the depth check.

### `more`

Choose between another member and the end of a container.

`fn more(c: &mut Cursor, close: &[u8], first: bool) -> Result<bool, Error>`

**Args**
- `c` — Cursor after `begin` or the previous item.
- `close` — Expected closing token for this container.
- `first` — Pass `true` before the first item and `false` after each item.

**Returns** — `Ok(false)` consumes the close and reduces depth. `Ok(true)` leaves the cursor
ready for a required item, consuming a comma after earlier items.

**Errors** — `Syntax` on an unexpected close at depth zero or a missing required comma.
Always decode an item after `true` to reject trailing commas.

### `Fields` struct

A member index borrowing the original input. Each slot corresponds to the requested name at
that index, regardless of the order in the document.

### `fields`

Scan and index one object body.

`fn fields(c: &mut Cursor, names: &[&[u8]], strict: bool) -> Result<Fields, Error>`

**Args**
- `c` — Cursor just after `begin(c, "{")`. Success consumes the closing brace.
- `names` — Distinct decoded wire names in the slot order required by `required` and `optional`.
- `strict` — Set `true` to reject unknown keys. Otherwise validate and skip their values.

**Returns** — `Ok(index)` with member byte ranges. The call validates structure before
converting individual field values.

**Errors** — Repeated known keys give `DuplicateField`. Extra keys in strict mode give
`UnknownField`. Both point at the key. Structural errors propagate.

### `required`

Decode a named slot as `T`.

`fn required<T: decode>(f: &Fields, index: usize) -> Result<T, Error>`

**Args**
- `f` — Index returned by `fields`.
- `index` — Zero-based position in `names`. Must be within bounds.

**Returns** — `Ok(value)` if the named member exists and its entire value decodes as `T`.

**Errors** — `MissingField` at the closing brace, a decode error or `TrailingData` if the
decoder stopped early.

### `optional`

Read an optional field with absent and null values mapped to the same case.

`fn optional<T: decode>(f: &Fields, index: usize) -> Result<Option<T>, Error>`

**Args** — Same as [`required`](#required).

**Returns** — `Ok(None)` when missing or explicitly `null`. Other values produce
`Ok(Some(value))` after decoding as `T`.

**Errors** — Propagates conversion or trailing-data errors for present fields.

### `member_cursor`

Limit a nested reader to a known byte interval.

`fn member_cursor(c: &Cursor, start: usize, stop: usize) -> Result<Cursor, Error>`

**Args**
- `c` — Source cursor supplying the bytes and nesting depth.
- `start` — Inclusive starting byte position.
- `stop` — Exclusive end byte position, at most the accessible input length.

**Returns** — `Ok(cursor)` starting at `start`, with EOF at `stop`. Positions remain
absolute. The source cursor is unchanged.

**Errors** — `Syntax` if `start > stop` or `stop` exceeds the source.

### `empty`

Consume an object body with no declared fields.

`fn empty(c: &mut Cursor, strict: bool) -> Result<void, Error>`

**Args**
- `c` — Cursor just after the opening brace, with depth already increased.
- `strict` — Set `true` to require zero members. Set `false` to allow any well-formed members.

**Returns** — `Ok(())` after consuming the closing brace and reducing depth.

**Errors** — `UnknownField` at the first unexpected key in strict mode. Malformed keys or
skipped values can also fail.

[Quick lookup](#quick-lookup)

## Output helpers

### `write`

Append already formatted bytes verbatim.

`fn write(out: &mut Array<u8>, data: &[u8]) -> void`

**Args**
- `out` — Destination byte array to extend.
- `data` — Trusted JSON syntax or encoded bytes.

**Effect** — Copies exactly `data`. Adds no quoting, escaping or validation.

### `write_string`

Append a quoted JSON string.

`fn write_string(out: &mut Array<u8>, data: &[u8]) -> Result<void, Error>`

**Args**
- `out` — Destination array, possibly containing a document prefix.
- `data` — Unquoted UTF-8 bytes to escape.

**Returns** — `Ok(())` after adding quotes and escaping controls, backslashes and quotes.

**Errors** — `InvalidUtf8` at the invalid input sequence. The opening quote and any
processed prefix remain in `out`.

### `utf8`

Transfer a completed byte buffer to an owned string.

`fn utf8(data: Array<u8>) -> Result<str::String, Error>`

**Args**
- `data` — Array to consume and validate.

**Returns** — `Ok(s)` with the original storage when valid. This checks UTF-8 only.

**Errors** — `InvalidUtf8` at the failed sequence. The buffer is consumed on error.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Owned UTF-8 strings](../string/README.md)
