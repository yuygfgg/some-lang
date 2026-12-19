# Owned UTF-8 strings with `/string`

A literal such as `"café"` is a borrowed `&[u8]`. Use `import /string;`
to create owned, validated UTF-8 text. Use [`/utf8`](../utf8/README.md)
to decode individual scalars.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Construct owned text](#construct-owned-text) | [`String`](#string-struct) · [`new`](#new) · [`from` (`.to_string`)](#from) · [`from_utf8`](#from_utf8) |
| [Inspect or modify a string](#inspect-or-modify-a-string) | [`as_bytes`](#as_bytes) · [`byte_len`](#byte_len) · [`into_bytes`](#into_bytes) · [`push_str`](#push_str) |
| UTF-8 re-exports | [`Utf8Error`](../utf8/README.md#utf8error-struct) · [`width`](../utf8/README.md#width) · [`validate`](../utf8/README.md#validate) · [`append_scalar`](../utf8/README.md#append_scalar) |
| [Compare byte slices](#compare-byte-slices) | [`equal`](#equal) · [`starts_with`](#starts_with) · [`ends_with`](#ends_with) |
| [Search and split](#search-and-split) | [`find`](#find) · [`trim`](#trim) · [`split_once`](#split_once) · [`Split`](#split-struct) · [`split`](#split) · [`lines`](#lines) |
| [Build byte arrays](#build-byte-arrays) | [`replace`](#replace) · [`join_with`](#join_with) |

[Clone and format](#byte_len) · [Append a greeting](#push_str) · [Standard library](../README.md) · [Arrays, slices and text](../../skills/some-lang/references/03-collections.md)

## Construct owned text

### `String` struct

Own a sequence of well-formed UTF-8 bytes. The payload can contain zero bytes. A shared view
keeps the owner borrowed. A move transfers the storage.

**Operations** — `clone(&s)` allocates independent storage.
[`format`](../fmt/README.md#format) writes the contents directly. Use `as_bytes` for exact
byte comparisons.

### `new`

Start an empty string for incremental construction.

`fn new() -> String`

**Returns** — An owned `String` of byte length zero. Bind it with `let @s` to append later.

### `from`

Validate and copy a borrowed slice.

`fn from(data: &[u8]) -> Result<String, Utf8Error> = .to_string`

**Method** — `data.to_string()`.

**Args**
- `data` — The entire source, including any embedded zeros. The caller keeps its storage.

**Returns** — `Ok(s)` containing an independent copy. The input buffer can be reused
immediately.

**Errors** — `Err(Utf8Error)` with the first invalid sequence offset in `data`.

For example, `&"café"[..4]` ends inside `é`. Validation reports byte 3, where the incomplete sequence begins.

### `from_utf8`

Validate an owned buffer and transfer its storage.

`fn from_utf8(data: Array<u8>) -> Result<String, Utf8Error>`

**Args**
- `data` — The complete array. Pass `move data` for an existing owner.

**Returns** — `Ok(s)` reusing the array allocation. No byte copy is necessary.

**Errors** — `Err(Utf8Error)` with the first invalid sequence offset. The call drops the
array. Validate a borrow first if you need the original bytes on failure.

## Inspect or modify a string

### `as_bytes`

Borrow the complete UTF-8 representation.

`fn as_bytes(s: &String) -> &[u8] = .as_bytes`

**Method** — `s.as_bytes()`.

**Args**
- `s` — The owner to keep alive while using the result.

**Returns** — A read-only slice with no additional terminator. Release all copies of the
view before mutating or moving `s`.

### `byte_len`

Measure encoded size.

`fn byte_len(s: &String) -> usize = .byte_len`

**Method** — `s.byte_len()`.

**Args**
- `s` — The string to measure.

**Returns** — The number of bytes, including any zero bytes. For `"café"` the result is
five. Use [`decode`](../utf8/README.md#decode) to count scalars.

**Example — measure a modified clone**

```some-lang
import /string;
import /fmt as fmt;

fn show(data: &[u8]) -> Result<void, Utf8Error> {
    let name = data.to_string()?;
    let @label = clone(&name);
    label.push_str(" °C")?;
    let size = label.byte_len();
    @(fmt::println) { "{} → {} ({} bytes)", name, label, size };
    Result::Ok(())
}

fn main() -> void {
    match (show("café")) {
        Result::Ok(()) => {},
        Result::Err(e) => { @(fmt::println) { "invalid UTF-8 at byte {}", e.offset }; },
    }
}
```

```output
café → café °C (9 bytes)
```

The name takes five bytes. The space, degree sign and letter C add four.
The original string keeps its five bytes.

### `into_bytes`

Recover the byte buffer by consuming a string.

`fn into_bytes(s: String) -> Array<u8> = .into_bytes`

**Method** — `(move s).into_bytes()`.

**Args**
- `s` — The owner to dismantle. End outstanding borrows first.

**Returns** — The original owned `Array<u8>` without a copy. Subsequent byte edits can
produce invalid UTF-8.

### `push_str`

Append one complete UTF-8 slice.

`fn push_str(s: &mut String, data: &[u8]) -> Result<void, Utf8Error> = .push_str`

**Method** — `s.push_str(data)`.

**Args**
- `s` — Exclusive access to the destination string.
- `data` — Borrowed suffix. A sequence must fit entirely within this slice.

**Returns** — `Ok(())` after copying the suffix. Empty input leaves the length unchanged.

**Errors** — `Err(Utf8Error)` before any append. The offset counts from the start of `data`,
even when `s` already contains text.

**Example — build a greeting from a borrowed name**

```some-lang
import /fmt as fmt;
import /string;

fn greeting(name: &[u8]) -> Result<String, Utf8Error> {
    let @s = "Hello, ".to_string()?;
    s.push_str(name)?;
    s.push_str("!")?;
    Result::Ok(move s)
}

fn main() -> void {
    match (greeting("Zoë")) {
        Result::Ok(s) => { @(fmt::println) { s }; },
        Result::Err(e) => { @(fmt::println) { e.offset }; },
    }
}
```

```output
Hello, Zoë!
```

## Compare byte slices

The comparison functions accept arbitrary bytes. They do no UTF-8 validation, case
conversion or normalization.

### `equal`

Test exact equality.

`fn equal(a: &[u8], b: &[u8]) -> bool`

**Args**
- `a` — First byte sequence.
- `b` — Second byte sequence.

**Returns** — `true` when lengths and corresponding bytes match, including two empty slices.

### `starts_with`

Test the beginning of a slice.

`fn starts_with(data: &[u8], prefix: &[u8]) -> bool`

**Args**
- `data` — Bytes to search.
- `prefix` — Required leading bytes.

**Returns** — `true` if `data` begins with `prefix`. An empty prefix always matches. A
longer prefix always fails.

### `ends_with`

Test the end of a slice.

`fn ends_with(data: &[u8], suffix: &[u8]) -> bool`

**Args**
- `data` — Bytes to search.
- `suffix` — Required trailing bytes.

**Returns** — `true` if `data` ends with `suffix`. An empty suffix always matches. A longer
suffix always fails.

## Search and split

These functions work with arbitrary bytes. They preserve any UTF-8 boundaries
that the input and separator share. Use [`/utf8`](../utf8/README.md) to
validate a field if a separator can split a multi-byte sequence.

### `find`

Return the first byte offset of a match.

`fn find(data: &[u8], needle: &[u8]) -> Option<usize>`

**Args**
- `data` — Bytes to search.
- `needle` — Contiguous bytes to locate.

**Returns** — `Some(i)` with the zero-based byte index or `None` for no match.
An empty needle matches at zero. See [`bytes::find`](../bytes/README.md#find).

### `trim`

Borrow the region between the first and last non-whitespace bytes.

`fn trim(data: &[u8]) -> &[u8]`

**Args**
- `data` — Bytes to inspect.

**Returns** — A subslice without leading or trailing
[ASCII whitespace](../ascii/README.md#is_whitespace). An input consisting
only of whitespace gives an empty slice.

### `split_once`

Borrow the parts before and after the first separator.

`fn split_once(data: &[u8], sep: &[u8]) -> Option<(&[u8], &[u8])>`

**Args**
- `data` — Bytes to inspect.
- `sep` — Exact separator bytes.

**Returns** — `Some((head, tail))` excluding the separator. Either slice
can be empty. An empty or absent separator gives `None`.

**Example — extract a setting**

```some-lang
import /fmt as fmt;
import /string as s;
import /unwrap;

fn main() -> void {
    let setting = " key = a=b ";
    let (key, value) = s::split_once(setting, "=").unwrap();
    @(fmt::println) { "{} {}", s::trim(key), s::trim(value) };
}
```

```output
key a=b
```

### `Split` struct

Advance through borrowed fields with [`next`](../prelude/builtins/README.md#next).

`struct Split { private data: &[u8]; private sep: &[u8]; private lines: bool; private done: bool; }`

**Fields** — The cursor keeps the remaining input, separator, line mode
and completion flag private. Use `split` or `lines` to construct one.

**Lifetime** — The cursor borrows the input and separator. Each field
borrows the input directly. You can keep multiple fields after dropping
the cursor. The input must outlive those fields.

### `split`

Iterate over fields between non-overlapping occurrences of a separator.

`fn split(data: &[u8], sep: &[u8]) -> Split`

**Args**
- `data` — Bytes to split.
- `sep` — Literal separator, possibly multiple bytes.

**Returns** — A cursor that preserves empty fields at either end and
between adjacent separators. An empty separator gives one field containing
the entire input. Empty input gives one empty field.

### `lines`

Iterate over lines delimited by LF or CRLF.

`fn lines(data: &[u8]) -> Split`

**Args**
- `data` — Complete input, including any final unterminated line.

**Returns** — A cursor that strips each line ending and preserves lone CR
bytes. Empty input yields no lines. A final terminator adds no extra line.

**Example — read names from two lines**

```some-lang
import /fmt as fmt;
import /string as s;

fn main() -> void {
    let @rows = s::lines("Ada\r\nLin\n");
    for (line in &mut rows) {
        @(fmt::println) { line };
    }
}
```

```output
Ada
Lin
```

## Build byte arrays

### `replace`

Replace each non-overlapping match from left to right.

`fn replace(data: &[u8], old: &[u8], new: &[u8]) -> Array<u8>`

**Args**
- `data` — Source bytes.
- `old` — Sequence to replace.
- `new` — Replacement bytes. Use an empty slice to remove matches.

**Returns** — An independent array. An empty `old` leaves the contents unchanged.

### `join_with`

Copy fields into one array with a separator between successive fields.

`fn join_with(parts: &[&[u8]], sep: &[u8]) -> Array<u8>`

**Args**
- `parts` — Ordered field slices.
- `sep` — Bytes to insert, possibly empty.

**Returns** — A new array. No fields give an empty array. Empty fields
still count when inserting separators.

**Example — preserve a missing middle field**

```some-lang
import /fmt as fmt;
import /string as s;
import /iter;

fn main() -> void {
    let parts = s::split("one,,three", ",").collect();
    let row = s::join_with(&parts[..], "|");
    let filled = s::replace(&row[..], "||", "|two|");
    @(fmt::println) { &filled[..] };
}
```

```output
one|two|three
```

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Arrays, slices and text](../../skills/some-lang/references/03-collections.md)
