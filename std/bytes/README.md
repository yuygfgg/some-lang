# Byte buffers and binary fields with `/bytes`

Use `import /bytes as b;` to build buffers, compare byte slices and
read or write unsigned integers in a specified byte order. Inputs can
include zeros and invalid UTF-8.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Build a buffer](#build-a-buffer) | [`copy`](#copy) · [`append`](#append) |
| [Compare and search](#compare-and-search) | [`equal`](#equal) · [`compare`](#compare) · [`find`](#find) |
| [Binary integers](#binary-integers) | [`read_be`](#read_be) · [`read_le`](#read_le) · [`write_be`](#write_be) · [`write_le`](#write_le) |

[Arrays, slices and text](../../skills/some-lang/references/03-collections.md) · [Byte streams](../io/README.md) · [String operations](../string/README.md)

## Build a buffer

### `copy`

Copy a byte slice into a new array with the [prelude operation](../prelude/README.md#copy).

`owned interface<View -> Owned> fn copy(value: View) -> Owned = .copy;`

**Method** — `value.copy()`. For `value: &[u8]`, this is equivalent to
`b::copy(value)`.

**Args**
- `value` — Bytes to copy, possibly empty.

**Returns** — A new `Array<u8>` with the same length and contents.

### `append`

Copy a slice to the end of an array.

`fn append(out: &mut Array<u8>, data: &[u8]) -> void`

**Args**
- `out` — Exclusive access to the destination array.
- `data` — Source bytes from separate storage.

**Effect** — The array grows by `len(data)`. An empty slice leaves the array
unchanged. The operation can move the backing storage. It computes the same
capacity as repeated calls to `push` and grows the allocation at most once.

**Example — extend a message**

```some-lang
import /fmt as fmt;
import /bytes as b;

fn main() -> void {
    let @msg = b::copy("id=");
    b::append(&mut msg, "42");
    @(fmt::println) { &msg[..] };
}
```

```output
id=42
```

## Compare and search

### `equal`

Test whether two slices contain the same bytes.

`fn equal(a: &[u8], b: &[u8]) -> bool`

**Args**
- `a` — First byte sequence.
- `b` — Second byte sequence.

**Returns** — `true` for equal lengths and contents, including two empty slices.

### `compare`

Order two slices by their first differing unsigned byte.

`fn compare(a: &[u8], b: &[u8]) -> i32`

**Args**
- `a` — Left operand.
- `b` — Right operand.

**Returns** — `-1` if `a` comes first, `0` for equality or `1` if `b` comes
first. A proper prefix comes before the longer sequence.

### `find`

Locate the first occurrence of a byte sequence.

`fn find(data: &[u8], needle: &[u8]) -> Option<usize>`

**Args**
- `data` — Bytes to search.
- `needle` — Contiguous sequence to match.

**Returns** — `Some(index)` with a zero-based byte offset or `None` for
no match. An empty sequence matches at zero.

**Example — inspect a field name**

```some-lang
import /fmt as fmt;
import /bytes as b;
import /unwrap;

fn main() -> void {
    let field = "size=7";
    let i = b::find(field, "=").unwrap();
    let name = &field[..i];
    if (b::equal(name, "size") && b::compare(name, "type") < 0) {
        @(fmt::println) { &field[i + 1..] };
    }
}
```

```output
7
```

## Binary integers

The slice length sets the field width. Pass a subslice to limit an operation
to one field. The byte order does not depend on the host.

### `read_be`

Decode an unsigned integer with the most significant byte first.

`fn read_be(data: &[u8]) -> Option<u64>`

**Args**
- `data` — Complete field of one to eight bytes.

**Returns** — `Some(value)` for a valid width or `None` for any other width.

### `read_le`

Decode an unsigned integer with the least significant byte first.

`fn read_le(data: &[u8]) -> Option<u64>`

**Args**
- `data` — Complete field of one to eight bytes.

**Returns** — `Some(value)` for a valid width or `None` for any other width.

### `write_be`

Write an unsigned integer with the most significant byte first.

`fn write_be(dst: &mut [u8], value: u64) -> bool`

**Args**
- `dst` — Writable field of one to eight bytes.
- `value` — Integer that fits the field.

**Returns** — `true` after filling the field. An invalid width or an
integer that exceeds the field returns `false` and leaves `dst` unchanged.

### `write_le`

Write an unsigned integer with the least significant byte first.

`fn write_le(dst: &mut [u8], value: u64) -> bool`

**Args**
- `dst` — Writable field of one to eight bytes.
- `value` — Integer that fits the field.

**Returns** — `true` after filling the field. An invalid width or an
integer that exceeds the field returns `false` and leaves `dst` unchanged.

**Example — read the same two bytes in both orders**

```some-lang
import /fmt as fmt;
import /bytes as b;
import /unwrap;

fn main() -> void {
    let @field: [u8; 2] = [0, 0];
    if (!b::write_be(&mut field[..], 258)) { abort(); }
    let big = b::read_be(&field[..]).unwrap();
    let little = b::read_le(&field[..]).unwrap();
    @(fmt::println) { "{} {}", big, little };
}
```

```output
258 513
```
