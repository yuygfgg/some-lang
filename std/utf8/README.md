# UTF-8 decoding with `/utf8`

Use `/utf8` to read and write Unicode scalars in byte buffers. Use
[`/string`](../string/README.md) for owned text and [`/unicode`](../unicode/README.md)
for character properties.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Decode one scalar](#decode-one-scalar) | [`decode`](#decode) · [`width`](#width) |
| [Validation and encoding](#validation-and-encoding) | [`Utf8Error`](#utf8error-struct) · [`validate`](#validate) · [`append_scalar`](#append_scalar) |

[Walk a string](#decode) · [Standard library](../README.md)

## Decode one scalar

Positions count bytes from zero within the supplied slice. The decoder examines one sequence
at the requested position. Earlier and later sequences can be invalid.

### `decode`

Read one Unicode scalar and its encoded length.

`fn decode(data: &[u8], i: usize) -> Result<(u32, usize), Utf8Error>`

**Args**
- `data` — Borrowed bytes containing the sequence.
- `i` — Byte offset of its leading byte. Start at zero and advance by the returned width.

**Returns** — `Ok((code, size))`. `code` is the scalar value. `size` is 1 to 4 bytes. The
original bytes occupy `data[i..i+size]`.

**Errors** — `Err(Utf8Error { offset: i })` for an invalid or incomplete sequence, a
continuation byte at `i`, or `i >= len(data)`.

**Example** — In `"aé"`, byte 1 gives `Ok((233, 2))`. Byte 2 is a continuation, so `decode`
reports offset 2 and `width` returns zero.

**Example — advance by the width of each scalar**

```some-lang
import /fmt as fmt;
import /utf8 as utf8;

fn lines(data: &[u8]) -> Result<void, utf8::Utf8Error> {
    let @i: usize = 0;
    while (i < len(data)) {
        let (_, size) = utf8::decode(data, i)?;
        @(fmt::println) { &data[i..i+size] };
        i += size;
    }
    Result::Ok(())
}

fn main() -> void {
    match (lines("Aé€🌙")) {
        Result::Ok(()) => {},
        Result::Err(e) => { @(fmt::println) { "invalid byte at {}", e.offset }; },
    }
}
```

```output
A
é
€
🌙
```

### `width`

Measure a sequence without computing its scalar value.

`fn width(data: &[u8], i: usize) -> usize`

**Args** — Same as [`decode`](#decode).

**Returns** — The valid sequence length in bytes, or `0` for invalid input or an index at or
past the end. Check for zero before advancing a loop.

## Validation and encoding

The paths `/utf8/encoding`, `/string/utf8` and `/string` all expose `Utf8Error`, `validate`,
`width` and `append_scalar`. Import `/utf8` for `decode`.

### `Utf8Error` struct

Identify a failed UTF-8 read or validation.

**Fields**
- `offset: usize` — Zero-based byte index of the attempted sequence start. A bad
  continuation can cause an error at the preceding lead byte.

### `validate`

Check an entire byte slice from left to right.

`fn validate(data: &[u8]) -> Result<void, Utf8Error>`

**Args**
- `data` — The complete input. Embedded zero bytes are valid.

**Returns** — `Ok(())` for well-formed UTF-8, including empty input. Leaves the slice unchanged.

**Errors** — `Err(Utf8Error)` at the first failed sequence. A truncated final sequence is an
error even when more bytes may arrive later.

The decoder rejects stray continuation bytes, truncated and overlong sequences,
surrogates and code points above U+10FFFF.

### `append_scalar`

Encode one scalar and append its bytes.

`fn append_scalar(out: &mut Array<u8>, x: u32) -> bool`

**Args**
- `out` — Growable destination. Existing bytes stay in place logically and need not form
  valid text.
- `x` — A code point from zero through `0x10FFFF` outside the surrogate range `0xD800`
  through `0xDFFF`.

**Returns** — `true` after appending 1 to 4 bytes. `false` for an invalid scalar, with
length and contents unchanged.

[Quick lookup](#quick-lookup) · [Standard library](../README.md)
