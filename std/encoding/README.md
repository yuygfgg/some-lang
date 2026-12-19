# Binary text encodings

Use `import /encoding/hex as hex;` for hexadecimal bytes.
Use `import /encoding/base64 as b64;` for standard or URL-safe Base64.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Hexadecimal](#hexadecimal) | [`hex::encode`](#hexencode) · [`hex::decode`](#hexdecode) · [`hex::Error`](#hexerror-enum) |
| [Base64](#base64) | [`b64::encode`](#b64encode) · [`b64::decode`](#b64decode) · [`b64::Error`](#b64error-enum) |
| [URL-safe Base64](#url-safe-base64) | [`b64::encode_url`](#b64encode_url) · [`b64::decode_url`](#b64decode_url) |

[Standard library](../README.md) · [Byte slices](../../skills/some-lang/references/03-collections.md) · [Integer bases](../num/README.md#integer-bases) · [UUIDs](../uuid/README.md)

All functions borrow the input only during the call. Each result array owns
its bytes. Decoders reject whitespace and discard partial output on failure.

## Hexadecimal

### `hex::Error` enum

Identify malformed hexadecimal input.

`enum Error { OddLength, InvalidDigit(usize) }`

**Variants**
- `OddLength` — The text has an incomplete byte.
- `InvalidDigit(offset)` — The zero-based byte index of the first non-hexadecimal digit.

### `hex::encode`

Write two lowercase hexadecimal digits for each byte.

`fn encode(data: &[u8]) -> Array<u8>`

**Args**
- `data` — Arbitrary bytes, including empty input.

**Returns** — An ASCII array without separators or a prefix.

### `hex::decode`

Read hexadecimal digit pairs in order.

`fn decode(text: &[u8]) -> Result<Array<u8>, Error>`

**Args**
- `text` — Zero or more pairs of ASCII hexadecimal digits in either case.

**Returns** — One byte per pair.

**Errors** — [`OddLength` or `InvalidDigit`](#hexerror-enum).
The decoder checks the length first.

**Example — normalize hexadecimal bytes**

```some-lang
import /fmt as fmt;
import /encoding/hex as hex;
import /unwrap;

fn main() -> void {
    let bytes = hex::decode("00Af12").unwrap();
    let text = hex::encode(&bytes[..]);
    @(fmt::println) { &text[..] };
}
```

```output
00af12
```

## Base64

### `b64::Error` enum

Identify a Base64 decoding failure.

`enum Error { InvalidLength, InvalidByte(usize), NonZeroPaddingBits }`

**Variants**
- `InvalidLength` — The standard input length is not a multiple of four,
  or the last group has only one data character.
- `InvalidByte(offset)` — The zero-based byte index of a character outside
  the selected alphabet, including an unexpected `=`.
- `NonZeroPaddingBits` — Unused low bits in the last character are nonzero.

### `b64::encode`

Encode a byte sequence with the standard Base64 alphabet.

`fn encode(data: &[u8]) -> Array<u8>`

**Args**
- `data` — Arbitrary bytes, including empty input.

**Returns** — ASCII bytes with `+` and `/` as the last two alphabet
characters. The final group has zero, one or two `=` padding characters.

### `b64::decode`

Read a complete standard Base64 value.

`fn decode(text: &[u8]) -> Result<Array<u8>, Error>`

**Args**
- `text` — Standard Base64 bytes, including any required `=` padding.

**Returns** — The original bytes. Empty text yields an empty array.

**Errors** — [`InvalidLength`, `InvalidByte` or `NonZeroPaddingBits`](#b64error-enum).

**Example — encode and recover a word**

```some-lang
import /fmt as fmt;
import /encoding/base64 as b64;
import /unwrap;

fn main() -> void {
    let text = b64::encode("hello");
    let data = b64::decode(&text[..]).unwrap();
    @(fmt::println) { &text[..] };
    @(fmt::println) { &data[..] };
}
```

```output
aGVsbG8=
hello
```

## URL-safe Base64

### `b64::encode_url`

Encode a byte sequence as unpadded URL-safe Base64.

`fn encode_url(data: &[u8]) -> Array<u8>`

**Args**
- `data` — Arbitrary bytes, including empty input.

**Returns** — ASCII bytes with `-` and `_` as the last two alphabet
characters. The encoder omits `=` padding.

### `b64::decode_url`

Read a complete unpadded URL-safe Base64 value.

`fn decode_url(text: &[u8]) -> Result<Array<u8>, Error>`

**Args**
- `text` — URL-safe Base64 bytes without `=` padding.

**Returns** — The original bytes. Empty text yields an empty array.

**Errors** — [`InvalidLength`, `InvalidByte` or `NonZeroPaddingBits`](#b64error-enum).

**Example — encode a binary identifier**

```some-lang
import /fmt as fmt;
import /encoding/base64 as b64;
import /unwrap;

fn main() -> void {
    let text = b64::encode_url(&[251, 255]);
    let bytes = b64::decode_url(&text[..]).unwrap();
    if (bytes[0] != 251 || bytes[1] != 255) { abort(); }
    @(fmt::println) { &text[..] };
}
```

```output
-_8
```

[Quick lookup](#quick-lookup)
