# UUIDs with `/uuid`

Generate version 4 UUIDs and exchange UUIDs as text. Use `import /uuid as uuid;`.
[Set up Botan](../../docs/cli.md#botan-for-crypto-and-tls) for the random byte source.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Creation](#creation) | [`Uuid`](#uuid-struct) · [`new_v4`](#new_v4) |
| [Text](#text) | [`parse`](#parse) · [`format`](#format) |

[Standard library](../README.md) · [Byte arrays](../../skills/some-lang/references/03-collections.md) · [Random bytes](../crypto/README.md#fill_random) · [Hexadecimal](../encoding/README.md#hexadecimal)

## Creation

### `Uuid` struct

Store a copyable 128-bit identifier.

`struct Uuid { bytes: [u8; 16]; }`

**Fields**
- `bytes` — All 16 bytes in the order [`format`](#format) writes them.
  A value constructed from bytes can contain any version or variant.

### `new_v4`

Generate a random version 4 UUID.

`fn new_v4() -> Result<Uuid, crypto::Error>`

**Returns** — A UUID with 122 random bits from [`crypto::fill_random`](../crypto/README.md#fill_random).
The high nibble of byte 6 is `4`. The top two bits of byte 8 are `10` in binary.

**Errors** — `crypto::Error::Backend` if the random byte source fails.

**Example — check the generated version and variant**

```some-lang
import /fmt as fmt;
import /uuid as uuid;
import /unwrap;

fn main() -> void {
    let id = uuid::new_v4().unwrap();
    if ((id.bytes[8] >> 6) != 2) { abort(); }
    @(fmt::println) { id.bytes[6] >> 4 };
}
```

```output
4
```

## Text

### `parse`

Parse a hyphenated UUID of any version.

`fn parse(text: &[u8]) -> Result<Uuid, ParseError>`

**Args**
- `text` — Exactly 36 ASCII bytes. Separate five hexadecimal groups of
  8, 4, 4, 4 and 12 digits with hyphens. Either case is valid.

**Returns** — An independent identifier. The parser preserves the version
and variant bits.

**Errors** — `ParseError::Invalid` for an incorrect length, a misplaced
hyphen or an invalid hexadecimal digit.

### `format`

Format a UUID as lowercase hexadecimal text with hyphens.

`fn format(id: &Uuid) -> Array<u8>`

**Args**
- `id` — Identifier to borrow during formatting.

**Returns** — An owned array of 36 ASCII bytes.

**Example — normalize the letter case**

```some-lang
import /fmt as fmt;
import /uuid as uuid;
import /unwrap;

fn main() -> void {
    let id = uuid::parse("00112233-4455-4677-8899-AABBCCDDEEFF").unwrap();
    let text = uuid::format(&id);
    @(fmt::println) { &text[..] };
}
```

```output
00112233-4455-4677-8899-aabbccddeeff
```

[Quick lookup](#quick-lookup)
