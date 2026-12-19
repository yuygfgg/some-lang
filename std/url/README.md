# URL components and query parameters with `/url`

Use `import /url as url;` to encode a single component or exchange
ordered query parameters. The functions operate on bytes. Supply just
the component or query text, without the rest of the URL.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Components](#components) | [`percent_encode`](#percent_encode) · [`percent_decode`](#percent_decode) · [`Error`](#error-struct) |
| [Query strings](#query-strings) | [`Param`](#param-struct) · [`parse_query`](#parse_query) · [`encode_query`](#encode_query) |

[Arrays, slices and text](../../skills/some-lang/references/03-collections.md) · [HTTP messages](../http/README.md) · [Byte buffers](../bytes/README.md)

## Components

### `percent_encode`

Encode a single component with uppercase hexadecimal escapes.

`fn percent_encode(data: &[u8]) -> Array<u8>`

**Args**
- `data` — Unescaped bytes, including any non-ASCII or zero bytes.

**Returns** — A new array. ASCII letters, digits, `-`, `.`, `_` and `~` pass
through. All other bytes become `%HH`. A slash becomes `%2F` and a space
becomes `%20`.

### `percent_decode`

Decode percent escapes in a component.

`fn percent_decode(data: &[u8]) -> Result<Array<u8>, Error>`

**Args**
- `data` — Escaped bytes. Both hexadecimal cases are valid.

**Returns** — `Ok(bytes)` with independent storage. A literal `+` stays `+`.
The result can contain arbitrary bytes. Use
[`from_utf8`](../string/README.md#from_utf8) if you require UTF-8.

**Errors** — `Err(error)` at the first incomplete or invalid escape.

### `Error` struct

Identify a malformed percent escape.

`struct Error { offset: usize; }`

**Fields**
- `offset` — Zero-based byte index of the offending `%` in the complete
  input to `percent_decode` or `parse_query`.

**Example — encode a path component and recover the original bytes**

```some-lang
import /fmt as fmt;
import /url as url;
import /unwrap;

fn main() -> void {
    let encoded = url::percent_encode("x/y + z");
    @(fmt::println) { &encoded[..] };
    let decoded = url::percent_decode(&encoded[..]).unwrap();
    @(fmt::println) { &decoded[..] };
}
```

```output
x%2Fy%20%2B%20z
x/y + z
```

**Example — locate an invalid escape**

```some-lang
import /fmt as fmt;
import /url as url;
import /unwrap;

fn main() -> void {
    let error = url::percent_decode("abc%G0").unwrap_err();
    @(fmt::println) { error.offset };
}
```

```output
3
```

## Query strings

### `Param` struct

Own one decoded name and value.

`struct Param { name: Array<u8>; value: Array<u8>; }`

**Fields**
- `name` — Decoded bytes before the first equals sign.
- `value` — Decoded bytes after that sign, empty if the sign was absent.

### `parse_query`

Decode query parameters in input order.

`fn parse_query(data: &[u8]) -> Result<Array<Param>, Error>`

**Args**
- `data` — Query bytes without a leading `?` or a fragment.

**Returns** — `Ok(params)` with all nonempty fields, including repeated
names. The parser splits on `&` and the first `=` before decoding each
field. A literal `+` represents a space. Use `%2B` for a plus sign. Empty
input produces an empty array.

**Errors** — `Err(error)` at the first malformed escape. The parser
discards earlier parameters on failure.

### `encode_query`

Build a query from decoded parameters.

`fn encode_query(params: &[Param]) -> Array<u8>`

**Args**
- `params` — Borrowed sequence of name and value pairs in the desired order.

**Returns** — A new array of `name=value` fields separated by `&` without
a leading `?`. Each component uses [`percent_encode`](#percent_encode).
Empty values retain the equals sign.

**Example — preserve repeated names**

```some-lang
import /fmt as fmt;
import /url as url;
import /unwrap;

fn main() -> void {
    let params = url::parse_query("q=a+b&q=%26&flag").unwrap();
    let text = url::encode_query(&params[..]);
    @(fmt::println) { &text[..] };
}
```

```output
q=a%20b&q=%26&flag=
```
