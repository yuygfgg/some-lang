# Typed JSON with `/json`

Import `/string` for owned UTF-8 text and `/json` for typed JSON. Place
`@(json::derive)` on a declaration to generate the two interface implementations
in the declaring module. A program can keep using the original types and
ordinary `match`, `move`, and `?` expressions.

```some-lang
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
        Result::Ok(s) => { print(s.as_bytes()); print("\n"); },
        Result::Err(e) => { print("invalid report at byte "); print_i64(e.offset as i64); },
    }
}
```

```output
{"label":"café","readings":[3,5],"status":{"Ready":null},"note":null}
```

The decoder accepts keys in any order. Encoding follows declaration order and
uses compact JSON. The input buffer can be released after decoding an owned
report. Encoding borrows it, so the report can be used again.

## Choosing an operation

All these calls return `Result<_, json::Error>`.

| Call | Success value |
| --- | --- |
| `json::parse::<T>(data)` | A `T` decoded from one complete `&[u8]`, allowing surrounding JSON whitespace |
| `json::to_string(&value)` or `value.json::to_json()` | An owned [`String`](../string/README.md) |
| `json::to_vec(&value)` | An owned `Array<u8>` for I/O |
| `json::encode(&value, &mut out)` | `()` after appending one value to an existing `Array<u8>`. An error may leave a partial value |
| `json::read::<T>(&mut c)` | One value at a cursor, leaving the following delimiter for the caller. A failed read leaves the cursor unchanged |

Use `json::cursor(data)` to create a cursor and `json::position(&c)` for the
current byte offset. Prefer `parse` for a whole document. A cursor also lets
a custom decoder use `json::expect(c, token)?`, `json::take(c, token)` and
`json::skip(c)?`. These operations consume leading whitespace. `skip` validates
the complete value that it discards.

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

## Field and variant rules

Use the language's transformation closure to pass rules at compile time.
The following declaration accepts `{"stationId":7}` and rejects an extra key.

```text
@(|f| json::derive_with(f, &[
    json::Rule::Rename("station_id", "stationId"),
    json::Rule::DenyUnknown,
]))
struct Station { station_id: u32; label: Option<String>; }
```

- `Rename` applies in both directions to one field or enum variant. Unknown source names, conflicting wire names and repeated renames fail expansion.
- Unknown struct members are validated and skipped by default. `DenyUnknown` rejects them. Repeated known keys always fail, even if the first value was `null` or the second key used an escape.
- Missing fields explicitly declared as `Option<T>` become `None`. Other fields are required, including a field declared as a type parameter `T`. The transform examines the declared syntax before generic instantiation.
- A decoded record indexes its members by byte position and then reads them with the declared types. Extra members need no dynamic JSON tree. Arrays and objects can nest up to 128 levels, including ignored members.

## Encoding a borrowed reply

A station sends `stationId`, a label and a list of readings. The receiver
uses `station_id` internally and sends back only the identifier and label.
The reply borrows the label from the decoded batch.

```some-lang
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
    print(reply.as_bytes());
    print("\n");
    Result::Ok(())
}

fn main() -> void {
    let line = r#"{"stationId":42,"label":"caf\u00e9","readings":[7,9]}"#;
    match (respond(line)) {
        Result::Ok(()) => {},
        Result::Err(e) => { print("invalid message at byte "); print_i64(e.offset as i64); },
    }
}
```

```output
{"id":42,"label":"café"}
```

The batch must stay alive while the receipt borrows its label. The encoded
string owns its bytes and can outlive both records.

## Custom representations

Use `@(json::derive_encode)` or `@(json::derive_decode)` for just one direction.
Each transformation keeps the declared generic bounds and adds its own operation
bound. For example, a borrowed field of type `&[u8]` works in an encode-only
record. A generic caller can require `T: json::encode` or `T: json::decode`.

The following operations give a record the representation of a single integer.
They work inside derived records and collections as well.

```text
struct Code { value: u16; }

impl json::encode(v: &Code, out: &mut Array<u8>) {
    json::encode(&(*v).value, out)
}

impl json::decode(c: &mut json::Cursor) -> Result<Code, json::Error> {
    Result::Ok(Code { value: json::read::<u16>(c)? })
}
```

A custom implementation must write or consume exactly one value.
The [derive implementation](derive.lang) uses [`/meta`](../../docs/meta.md)
and introduces a fresh import alias. `import /json as j;` with `@(j::derive)`
therefore works too.

## Errors

`json::Error` contains `kind: json::Kind` and `offset: usize`. During parsing,
the offset is a zero-based byte position in the original input, possibly the
end of input. A missing field points at the closing brace. Duplicate and
unknown keys point at the opening quote. Conversion overflow points at the
number's first byte. During encoding, invalid UTF-8 points into the offending
slice and a non-finite float points at its destination in the output.

Match on `e.kind` to distinguish `Syntax`, `TrailingData`, `InvalidNumber`,
`OutOfRange`, `InvalidString`, `InvalidUtf8`, `MissingField`, `DuplicateField`,
`UnknownField`, `UnknownVariant`, and `DepthLimit`. Malformed input can be
rejected during structural validation before a field conversion runs.

[Standard library](../README.md) · [Owned UTF-8 strings](../string/README.md)
