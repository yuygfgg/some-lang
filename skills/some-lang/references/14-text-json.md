# 14 Strings and JSON

The service in [Chapter 13](13-services.md) used a fixed number of bytes for each reading. A station that sends its name and a batch of readings needs a way to represent variable-length text and arrays. Suppose one message contains the following document.

```json
{"stationId":42,"label":"caf\u00e9","readings":[7,9]}
```

The program needs to keep the decoded label after reusing its input buffer. It also needs to distinguish a missing reading from a malformed one. This chapter uses two standard library modules. `/string` owns and validates text. `/json` converts between JSON documents and some-lang values.

## 14.1 Owning UTF-8 Text

A literal such as `"café"` has type `&[u8]`. This makes it convenient to pass a literal, a range of a file buffer, or the contents of a string to the same function. A slice borrows its source. To keep an independent label, use the `String` type exported by `/string`.

```some-lang
import /string;
import /fmt as fmt;

fn show(data: &[u8]) -> Result<void, Utf8Error> {
    let name = data.to_string()?;
    let @label = clone(&name);
    label.push_str(" °C")?;
    let size = label.byte_len();
    fmt::println("{} → {} ({} bytes)", &[&name, &label, &size]);
    Result::Ok(())
}

fn main() -> void {
    match (show("café")) {
        Result::Ok(()) => {},
        Result::Err(e) => { print("invalid UTF-8 at byte "); print_i64(e.offset as i64); },
    }
}
```

```output
café → café °C (9 bytes)
```

The two strings have independent storage. Appending a space, a degree sign, and the letter C adds four bytes. Both `é` and `°` occupy two bytes each. The original name still contains five bytes.

The constructor `data.to_string()` checks the slice before copying it. This matters even for a slice of a literal. The range `&"café"[..4]` ends in the middle of `é`. A validation error reports the start of the invalid sequence at byte 3. The same check takes place before `push_str` modifies its receiver. The offset on failure is relative to the proposed suffix.

| What the caller has | Operation | Result |
| --- | --- | --- |
| No initial data | `new()` | Empty `String` |
| Borrowed bytes | `from(data)?` or `data.to_string()?` | A validated copy |
| Owned bytes from a file | `from_utf8(move bytes)?` | A string using the existing allocation. On error the buffer is dropped |
| A string needed again later | `s.as_bytes()` | A borrowed `&[u8]` for `print`, `/io`, or a parser |
| A string whose storage can be transferred | `into_bytes(move s)` | The owned `Array<u8>` |

The functions `equal`, `starts_with`, and `ends_with` compare byte slices. For example, `starts_with(label.as_bytes(), "caf")` tests a prefix without copying the label. If you prefer a module alias, write `import /string as str;`, `str::String`, and `str::as_bytes(&label)`.

## 14.2 Decoding a JSON Record

A receiver first identifies one complete document using its transport protocol. It passes the bytes to `json::parse::<T>`. The type argument describes the data expected by the application. The input may contain whitespace before or after the document. A second document or any other trailing data produces an error.

Use `@(json::derive)` on a struct to generate both JSON operations. The following program accepts an optional flag that older stations omit.

```some-lang
import /string;
import /json as json;

@(json::derive)
struct Batch {
    label: String;
    readings: Array<i64>;
    active: Option<bool>;
}

fn normalize(data: &[u8]) -> Result<String, json::Error> {
    let batch = json::parse::<Batch>(data)?;
    batch.json::to_json()
}

fn main() -> void {
    let line = r#"{"readings":[7,9], "label":"caf\u00e9"}"#;
    match (normalize(line)) {
        Result::Ok(s) => { print(s.as_bytes()); print("\n"); },
        Result::Err(e) => { print("invalid batch at byte "); print_i64(e.offset as i64); },
    }
}
```

```output
{"label":"café","readings":[7,9],"active":null}
```

The decoder resolves the escape `\u00e9` and stores the resulting UTF-8 bytes in the label. The record owns the label and the array, so the input can now be reused. The encoder writes the fields in declaration order. It turns the absent flag into `null`.

The receiver call `batch.json::to_json()` is equivalent to `json::to_string(&batch)`. Both borrow the record. For a file or network stream, `json::to_vec(&batch)?` produces an `Array<u8>`. To append to an existing buffer, call `json::encode(&batch, &mut out)?`. A failed append can leave a partial document in the buffer.

## 14.3 Field Names and Borrowed Output

The message at the start of this chapter spells a key `stationId`. The program can keep the local name `station_id` by passing a rename rule. The server only needs to send the identifier and label back. A second record borrows the label and describes the smaller reply.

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

The input label stays alive through encoding. The result has its own storage. The program can read both values until they leave scope.

Use `@(json::derive_decode)` for input only and `@(json::derive_encode)` for output only. A derived struct includes **private fields**. Define a separate output record like `Receipt` to control which data leaves the program.

## 14.4 Choosing a Representation

| some-lang value | JSON |
| --- | --- |
| `()`, `true`, `false` | `null`, `true`, `false` |
| Signed and unsigned integers, including `usize` | Integer in the destination type's range |
| `f32`, `f64` | Finite number rounded to the destination precision |
| `String` or a borrowed `&[u8]` on output | UTF-8 string with JSON escapes |
| `Array<T>` | Array of values. An `Array<u8>` holds numbers |
| `Option::Some(x)` or `Box<T>` | Representation of the contained value |
| `Option::None` | `null` |

An enum can represent replies with different payloads. Each value becomes an object containing one key. The variant name is the key. A unit variant carries `null`, a single payload is written directly, and several payloads form an array of the declared length.

```text
@(json::derive)
enum State { Ready, Failed(i64), Range(i64, i64) }
```

| Value | Encoded form |
| --- | --- |
| `State::Ready` | `{"Ready":null}` |
| `State::Failed(-1)` | `{"Failed":-1}` |
| `State::Range(2, 5)` | `{"Range":[2,5]}` |

The same rename rule works on a variant. For a generic record, each generated implementation preserves the declared bounds and adds its own operation bound. A generic function can ask for `T: json::encode` or `T: json::decode`.

For a special representation, implement an operation directly. The following record uses a single integer on the wire. The same code works when a `Code` is nested inside another record.

```text
struct Code { value: u16; }

impl json::encode(v: &Code, out: &mut Array<u8>) {
    json::encode(&(*v).value, out)
}

impl json::decode(c: &mut json::Cursor) -> Result<Code, json::Error> {
    Result::Ok(Code { value: json::read::<u16>(c)? })
}
```

## 14.5 Diagnosing a Rejected Document

A `json::Error` has a `kind` and a zero-based byte `offset`. The offset in a decoding error refers to the original document, even inside a nested field. Match on `e.kind` to distinguish the following cases.

- `MissingField` points at the closing brace. Only a field explicitly declared as `Option<T>` can be absent. A present `null` also decodes as `Option::None`.
- `DuplicateField` points at the repeated key. Escape sequences are decoded before comparing names.
- Unknown keys are checked and skipped by default. Add `json::Rule::DenyUnknown` to the list of rules for a struct to return `UnknownField` instead. Unknown enum tags always produce `UnknownVariant`.
- `InvalidNumber` and `OutOfRange` distinguish invalid numeric forms from values that cannot fit the target. An integer field rejects a fraction or exponent. Non-finite floats cannot be encoded.
- `Syntax`, `InvalidString`, `InvalidUtf8`, and `TrailingData` identify malformed input. Nesting beyond 128 objects or arrays produces `DepthLimit`, including in skipped values.

**Exercise** Add a required `station_id` and a rename rule to the example in Section 14.2. Test a missing identifier, a duplicate identifier, and an extra key whose value contains an invalid escape. Then enable `DenyUnknown` and compare the errors for a well-formed extra key.

[Previous chapter](13-services.md) · [Contents](../SKILL.md)
