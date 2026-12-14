# Owned UTF-8 strings with `/string`

A literal such as `"café"` has type `&[u8]`. A slice borrows its source and
can end in the middle of a character. Import `/string` to store validated text
independently of a read buffer. `String` is an ordinary library struct with
private storage. Use `import /string as str;` and `str::String` for a qualified
name.

```some-lang
import /string;

fn greeting(name: &[u8]) -> Result<String, Utf8Error> {
    let @s = "Hello, ".to_string()?;
    s.push_str(name)?;
    s.push_str("!\n")?;
    Result::Ok(move s)
}

fn main() -> void {
    match (greeting("世界")) {
        Result::Ok(s) => print(s.as_bytes()),
        Result::Err(e) => print_i64(e.offset as i64),
    }
}
```

```output
Hello, 世界!
```

| Operation | Ownership and failure |
| --- | --- |
| `new()` | Create an empty `String` |
| `from(data)` or `data.to_string()` | Validate and copy `&[u8]` into `Result<String, Utf8Error>` |
| `from_utf8(move bytes)` | Consume an `Array<u8>` and reuse its allocation on success. The buffer is dropped on error |
| `s.push_str(data)` | Append a borrowed slice. Failure returns `Utf8Error` and leaves `s` unchanged |
| `s.as_bytes()`, `s.byte_len()` | Borrow the bytes or get their count as `usize` |
| `into_bytes(move s)` | Transfer the underlying `Array<u8>` to the caller |
| `clone(&s)` | Copy the contents into independent storage |
| `equal(a, b)`, `starts_with(a, prefix)`, `ends_with(a, suffix)` | Compare byte slices exactly, including embedded zeros |
| `validate(data)` | Check a slice without copying. `Utf8Error.offset` is the start of the first invalid sequence in this slice |
| `width(data, i)` | Return the length in bytes of the scalar starting at byte `i`, or zero for an invalid sequence or out-of-bounds index |
| `append_scalar(&mut bytes, code)` | Append the UTF-8 encoding of a `u32` to a byte array. Surrogates and values above U+10FFFF return `false` without writing |

## Cloning and formatting

A clone owns its contents. This program appends a unit to a copy, then
prints both strings through [`/fmt`](../fmt/README.md).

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

The name occupies five bytes. Appending a space, a degree sign and the
letter C adds four more. A byte slice can split a character. For example,
validating `&"café"[..4]` reports offset 3, where the incomplete `é` begins.
[`/utf8`](../utf8/README.md) provides the same validation and encoding
operations and can decode one scalar at a time with `utf8::decode`.

Pass `s.as_bytes()` to `print`, [`/io`](../io/README.md), and [`json::parse`](../json/README.md).
A named view keeps the string borrowed until that view is released. Drop the
view before appending or moving the string.

[Standard library](../README.md) · [Arrays, slices and text](../../skills/some-lang/references/03-collections.md)
