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

Pass `s.as_bytes()` to `print`, `/io`, and [`json::parse`](../json/README.md).
A named view keeps the string borrowed until that view is released. Drop the
view before appending or moving the string. `/fmt` accepts a borrowed string
directly. For two strings, use `fmt::println("{} {}", &[&first, &last])`.
