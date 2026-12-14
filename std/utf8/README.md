# UTF-8 decoding with `/utf8`

Use `decode` to walk a byte slice one Unicode scalar at a time. It returns
the scalar as a `u32` and the number of bytes to advance. This loop borrows
the original bytes for each call to `print`.

```some-lang
import /utf8 as utf8;

fn lines(data: &[u8]) -> Result<void, utf8::Utf8Error> {
    let @i: usize = 0;
    while (i < len(data)) {
        let (_, size) = utf8::decode(data, i)?;
        print(&data[i..i+size]);
        print("\n");
        i += size;
    }
    Result::Ok(())
}

fn main() -> void {
    match (lines("Aé水🌙")) {
        Result::Ok(()) => {},
        Result::Err(e) => { print("invalid byte at "); print_i64(e.offset as i64); },
    }
}
```

```output
A
é
水
🌙
```

| Call | Result |
| --- | --- |
| `decode(data, i)` | `Result<(u32, usize), Utf8Error>` for the scalar at byte `i`. Returns an error with `offset == i` for malformed input there or an out-of-bounds index |
| `width(data, i)` | Width in bytes from 1 to 4, or zero in the same error cases |
| `validate(data)` | `Result<void, Utf8Error>` with the byte offset of the first invalid sequence |
| `append_scalar(&mut out, cp)` | Append the UTF-8 bytes to an `Array<u8>`. A surrogate or value above U+10FFFF returns `false` and leaves the output unchanged |

The decoder rejects stray continuation bytes, truncated and overlong
sequences, surrogates and values above U+10FFFF. Offsets are relative to
the supplied slice. For example, `decode("é", 1)` reports offset 1 because
the second byte of `é` cannot start a sequence.

[`/string`](../string/README.md) provides owned text and also exports
`Utf8Error`, `validate`, `width` and `append_scalar`. Use
[`/unicode`](../unicode/README.md) to inspect the decoded code points.

[Standard library](../README.md)
