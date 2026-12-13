# Files and byte streams with `/io`

Use `io::stdin()`, `io::stdout()` and `io::stderr()` for the standard
streams. This example copies the input in chunks. A four-byte buffer
is enough even when the input is longer.

```some-lang
import /io as io;

fn main() -> void {
    let @buf: [u8; 4] = [0, 0, 0, 0];
    match (io::copy(io::stdin(), io::stdout(), &mut buf[..])) {
        Result::Ok(_) => {},
        Result::Err(_) => abort(),
    }
}
```

```stdin
north
south
```

```output
north
south
```

## Choosing a transfer

The following operations return `Result<_, io::IoError>`. A read takes
a writable byte slice and a write takes a shared byte slice.

| Call | Success value |
| --- | --- |
| `io::read(fd, dst)`, `io::write(fd, src)` | The number of bytes transferred, which may be shorter than the buffer |
| `io::read_exact(fd, dst)`, `io::write_all(fd, src)` | `()` once the whole slice has been transferred |
| `io::copy(src, dst, buf)` | The total byte count copied until a zero-length read |
| `io::read_to_end(fd, buf)` | An owned `Array<u8>` containing all bytes read |
| `io::read_file(path, buf)`, `io::write_file(path, src)` | The file contents or `()` after writing. Both helpers close the file |

After a short read of `n` bytes, process only `&buf[..n]`. On a regular
file or TCP stream a zero-byte read into a nonempty buffer indicates EOF.
A terminal timeout can also return zero. For a stream that stays open, use
a read loop and keep any incomplete record for the next read.

## File ownership

`io::open_read(path)`, `io::create(path)` and `io::append(path)` return
an owned `io::File` on success. Paths are byte slices. Both `create` and
`write_file` truncate an existing file.

`io::descriptor(&file)` returns a copyable `io::Fd`. Each copy keeps the
file borrowed, including one stored by a [formatter](../fmt/README.md).
End those borrows before calling `io::close(move file)` to check the
close result. A file also closes automatically at scope exit.

## Errors

- `Os(code)` carries a positive system error number.
- `UnexpectedEof` means `read_exact` encountered a zero-byte read before filling the destination.
- `WriteZero` means a write made no progress while bytes remained.
- `EmptyBuffer` means `copy`, `read_to_end` or `read_file` received an empty workspace.

An error can occur after some bytes have already reached the destination.
For a custom transfer loop, `io::wait_readable(fd)` and
`io::wait_writable(fd)` wait for descriptor readiness. The
[network module](../net/README.md) uses them for socket operations.

[Standard library](../README.md) · [Input, output and pipelines](../../skills/some-lang/references/07-io.md)
