# Files and byte streams with `/io`

Use `import /io as io;` for files and byte streams.
Use `io::stdin()`, `io::stdout()` and `io::stderr()` for the standard
streams. Use `File` to own a descriptor and `Fd` to borrow one.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Descriptors and failures](#descriptors-and-failures) | [`Fd`](#fd-struct) · [`File`](#file-struct) · [`IoError`](#ioerror-enum) · [`stdin`](#stdin) · [`stdout`](#stdout) · [`stderr`](#stderr) |
| [I/O deadlines](#io-deadlines) | [`Deadline`](#deadline-struct) · [`deadline_after_ms`](#deadline_after_ms) · [`no_deadline`](#no_deadline) · [`expired`](#expired) · [`with_deadline`](#with_deadline) |
| [Open and close files](#open-and-close-files) | [`open_read`](#open_read) · [`create`](#create) · [`append`](#append) · [`descriptor`](#descriptor) · [`close`](#close) |
| [File position and length](#file-position-and-length) | [`SeekFrom`](#seekfrom-enum) · [`seek`](#seek) · [`position`](#position) · [`length`](#length) · [`set_len`](#set_len) · [`sync_all`](#sync_all) |
| [Buffered input](#buffered-transfers) | [`BufReader`](#bufreader-struct) · [`buf_reader`](#buf_reader) · [`read_buffered`](#read_buffered) · [`read_line`](#read_line) |
| [Buffered output](#bufwriter-struct) | [`BufWriter`](#bufwriter-struct) · [`buf_writer`](#buf_writer) · [`write_buffered`](#write_buffered) · [`flush`](#flush) |
| [Transfer a slice](#transfer-a-slice) | [`read`](#read) · [`read_exact`](#read_exact) · [`write`](#write) · [`write_all`](#write_all) |
| [Whole streams and paths](#whole-streams-and-paths) | [`copy`](#copy) · [`read_to_end`](#read_to_end) · [`read_file`](#read_file) · [`write_file`](#write_file) |
| [Readiness and native descriptors](#readiness-and-native-descriptors) | [`wait_readable`](#wait_readable) · [`wait_writable`](#wait_writable) · [`FdSlot`](#fdslot-type) · [`acquire`](#acquire) · [`some_fd_store`](#some_fd_store) · [`raw_fd`](#raw_fd) |
| [Byte helpers](#byte-helpers) | [`some_async_fd_write`](#some_async_fd_write) · [`count`](#count) · [`stdout_write_all`](#stdout_write_all) · [`write_all_with`](#write_all_with) |

[Copy standard input](#copy) · [Files and directories](../fs/README.md) · [Standard library](../README.md) · [Input, output and pipelines](../../skills/some-lang/references/08-io.md)

## Descriptors and failures

### `Fd` struct

A copyable view used by the transfer and readiness functions. Copies share the
underlying file position and preserve the deadline and any loan on a `File`.
New descriptors have [no deadline](#no_deadline).

**Lifetime** — End every copy before moving or closing its owner. Standard descriptors do
not borrow a local file.

### `File` struct

Own one operating system descriptor. Opening a path or acquiring a native descriptor creates
this owner. Dropping it closes the descriptor and discards the close status.

**See also** — Use `descriptor` for ordinary transfers and `close` to check cleanup.

### `IoError` enum

Classify a failed transfer or descriptor operation. The path `/io/error` exports this same type.

**Variants**
- `Os(i32)` — The positive operating system error number, such as `EINVAL`. Numeric values
  can depend on the platform.
- `WriteZero` — A full write still had bytes to transfer when a write reported zero progress.
- `UnexpectedEof` — An exact read encountered a zero-byte result before filling the
  requested slice.
- `EmptyBuffer` — A copying or accumulation loop received a zero-length work buffer.
- `TimedOut` — The local [deadline](#deadline-struct) expired. An operating
  system timeout still reports `Os(code)`.

### `stdin`

Access standard input.

`fn stdin() -> Fd`

**Returns** — An `Fd` for descriptor 0. Read from it with `read` or `read_to_end`.

### `stdout`

Access standard output.

`fn stdout() -> Fd`

**Returns** — An `Fd` for descriptor 1, also used by [`@(fmt::println)`](../fmt/README.md#println).

### `stderr`

Access the diagnostic stream.

`fn stderr() -> Fd`

**Returns** — An `Fd` for descriptor 2. Output can be redirected separately from `stdout`.

[Quick lookup](#quick-lookup)

## I/O deadlines

### `Deadline` struct

A copyable point on the monotonic clock, or [no time limit](#no_deadline).
The field is private. Each copy refers to the same instant. Reuse one
value across connection setup, short reads and retries to limit their
combined wait. Create a new value to start a new interval.

### `deadline_after_ms`

Set a time limit relative to the current monotonic clock reading.

`fn deadline_after_ms(delay: u32) -> Deadline`

**Args**
- `delay` — Milliseconds from this call. Zero gives an expired deadline.

**Returns** — A [`Deadline`](#deadline-struct) for [`with_deadline`](#with_deadline),
[`net::connect_until`](../net/README.md#connect_until) or
[`net::accept_until`](../net/README.md#accept_until). The interval starts
when you call `deadline_after_ms`, even if you perform I/O later.

### `no_deadline`

Allow an operation to wait without a local time limit.

`fn no_deadline() -> Deadline`

**Returns** — A deadline that never expires. Pass it to
[`with_deadline`](#with_deadline) to clear a deadline in the returned view.

### `expired`

Check a deadline without waiting.

`fn expired(deadline: Deadline) -> bool`

**Args**
- `deadline` — The time limit to check.

**Returns** — `true` when the clock has reached or passed the deadline.
Returns `false` for `no_deadline()`. A future deadline can expire after
this check. Handle `IoError::TimedOut` at the I/O call.

### `with_deadline`

Use a deadline for transfers and readiness waits through one descriptor view.

`fn with_deadline(@fd: Fd, deadline: Deadline) -> Fd`

**Args**
- `fd` — A view of a socket or pipe. For TCP, get the view from
  [`net::descriptor`](../net/README.md#descriptor).
- `deadline` — The absolute time limit to apply, or `no_deadline()`.

**Returns** — A copy of `fd` with the specified deadline. It keeps the same
owner borrowed. Other copies and the OS descriptor keep their settings.

**Errors** — Creating the view performs no I/O. A transfer or readiness
wait through the view returns `TimedOut` if the deadline has already
expired or expires while waiting. An active deadline on an unsupported
descriptor such as a regular file or terminal gives `Os(ENOTSUP)`.
If native code enabled `O_NONBLOCK`, a transfer can still return
`Os(EAGAIN)`. Use [`wait_readable`](#wait_readable) or
[`wait_writable`](#wait_writable) on the same view before retrying.

**After a timeout** — The waiting operation has released the buffer.
You can retry through the original view or set a fresh deadline.
Completed reads and writes still count. A multi-step transfer can fail
after moving part of the data. Check the message boundary before retrying.

See the [TCP example](../net/README.md#accept_until) for a single deadline
shared by multiple operations.

[Quick lookup](#quick-lookup)

## Open and close files

The path arguments are byte slices. Supply the path without a trailing zero. An embedded
zero gives `Os(EINVAL)`. Relative paths start at the current working directory.

### `open_read`

Open an existing file for reading.

`fn open_read(path: &[u8]) -> Result<File, IoError>`

**Args**
- `path` — File path as bytes. Use `"input.txt"` for a relative path or `"/tmp/input.txt"`
  for an absolute path. Omit the terminating zero.

**Returns** — `Ok(file)` with a read-only owner. Opening a missing file fails.

**Errors** — `Os(code)` if the operating system rejects the open.

### `create`

Create a missing file or truncate an existing file for writing.

`fn create(path: &[u8]) -> Result<File, IoError>`

**Args and errors** — Same as [`open_read`](#open_read).

**Returns** — `Ok(file)` with a write-only owner. Truncation takes effect at open, even
before the first write.

### `append`

Open for writing at the end of a file. Create the file if it is missing.

`fn append(path: &[u8]) -> Result<File, IoError>`

**Args and errors** — Same as [`open_read`](#open_read).

**Returns** — `Ok(file)` with a write-only owner. Each write appends to existing data. No
separator is inserted.

### `descriptor`

Obtain a borrowed transfer handle.

`fn descriptor(file: &File) -> Fd`

**Args**
- `file` — Open owner to keep alive for all uses of the descriptor.

**Returns** — An `Fd` for the same file. Borrowing it does not duplicate the OS descriptor.

### `close`

Close a file explicitly and report the result.

`fn close(@file: File) -> Result<void, IoError>`

**Args**
- `file` — Owner to consume after all descriptor borrows end.

**Returns** — `Ok(())` once closed. The owner cannot be reused.

**Errors** — `Os(code)` on close failure. Cleanup does not retry this close.

[Quick lookup](#quick-lookup)

## File position and length

These operations borrow an open [`File`](#file-struct). The runtime
submits each operation to a file worker and can park the caller until
completion. The operations have no I/O deadline. A cancellation request
does not interrupt a pending system call.

### `SeekFrom` enum

Choose a reference point and a signed offset in bytes.

`enum SeekFrom { Start(i64), Current(i64), End(i64) }`

**Variants**
- `Start(i64)` — Offset from the start. Use a nonnegative value.
- `Current(i64)` — Offset from the current position.
- `End(i64)` — Offset from the end. Use a negative value to move back into the file.

### `seek`

Set the position for subsequent transfers.

`fn seek(file: &File, from: SeekFrom) -> Result<i64, IoError>`

**Args**
- `file` — An open seekable file.
- `from` — A [`SeekFrom`](#seekfrom-enum) reference point and byte offset.

**Returns** — The new byte position from the start. All views of the
file share the position. Seeking past the end does not extend the file.
In append mode each write still goes to the end.

**Errors** — `Os(code)` for a negative final position, an offset outside
the supported range or a descriptor that does not support seeking.

### `position`

Read the current file position.

`fn position(file: &File) -> Result<i64, IoError>`

**Args**
- `file` — An open seekable file.

**Returns** — The current byte offset from the start.

**Errors** — Same as [`seek`](#seek) with `SeekFrom::Current(0)`.

### `length`

Read a file's size without moving its position.

`fn length(file: &File) -> Result<i64, IoError>`

**Args**
- `file` — An open file.

**Returns** — The byte length for a regular file. Other file types
report the OS value of `st_size`.

**Errors** — `Os(code)` if the OS cannot read the attributes.

### `set_len`

Truncate or extend an open file.

`fn set_len(file: &File, length: i64) -> Result<void, IoError>`

**Args**
- `file` — A writable regular file.
- `length` — New length in bytes, at least zero.

**Effect** — Discards bytes beyond a shorter length. New bytes read as
zero after extension. The current position stays unchanged, even if it
is now past the end.

**Errors** — `Os(code)` for an invalid length, a read-only descriptor
or a failed resize.

### `sync_all`

Request a filesystem sync for an open file.

`fn sync_all(file: &File) -> Result<void, IoError>`

**Args**
- `file` — The file to sync. Call [`flush`](#flush) first if a buffered
  writer holds pending output.

**Effect** — Waits for the system `fsync` call to finish. This call
does not sync the parent directory.

**Errors** — `Os(code)` if the filesystem reports a failure or the
descriptor does not support this operation.

**Example — replace a suffix and truncate the file**

Run this example in an empty directory. It creates or replaces `record`.

```some-lang
import /fmt as fmt;
import /io as io;
import /unwrap;

fn main() -> void {
    let file = io::create("record").unwrap();
    let fd = io::descriptor(&file);
    io::write_all(fd, "old data").unwrap();
    let _ = io::seek(&file, io::SeekFrom::Start(4)).unwrap();
    io::write_all(fd, "id").unwrap();
    io::set_len(&file, io::position(&file).unwrap()).unwrap();
    io::sync_all(&file).unwrap();
    @(fmt::println) { io::length(&file).unwrap() };
}
```

```output
6
```

[Quick lookup](#quick-lookup)

## Buffered transfers

A reader or writer retains the descriptor and an exclusive borrow of the
workspace. Keep the file open until the buffer owner goes out of scope.
Do not interleave direct transfers or seeks with buffered operations on
the same descriptor. A read can fetch extra bytes. A write can leave
bytes in memory. The descriptor's [deadline](#with_deadline) applies
when an operation accesses the descriptor.

### `BufReader` struct

A cursor over unread input in a caller-supplied workspace.
Dropping the cursor discards any unread bytes it fetched.

### `buf_reader`

Start a buffered reader.

`fn buf_reader(fd: Fd, buffer: &mut [u8]) -> Result<BufReader, IoError>`

**Args**
- `fd` — A readable descriptor view.
- `buffer` — A nonempty workspace for input.

**Returns** — A reader with an empty buffer. The first read fills it.

**Errors** — `EmptyBuffer` for a zero-length workspace.

### `read_buffered`

Copy available bytes from a reader.

`fn read_buffered(reader: &mut BufReader, dst: &mut [u8]) -> Result<usize, IoError>`

**Args**
- `reader` — The cursor to advance.
- `dst` — The output slice. An empty slice skips the read.

**Returns** — The number of bytes copied to the start of `dst`. This
call refills the buffer at most once. A short read can leave more bytes
in the stream. Zero for a nonempty destination means the underlying
read returned zero.

**Errors** — A [`read`](#read) error when refilling the buffer.

### `read_line`

Read one line as owned bytes.

`fn read_line(reader: &mut BufReader) -> Result<Option<Array<u8>>, IoError>`

**Args**
- `reader` — The cursor to advance through the next LF or end of input.

**Returns** — `Some(line)` without the LF or CRLF terminator. An empty
line gives `Some` with zero bytes. A final unterminated line keeps all
remaining bytes, including a final CR. `None` means the stream ended
before a new line started. A long line can allocate more than the
workspace size. Use [`read_buffered`](#read_buffered) to bound memory.

**Errors** — A [`read`](#read) error discards the partial line.
The cursor cannot replay bytes already consumed.

**Example — handle a line split across refills**

```some-lang
import /fmt as fmt;
import /io as io;
import /unwrap;

fn main() -> void {
    let @buf: [u8; 2] = [0, 0];
    let @reader = io::buf_reader(io::stdin(), &mut buf[..]).unwrap();
    let @initial: [u8; 1] = [0];
    let n = io::read_buffered(&mut reader, &mut initial[..]).unwrap();
    io::write_all(io::stdout(), &initial[..n]).unwrap();
    while (true) {
        match (io::read_line(&mut reader).unwrap()) {
            Option::Some(line) => { @(fmt::println) { &line[..] }; },
            Option::None => { break; },
        }
    }
}
```

```stdin
alpha
beta
```

```output
alpha
beta
```

### `BufWriter` struct

A cursor over output pending in a caller-supplied workspace.
Call [`flush`](#flush) before dropping the writer. Drop discards pending
bytes without writing them.

### `buf_writer`

Start a buffered writer.

`fn buf_writer(fd: Fd, buffer: &mut [u8]) -> Result<BufWriter, IoError>`

**Args**
- `fd` — A writable descriptor view.
- `buffer` — A nonempty workspace for output.

**Returns** — A writer with no pending bytes.

**Errors** — `EmptyBuffer` for a zero-length workspace.

### `write_buffered`

Accept a slice into a writer and flush when space runs out.

`fn write_buffered(writer: &mut BufWriter, src: &[u8]) -> Result<void, IoError>`

**Args**
- `writer` — The cursor to advance.
- `src` — Bytes to transfer. The call borrows them only until return.

**Effect** — Accepts the full slice on success. The last buffer can
remain pending even when full.

**Errors** — A [`flush`](#flush) error can leave part of `src` written,
part buffered and part unprocessed. Repeating the full input can
duplicate bytes.

### `flush`

Transfer all pending bytes to the underlying descriptor.

`fn flush(writer: &mut BufWriter) -> Result<void, IoError>`

**Args**
- `writer` — The cursor to drain.

**Effect** — Repeats short writes until the buffer is empty. Use
[`sync_all`](#sync_all) to request a filesystem sync.

**Errors** — A [`write`](#write) error or `WriteZero` if the transfer
stops making progress. The buffer retains only the pending suffix.
Retrying `flush` resumes there.

**Example — combine several small writes**

```some-lang
import /io as io;
import /unwrap;

fn main() -> void {
    let @buf: [u8; 4] = [0, 0, 0, 0];
    let @writer = io::buf_writer(io::stdout(), &mut buf[..]).unwrap();
    io::write_buffered(&mut writer, "a=").unwrap();
    io::write_buffered(&mut writer, "42\n").unwrap();
    io::flush(&mut writer).unwrap();
}
```

```output
a=42
```

[Quick lookup](#quick-lookup)

## Transfer a slice

An error from a multi-step operation can follow a successful partial transfer. The result
carries no partial count on failure.

### `read`

Request one transfer into caller storage.

`fn read(fd: Fd, dst: &mut [u8]) -> Result<usize, IoError>`

**Args**
- `fd` — Readable file, stream or standard descriptor.
- `dst` — Writable byte slice. Its length sets the maximum for `read` and the required total
  for `read_exact`.

**Returns** — `Ok(n)`. Only `dst[..n]` changed. A short read is valid. Zero can mean an
empty request, EOF or a terminal timeout.

**Errors** — `TimedOut` if the [deadline](#with_deadline) expires, or
`Os(code)` if the read fails.

**Example** — If a four-byte slice receives two bytes before EOF, `read` can return `Ok(2)`.
Starting from the same stream position, `read_exact` fills the first two bytes and returns
`UnexpectedEof`.

For records that span reads, save the incomplete suffix and prepend it to
the next chunk. See the [line reader](../../skills/some-lang/references/08-io.md#83-chunked-reading-and-line-boundaries).

### `read_exact`

Fill the destination by repeating reads.

`fn read_exact(fd: Fd, dst: &mut [u8]) -> Result<void, IoError>`

**Args** — Same as [`read`](#read).

**Returns** — `Ok(())` when full. A zero-length request succeeds without reading.

**Errors** — `UnexpectedEof` on early zero progress, `TimedOut` on deadline
expiry or `Os(code)` on a failed read. Short reads share the original
deadline. Any prefix already read stays in `dst`.

### `write`

Submit bytes in a single write operation.

`fn write(fd: Fd, src: &[u8]) -> Result<usize, IoError>`

**Args**
- `fd` — Writable destination descriptor.
- `src` — Source bytes to borrow for the transfer.

**Returns** — `Ok(n)` for the number written, possibly zero. The remaining bytes are `src[n..]`.

**Errors** — `TimedOut` if the [deadline](#with_deadline) expires, or
`Os(code)` on a failed write.

### `write_all`

Keep writing successive suffixes until the complete input has been sent.

`fn write_all(fd: Fd, src: &[u8]) -> Result<void, IoError>`

**Args** — Same as [`write`](#write).

**Returns** — `Ok(())` after all bytes are accepted. Empty input skips the write. A
successful call gives no disk durability guarantee.

**Errors** — `WriteZero` if a write stalls with bytes remaining, `TimedOut`
on deadline expiry or `Os(code)` on a write failure. All writes share the
original deadline. The peer can already have received a prefix.

[Quick lookup](#quick-lookup)

## Whole streams and paths

### `copy`

Stream bytes between descriptors until a zero-byte read.

`fn copy(src: Fd, dst: Fd, buffer: &mut [u8]) -> Result<usize, IoError>`

**Args**
- `src` — Readable descriptor at its current position.
- `dst` — Writable destination. Each chunk is fully written before the next read.
- `buffer` — Nonempty mutable scratch space. Its length bounds each read.

**Returns** — `Ok(total)` counting all bytes copied. An initially empty source yields zero.

**Errors** — `EmptyBuffer` before I/O, or the first `read` or `write_all` error. The source
can advance farther than the destination.

**Example — copy two lines through a four-byte buffer**

```some-lang
import /io as io;
import /unwrap;

fn main() -> void {
    let @buf: [u8; 4] = [0, 0, 0, 0];
    let _ = io::copy(io::stdin(), io::stdout(), &mut buf[..]).unwrap();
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

### `read_to_end`

Accumulate a stream into memory until a zero-byte read.

`fn read_to_end(fd: Fd, buffer: &mut [u8]) -> Result<Array<u8>, IoError>`

**Args**
- `fd` — Source descriptor. A producer that stays open can keep this call waiting.
- `buffer` — Nonempty reusable workspace. It sets the chunk size, with no limit on total output.

**Returns** — `Ok(data)` containing all bytes in order, possibly an empty array. The
descriptor stays open.

**Errors** — `EmptyBuffer` for no workspace, `TimedOut` on deadline expiry or
`Os(code)` on a read failure. The call drops the partial array.

### `read_file`

Open, read and close one file.

`fn read_file(path: &[u8], buffer: &mut [u8]) -> Result<Array<u8>, IoError>`

**Args**
- `path` — Path to open for reading.
- `buffer` — Nonempty writable workspace for `read_to_end`.

**Returns** — `Ok(data)` with owned file contents after a successful close.

**Errors** — The first open, read or close error. The open precedes the `EmptyBuffer` check.
Cleanup still closes the file after a read failure.

### `write_file`

Create or truncate a file, write all bytes and close it.

`fn write_file(path: &[u8], data: &[u8]) -> Result<void, IoError>`

**Args**
- `path` — Path to replace or create.
- `data` — Complete replacement contents. An empty slice creates an empty file.

**Returns** — `Ok(())` after the close succeeds.

**Errors** — The first open, write or close error. Earlier contents can already be lost and
a partial file can remain. Use [`fs::write_atomic`](../fs/README.md#write_atomic)
to keep the old file in place until the complete replacement is ready.

[Quick lookup](#quick-lookup)

## Readiness and native descriptors

### `wait_readable`

Wait until a read can be retried.

`fn wait_readable(fd: Fd) -> Result<void, IoError>`

**Args**
- `fd` — Live descriptor to observe.

**Returns** — `Ok(())` on readiness. EOF may also make a descriptor readable. The call
consumes no data.

**Errors** — `TimedOut` on [deadline](#with_deadline) expiry or `Os(code)` if
the wait fails. Retry the operation after readiness to learn its actual result.

### `wait_writable`

Wait until a write or nonblocking connection attempt can proceed.

`fn wait_writable(fd: Fd) -> Result<void, IoError>`

**Args** — Same as [`wait_readable`](#wait_readable).

**Returns** — `Ok(())` on readiness. Check the subsequent write or connection result separately.

**Errors** — `TimedOut` on [deadline](#with_deadline) expiry or `Os(code)` if
the wait fails.

### `FdSlot` type

Opaque output location passed to the `acquire` callback. Use it exactly once within the
callback. Its lifetime ends when the callback returns.

`extern "C" type FdSlot`

### `acquire`

Adopt a descriptor created by native code.

`fn acquire(init: fn(FdSlot) -> void) -> Result<File, IoError>`

**Args**
- `init` — Synchronous callback. Store a newly owned descriptor or a negative errno with
  `some_fd_store`. The callback and its cleanup must be unable to park.

**Returns** — `Ok(file)` transferring responsibility for closing the descriptor to `File`.

**Errors** — A negative code yields `Os(-code)`. An untouched slot yields `Os(EINVAL)`.

### `some_fd_store`

Write the outcome of native acquisition into its temporary slot.

`extern "C" fn some_fd_store(slot: FdSlot, raw: i32) -> void no_park`

**Args**
- `slot` — The live `FdSlot` supplied by `acquire`.
- `raw` — An owned nonnegative descriptor on success, or a negative system error on failure.

**Returns** — Sets the callback result. Pass only a descriptor the `File` may close.

**Safety** — Call inside `unsafe`. Never keep the slot or hand over a descriptor already
owned elsewhere.

### `raw_fd`

Read a descriptor number for a native call.

`fn raw_fd(file: &File) -> i32`

**Args**
- `file` — File to keep alive for the full native operation.

**Returns** — The OS integer without an ownership transfer. The integer alone cannot keep
the file open. Never close it independently.

[Quick lookup](#quick-lookup)

## Byte helpers

Import `/io/bytes` to use these lower-level functions. Their error type is the same
`IoError` that `/io` exports.

### `some_async_fd_write`

Issue one potentially suspending write by raw descriptor number.

`fn some_async_fd_write(fd: i32, src: &[u8]) -> i64`

**Args**
- `fd` — A valid writable descriptor whose owner remains live.
- `src` — Bytes to send during this call.

**Returns** — A nonnegative byte count on success, possibly short, or negative errno on
failure. Use `count` to convert the result.

### `count`

Convert a native transfer result.

`fn count(code: i64) -> Result<usize, IoError>`

**Args**
- `code` — A signed byte count, a negative errno whose magnitude fits
  in `i32`, or the runtime timeout code `-2147483648`.

**Returns** — `Ok(n)` for a nonnegative count including zero.

**Errors** — `TimedOut` for the runtime timeout code or `Os(-code)` for
a negative errno.

### `stdout_write_all`

Write raw bytes to standard output.

`fn stdout_write_all(src: &[u8]) -> Result<void, IoError>`

**Args**
- `src` — Byte sequence without any automatic line ending.

**Returns** — `Ok(())` on complete transfer. Empty input succeeds immediately.

**Errors** — `WriteZero` for zero progress or `Os(code)` for a write error.

### `write_all_with`

Drive a custom partial writer to completion.

```text
fn write_all_with(
    src: &[u8],
    write_some: fn(&[u8]) -> Result<usize, IoError>
) -> Result<void, IoError>
```

**Args**
- `src` — Complete borrowed payload.
- `write_some` — Callback accepting the remaining suffix. Return `Ok(n)` for the prefix
  written or `Err(e)` to stop.

**Returns** — `Ok(())` once the suffix is empty. The first callback receives the full
nonempty input.

**Errors** — Propagates callback errors. Zero progress yields `WriteZero`. Reporting more
than the supplied length aborts.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Input, output and pipelines](../../skills/some-lang/references/08-io.md)
