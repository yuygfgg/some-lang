# Files and byte streams with `/io`

Use `io::stdin()`, `io::stdout()` and `io::stderr()` for the standard
streams. Use `File` to own a descriptor and `Fd` to borrow one.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Descriptors and failures](#descriptors-and-failures) | [`Fd`](#fd-struct) · [`File`](#file-struct) · [`IoError`](#ioerror-enum) · [`stdin`](#stdin) · [`stdout`](#stdout) · [`stderr`](#stderr) |
| [I/O deadlines](#io-deadlines) | [`Deadline`](#deadline-struct) · [`deadline_after_ms`](#deadline_after_ms) · [`no_deadline`](#no_deadline) · [`expired`](#expired) · [`with_deadline`](#with_deadline) |
| [Open and close files](#open-and-close-files) | [`open_read`](#open_read) · [`create`](#create) · [`append`](#append) · [`descriptor`](#descriptor) · [`close`](#close) |
| [Transfer a slice](#transfer-a-slice) | [`read`](#read) · [`read_exact`](#read_exact) · [`write`](#write) · [`write_all`](#write_all) |
| [Whole streams and paths](#whole-streams-and-paths) | [`copy`](#copy) · [`read_to_end`](#read_to_end) · [`read_file`](#read_file) · [`write_file`](#write_file) |
| [Readiness and native descriptors](#readiness-and-native-descriptors) | [`wait_readable`](#wait_readable) · [`wait_writable`](#wait_writable) · [`FdSlot`](#fdslot-type) · [`acquire`](#acquire) · [`some_fd_store`](#some_fd_store) · [`raw_fd`](#raw_fd) |
| [Byte helpers](#byte-helpers) | [`some_async_fd_write`](#some_async_fd_write) · [`count`](#count) · [`stdout_write_all`](#stdout_write_all) · [`write_all_with`](#write_all_with) |

[Copy standard input](#copy) · [Standard library](../README.md) · [Input, output and pipelines](../../skills/some-lang/references/07-io.md)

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

**Returns** — An `Fd` for descriptor 1, shared with `print` and `fmt::println`.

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
the next chunk. See the [line reader](../../skills/some-lang/references/07-io.md#73-chunked-reading-and-line-boundaries).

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
a partial file can remain.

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

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Input, output and pipelines](../../skills/some-lang/references/07-io.md)
