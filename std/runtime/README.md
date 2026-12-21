# Runtime bindings

This directory contains the internal interface used by
[`/io`](../io/README.md) and [`/wait`](../wait/README.md). Those modules
provide the public file, event and selector operations.

| Source | Responsibility |
| --- | --- |
| [task_abi.lang](task_abi.lang) | Declare calls that can suspend a task while waiting for I/O or an event. The read model describes prefix writes to the ownership checker |
| [task_abi.ffi.lean](task_abi.ffi.lean) | Supply Lean with trusted replies for descriptor operations and deadlines |
| [wait_handle.lang](wait_handle.lang) | Define the opaque C handle shared by the bindings and `/wait` |

The [module loader](../../src/driver/modules.rs) checks `task_abi.lang`
against the compiler's bundled source before enabling private runtime
linkage. Rebuild the compiler after editing these declarations.

The proof checker loads the adjacent `.ffi.lean` file for these bindings.
The read shadow allows any successful prefix that fits the buffer. It
preserves the bytes after the returned count. An error can follow a write
to the buffer. Only a nonzero deadline can produce the local timeout code.
The shadows permit blocking and abnormal termination.

Both backends submit file requests through [io_wait.c](../../src/native/io_wait.c).
The [file worker](../../src/native/io_async.c) handles file positioning,
size queries, truncation and synchronization. The same source provides
the ordinary C bindings for [`/time`](../time/README.md). Elapsed time
and I/O deadlines share a monotonic clock. Unix timestamps use the
system wall clock.

The [time shadows](../time/time.ffi.lean) relate successive monotonic
readings. The task ABI samples each deadline query independently. A proof
that uses the default shadows cannot infer a deadline's expiration from
an earlier `/time` reading.

For a change to a wait operation, check the [interpreter host](../../src/runtime/host/host.c)
and the [native implementation](../../src/native/io_wait.c). Both use
the [event and selector implementation](../../src/native/events.c).
The [binding tests](../../tests/foreign_declarations.rs) cover copied SDKs
and the distinction between runtime symbols and ordinary C imports.

[Standard library](../README.md)
