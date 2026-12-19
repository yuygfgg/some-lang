# Runtime bindings

This directory contains the internal interface used by
[`/io`](../io/README.md) and [`/wait`](../wait/README.md). Those modules
provide the public file, event and selector operations.

| Source | Responsibility |
| --- | --- |
| [task_abi.lang](task_abi.lang) | Declare calls that can suspend a task while waiting for I/O or an event. The models describe their effects to the checker |
| [wait_handle.lang](wait_handle.lang) | Define the opaque C handle shared by the bindings and `/wait` |

The [module loader](../../src/driver/modules.rs) checks `task_abi.lang`
against the compiler's bundled source before enabling private runtime
linkage. Rebuild the compiler after editing these declarations.

Both backends submit file requests through [io_wait.c](../../src/native/io_wait.c).
The [file worker](../../src/native/io_async.c) handles file positioning,
size queries, truncation and synchronization. The same source provides
the ordinary C bindings for [`/time`](../time/README.md). Elapsed time
and I/O deadlines share a monotonic clock. Unix timestamps use the
system wall clock.

For a change to a wait operation, check the [interpreter host](../../src/runtime/host/host.c)
and the [native implementation](../../src/native/io_wait.c). Both use
the [event and selector implementation](../../src/native/events.c).
The [binding tests](../../tests/foreign_declarations.rs) cover copied SDKs
and the distinction between runtime symbols and ordinary C imports.

[Standard library](../README.md)
