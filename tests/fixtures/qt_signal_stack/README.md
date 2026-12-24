# Signal stack state after a foreign call on macOS arm64

The C regression test needs no Qt installation. Run it from the repository
root on an Apple silicon Mac.

```sh
cargo test --locked --test native_foreign_abi foreign_longjmp
```

The [test](../../native_foreign_abi.rs) fills a jump buffer with nonzero
bytes before it calls `setjmp` and `longjmp`. It checks the next C call
and a synchronous callback on the entry thread and a pool thread. With
an alternate signal stack, the test raises `SIGUSR1` and checks the
address of a local variable in the handler.

## Cause

On macOS 15.8.5 (24H350) arm64, a plain C program can change the
`SS_ONSTACK` flag without entering a signal handler. In the installed
system library, `setjmp` leaves the word at byte offset 188 untouched.
`longjmp` reads that word to restore the flag. Filling the buffer with
zeros before `setjmp` left the flag clear. Filling it with ones set the
flag. The [published arm64 source](https://github.com/apple-oss-distributions/libplatform/blob/main/src/setjmp/arm64/setjmp.s)
includes a store that was absent from the tested binary.

The [Qt rasterizer](https://codebrowser.dev/qt6/qtbase/src/gui/painting/qgrayraster.c.html#402)
uses this jump pair when it runs out of space for cells. A trace of
Qt 6.11.2 showed the first jump during the second stroke. The previous
contents of the buffer depend on the drawing sequence and build.

When the flag is set, [Darwin](https://github.com/apple-oss-distributions/xnu/blob/main/bsd/dev/arm/unix_signal.c)
can deliver a signal on the interrupted stack even with `SA_ONSTACK`.
The [kernel](https://github.com/apple-oss-distributions/xnu/blob/main/bsd/kern/kern_sig.c)
also rejects an attempt to disable the stack with `EINVAL`. Before the
fix, the native executable exited with status 4 during worker cleanup.

## Recovery

The [runtime](../../../src/native/foreign.c) checks the flag on the OS
thread stack at each return from external C code and at callback entry.
It leaves an active signal handler on its registered stack. For a stale
flag, it performs a local `sigsetjmp` and `siglongjmp` with a zeroed
buffer and the current signal mask. It checks the flag again before it
allows execution to continue. The runtime uses no jump buffer offsets.
The check cannot affect signal delivery inside a foreign call before
control reaches one of these boundaries.

## Qt integration check

Make Qt 6 Core and Gui available to CMake and pkg-config. The probe draws
into a memory image. It needs no window or event loop.

```sh
cargo build --locked --release --bin some-lang
compiler="$PWD/target/release/some-lang"
cd tests/fixtures/qt_signal_stack
out="$(mktemp -d)"
"$compiler" run
"$compiler" build -O2 -o "$out/probe"
SOME_WORKERS=1 "$out/probe"
clang++ -O3 -std=c++17 paint.cpp standalone.cpp $(pkg-config --cflags --libs Qt6Gui) -o "$out/standalone"
"$out/standalone"
```

[paint.cpp](paint.cpp) reports the flags inside the foreign call.
[probe.lang](probe.lang) reads them again in a separate call. Both
some-lang runs must exit with status 0. The following values came from
the affected system.

| Process | During painting | After return | Exit status |
| --- | --- | --- | --- |
| Native executable | 0 to 1 | 0 | 0 |
| Interpreter C host | 4 to 5 | 4 | 0 |
| [Standalone C++ control](standalone.cpp) | 0 to 1 | 1 | 1 |

The interpreter host starts with the alternate stack disabled
(`SS_DISABLE`, value 4). The standalone control installs a temporary
stack and has no runtime guard. A build that never sets `SS_ONSTACK`
can also exit with status 0 in the standalone control.
