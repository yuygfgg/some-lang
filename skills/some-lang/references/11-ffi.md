# 11 C Interoperability

Suppose a sensor vendor provides a C library that reads device data, while the program that processes the readings is written in some-lang. To let the statistics program use the readings directly, device initialization, reading, and shutdown can be wrapped in a module. Only that module needs to know the details of the vendor interface.

When one language calls functions provided by another, the two sides must agree on how arguments and results are passed. Such interfaces are collectively called a **Foreign Function Interface** (FFI). A vendor's header files may also contain macros, inline functions, and platform-specific types. Wrapping these details in a set of C functions that are easy to call externally produces an adapter layer, usually called a **shim**.

This chapter uses several standalone C functions to simulate a device interface. It starts with functions that pass only numeric values, then discusses buffers, callbacks, and the lifetimes of external resources.

## 11.1 Passing Numeric Values

Suppose the program represents the sampling interval in seconds, while the device uses milliseconds. The vendor's header provides a conversion macro `DEVICE_MILLIS`. Macros expand during C preprocessing, so the linker cannot find a function with that name to call externally. A C function `interval_ms` must therefore be defined and use the macro in its body.

Create `interval.c` and `main.lang` in the same directory. To make the example easy to compile on its own, the macro definition is also placed in `interval.c`.

```c interval.c
#include <stdint.h>

#define DEVICE_MILLIS(seconds) ((uint64_t)(seconds) * 1000)

uint64_t interval_ms(uint32_t seconds) {
    return DEVICE_MILLIS(seconds);
}
```

Declare and call `interval_ms` in `main.lang`.

```some-lang
import /fmt as fmt;

extern "C" fn interval_ms(seconds: u32) -> u64 no_park;

fn main() -> void {
    let delay = unsafe { interval_ms(3) };
    @(fmt::println) { delay };
}
```

```sh
some-lang run main.lang --c-shim interval.c
```

```output
3000
```

At compile time, the checker verifies argument and result types. The
semicolon selects the default ownership model. For this signature, the
checker accepts any `u64` as the return value.

At run time, the program calls the C function `interval_ms`. Change 1000
in the C macro to 1001 and run the program again. The output becomes
3003. Both results conform to the model. The ownership check cannot
establish that the conversion formula is correct.

To give the ownership checker more precise information, replace the
semicolon with a `model` block. The block never executes. The compiler
rejects assertions and reach markers inside a model, including its closures.
[Lean proofs](15-proofs.md) use separate specifications for external calls.

`unsafe` marks a call whose correctness the wrapper author must verify. Check the widths of the parameters and the return value on both sides. Check the range of each computation too. The C macro widens the seconds to 64 bits before it multiplies by 1000. Even the largest `u32` input gives a result that fits in `u64`. The formatter displays that result directly. If you change the input type to `u64`, check the multiplication for overflow.

## 11.2 Passing Buffers

The following function changes the first byte of a destination buffer to the encoding of the character A. If the buffer is empty, the function should report failure. On the some-lang side, the signature can be as follows.

```text
fn mark_first(dst: &mut [u8]) -> bool
```

The parameter `&mut [u8]` indicates that the function may modify this byte range, and the `bool` return value indicates whether the write succeeded. A C function usually describes the same memory with two parameters, passing a starting pointer and a length.

Save `mark.c` and `main.lang` separately in a new directory.

```c mark.c
#include <stddef.h>
#include <stdint.h>

int32_t mark(uint8_t *dst, size_t n) {
    if (n == 0) return -1;
    dst[0] = 65;
    return 1;
}
```

```some-lang
import /fmt as fmt;

extern "C" fn mark(dst: &mut [u8]) -> i32 no_park model {
    if (len(&*dst) == 0) { return -1; }
    dst[0] = 65;
    1
}

fn mark_first(dst: &mut [u8]) -> bool {
    let code = unsafe { mark(dst) };
    code == 1
}

fn main() -> void {
    let @buf: [u8; 2] = [0, 66];
    if (mark_first(&mut buf[0..0])) { abort(); }
    if (mark_first(&mut buf[..])) { @(fmt::println) { &buf[..] }; }
}
```

```output
AB
```

```sh
some-lang check main.lang --c-shim mark.c
some-lang run main.lang --c-shim mark.c
some-lang build main.lang --c-shim mark.c -o demo
./demo
```

Comparing the function signatures on both sides shows that the slice parameter `dst` corresponds to two parameters in the C prototype.

```text
some-lang       mark(     dst: &mut [u8]      ) -> i32
                          ↓             ↓           ↓
C               mark(uint8_t *dst,  size_t n)    int32_t
```

The first call to `mark_first` in `main` passes `buf[0..0]`. Although the original array has two elements, this slice has length 0. The C function must check `n` before deciding whether it can write. The second call passes the entire array, so `n` is 2. After the write, the two bytes are 65 and 66, corresponding to the characters A and B.

A native build passes the slice's contiguous bytes directly to C. The interpreter sends the bytes to its C host process and copies the writable region back after a normal return. The C function receives the same pointer and length parameters on both backends. **The passed pointer is valid only for the duration of this call.** If the external library needs the bytes later, it must copy them into storage it owns before returning.

### Describing Writes in the Model

The default model lets the shim change any bytes inside `dst`. A declaration
that ends in a semicolon is sufficient for many buffer operations. Here
the explicit model gives the checker a tighter bound. A call with an empty
slice returns -1. A call with a non-empty slice writes 65 to the first
byte and returns 1.

An explicit model replaces the default. For example, a body that contains
only `model_unknown::<i32>()` would describe an unknown result and omit
the write to `dst`. Each evaluation of `model_unknown::<T>()` supplies a
fresh unknown value of the scalar, handle, C struct or fixed array type `T`.

The compiler supplies C prototypes to the shim, and Clang can catch many signature mismatches. The wrapper author must still compare against the C implementation to verify the actual write range, the pointer's lifetime, and whether the model covers all possible behavior.

`mark_first` confines `unsafe` to the line that calls the C function. The caller only needs to check the boolean result. If this operation must be passed to the higher-order functions from Chapter 5, pass `mark_first` as well. An external symbol itself cannot be used directly as a some-lang function value.

The compiler treats an external call as [MayPark](10-tasks.md#how-the-compiler-analyzes-parking) by default. Writing `no_park` after the result type promises that the C implementation itself never parks the calling task. The compiler trusts that promise and separately analyzes the model, including callbacks and cleanup. Omit the marker when unsure. A blocking C call still occupies its thread with either declaration.

Call a library that requires the process's main thread from the root task.
The root stays there across waits and cleanup. With `some-lang run`,
ordinary C calls from the root use the C host's main thread.

An external call binds a child task to the worker for the rest of the
task's life by default. Add `no_affinity` after the result type if consecutive
calls and cleanup can safely run on different workers. This is a separate
promise from `no_park`. Keep the default for a handle that must stay on
the thread that created it. See [C bindings](../../../docs/syntax.md#c-bindings).

### Correspondence Between some-lang Types and C Prototypes

| some-lang type | C type or parameter sequence |
| --- | --- |
| `i8` to `i64`, `u8` to `u64` | `intN_t`, `uintN_t` of the corresponding width |
| `usize`, `bool`, `f32`, `f64` | `size_t`, `_Bool`, `float`, `double` |
| `extern "C" type Raw;` | A nullable `void *` with a distinct type name on the language side |
| Returning `void` | `void` |
| `extern "C" struct T` | Generated typedef `T` |
| Parameter `&T` or `&mut T` | Pointer to a const or writable object |
| Parameter `&[T]` or `&mut [T]` | Pointer to const or writable elements and a `size_t` element count |
| Parameter `fn(i64) -> i32` | `int32_t (*f)(void *, int64_t), void *ctx` |

Only structs declared with `extern "C"` expose their layout to C. External functions cannot return borrowed slices. For results of variable length, the caller can pass a destination buffer, and the C function returns the number of bytes written or an error code.

### Ranges of Lengths and Return Values

The status code of `mark` has only two possible values, -1 and 1, so `int32_t` is sufficient. If the function instead counts the bytes before the first zero byte, the range of the return value depends on the input length. For a slice of length `n` with no zero byte, the result is exactly `n`.

Even if each element is only one byte, the count can exceed the range of `int32_t`. The C-side loop variable, counter, and return value therefore all use `size_t`, while the some-lang declaration and wrapper function use `usize`. If overflow has already occurred during counting, converting to a wider type at return time cannot recover the correct result.

```c prefix.c
#include <stddef.h>
#include <stdint.h>

size_t prefix_len(const uint8_t *p, size_t n) {
    size_t i = 0;
    while (i < n && p[i] != 0) { ++i; }
    return i;
}
```

```some-lang
import /fmt as fmt;

extern "C" fn prefix_len(data: &[u8]) -> usize no_park;

fn record_len(data: &[u8]) -> usize {
    unsafe { prefix_len(data) }
}

fn main() -> void {
    let bytes: [u8; 4] = [65, 66, 0, 67];
    if (record_len(&[]) != 0) { abort(); }
    if (record_len("abc") != 3) { abort(); }
    let n = record_len(&bytes[..]);
    @(fmt::println) { n };
}
```

```output
2
```

Run `some-lang run main.lang --c-shim prefix.c`. The loop condition compares the index with the length first and then reads the byte. For an empty slice, the first test is immediately false, and short-circuit evaluation makes the program skip the indexed access. Swapping the order of the two tests would break this guarantee.

### Passing Structs

Define the shared data in some-lang. The compiler generates the matching
typedefs in `some_lang_ffi.h`. Save these files as `points.c` and `main.lang`.

```c points.c
#include "some_lang_ffi.h"

Point translate(Point *points, size_t count, const Point *delta) {
    Point last = {0};
    for (size_t i = 0; i < count; ++i) {
        points[i].x += delta->x;
        points[i].y += delta->y;
        last = points[i];
    }
    return last;
}
```

```some-lang
import /fmt as fmt;

extern "C" struct Point { x: i32; y: i32; }
extern "C" fn translate(points: &mut [Point], delta: &Point) -> Point no_park;

fn main() -> void {
    let @points = [Point { x: 1, y: 2 }, Point { x: 3, y: 4 }];
    let delta = Point { x: 10, y: 20 };
    let last = unsafe { translate(&mut points[..], &delta) };
    @(fmt::println) { "{} {}", points[0].x, last.y };
}
```

```output
11 24
```

Run `some-lang run main.lang --c-shim points.c`. The shim receives two
elements. It changes both points and returns a copy of the last point.
A native build lends the original array. The interpreter copies the changed
elements back on return. Neither call lets C retain the borrowed pointers.

A C struct can contain other C structs, scalar values, opaque handles and
nonempty fixed arrays. The header checks the size, alignment and field
offsets at compile time. Keep resource cleanup in a separate owner type.
See [C structs and typed borrows](../../../docs/syntax.md#c-structs-and-typed-borrows).

## 11.3 Calling a Closure from C

Some device interfaces call a user-provided function once for each reading. To accumulate readings in some-lang, pass a closure that borrows `sum`. As explained in Chapter 5, a closure consists of code and a captured environment. An ordinary C function pointer can specify only the code to run; it cannot indicate which `sum` this invocation should update.

The C function therefore receives both a callback function pointer `visit` and a context pointer `ctx` that points to the closure environment. On each call to `visit`, the C function passes `ctx` back unchanged as the first argument.

Save the following two programs as `visit.c` and `main.lang`, and run `some-lang run main.lang --c-shim visit.c`.

```c visit.c
#include <stdint.h>

void visit_pair(int64_t a, int64_t b,
                void (*visit)(void *, int64_t), void *ctx) {
    visit(ctx, a);
    visit(ctx, b);
}
```

```some-lang
import /fmt as fmt;

extern "C" fn visit_pair(a: i64, b: i64, @f: fn(i64) -> void) -> void no_park model {
    f(a);
    f(b);
}

fn main() -> void {
    let @sum = 0;
    unsafe {
        visit_pair(12, 7, |n| with (p = &mut sum) { *p += n; });
    }
    @(fmt::println) { sum };
}
```

```output
19
```

The closure takes an exclusive borrow of `sum` when it is created. On the first call to `visit(ctx, 12)`, the closure updates `sum` to 12 through `p`. The second call, `visit(ctx, 7)`, uses the same context, so `sum` becomes 19. Only after `visit_pair` returns and the temporary borrow ends can the main program read `sum`.

If the C library performs the second callback after the function returns, the original closure environment may already be destroyed, and `sum` may have left scope. Even storing `ctx` in a C global variable does not extend the lifetime of the data it points to.

Callbacks must therefore complete synchronously and serially on the original thread. C code must not re-enter the same callback and must not retain the function pointer or context. Exceptions and `longjmp` cannot cross the call boundary. Callbacks accept and return scalars, handles and C structs by value. A callback can also return `void`.

During `f(a)`, the C frame for `visit_pair` is still on the calling thread's stack. The callback must return to that frame. Both `run` and `build` require proof that the callback and its cleanup cannot park, even if you remove `no_park` from `visit_pair`. This explains why the example accumulates into `sum` and prints afterward. Using `@(fmt::println)` inside the callback could make the task wait for I/O.

The default model permits zero or more calls to each callback, in any
order, with unknown arguments. The model in this example specifies two
calls in order, `f(a)` followed by `f(b)`. To describe zero or one call,
write `if (model_unknown::<bool>()) { f(a); }`.

Suppose a closure moves a captured value out on its first call. A second
call could read the vacant capture. The default model permits that call,
so the checker rejects the closure. If the shim calls the closure exactly
once, an explicit model with one call can establish that the move is safe.
The binding author must cover every possible effect of the shim.

## 11.4 Managing External Resources with Ownership

A device library usually provides a set of operations. `meter_open` creates a meter, `meter_read` reads the current value, and `meter_close` releases the meter. C code identifies the meter through a pointer, and the caller need not know its internal structure. A value used to identify a resource in this way is called a **handle**.

Opening a meter may fail, so the wrapper `create` returns `Option<Meter>`. The same meter can be read multiple times, so `read` only borrows `Meter`. Closing must happen exactly once and can be placed in `Meter`'s destructor.

Save the following three files as `meter.c`, `meter.lang`, and `main.lang`, and run `some-lang run main.lang --c-shim meter.c`. The meter struct definition appears only in the C file.

```c meter.c
#include <stdint.h>
#include <stdlib.h>

struct meter { int64_t value; };

void *meter_open(int64_t n) {
    struct meter *p = malloc(sizeof *p);
    if (p) p->value = n;
    return p;
}

int64_t meter_read(void *p) { return ((struct meter *)p)->value; }
void meter_close(void *p) { free(p); }
```

```some-lang meter.lang
extern "C" type Raw;
extern "C" fn meter_open(n: i64) -> Raw;
extern "C" fn meter_read(p: Raw) -> i64;
extern "C" fn meter_close(p: Raw) -> void;

export struct Meter { private raw: Raw; }

export fn create(n: i64) -> Option<Meter> {
    let p = unsafe { meter_open(n) };
    if (ffi_is_null(p)) { return Option::None; }
    Option::Some(Meter { raw: p })
}

export fn read(m: &Meter) -> i64 { unsafe { meter_read((*m).raw) } }

drop(m: &mut Meter) { unsafe { meter_close((*m).raw); } }
```

```some-lang
import /fmt as fmt;
import ./meter as m;

fn main() -> void {
    match (m::create(42)) {
        Option::Some(owner) => { @(fmt::println) { m::read(&owner) }; },
        Option::None => { @(fmt::println) { "allocation failed" }; },
    }
}
```

```output
42
```

Defining `Meter` in a separate `meter.lang` uses module visibility rules to restrict use of the handle. `private` prevents `main.lang` from directly constructing `Meter { raw: ... }` or extracting the internal pointer to close it independently. This way, checking a few paths inside `meter.lang` is enough to confirm that handle creation and release are paired.

Raw handles can be copied, but closing the resource through any copy invalidates the remaining copies. `create` constructs `Meter` only after confirming that the handle is non-null, `read` borrows it, and `owner` releases it when leaving the match branch. If an explicit close function is also provided, it must prevent a second release during destruction.

External handles are thread-restricted by default. These restrictions remain in effect even when a handle is placed in `Shared`. Only after confirming that the underlying library permits the corresponding cross-thread access and destruction should `unsafe impl Send` or `Sync` be considered.

## 11.5 Completion Notification for Asynchronous Operations

Some C functions return before an operation completes. The wait strategy depends on the interface the external library provides. If the library returns a file descriptor, the program can wait until the descriptor is readable and then read. If the library performs the operation in the background itself, a notification object that remains valid after the function returns is required.

Taking a background operation as an example, the some-lang side first creates an event, and the background task obtains an independent event reference when it starts. This way, the event remains alive even after temporary arguments from the call have expired. The background task writes the result into storage it manages, then signals, and finally releases the event reference. The waiter reads the result only after receiving the signal.

### Lifetimes of File Descriptors and Events

- `io::acquire(init)` takes over a native descriptor. The initialization callback receives an `io::FdSlot`; inside the callback, call `unsafe { io::some_fd_store(slot, raw); }` once to store the newly owned descriptor or a negative errno value. After the callback returns, `slot` is invalid, and on success `acquire` returns an `io::File`. When borrowing the descriptor with `io::raw_fd(&file)`, the file must remain alive. If a non-blocking system call reports that reading or writing is temporarily unavailable, call `io::wait_readable(fd)` or `io::wait_writable(fd)`, wait, and retry.
- `w::with_event_handle(&done, callback)` lets the callback temporarily borrow a `w::Handle`. The generated `some_event.h` provides the event operation interface. Before the callback returns, call `some_event_retain`; after the background task finishes writing the result, call `some_event_signal`; finally call `some_event_release`. If startup fails, also release the acquired reference and notify the waiter to exit. Temporary slices and synchronous callback pointers cannot be passed to a background thread.

## 11.6 Configuring a Shim in a Project

When compiling a single file, `-I include -L lib -l name` can be appended to the command line; paths are resolved relative to the current directory. For the `mark` example in Section 11.2, the following configuration can also be added to the project's `some.toml`. See [Chapter 13](13-projects.md) for the basic project configuration.

```toml
[[native.cmake]]
path = "CMakeLists.txt"
target = "mark_binding"
```

Place `CMakeLists.txt` in the same directory. External libraries that must be linked can be added through CMake's `target_link_libraries`.

```cmake
some_add_c_shim(mark_binding mark.c)
```

Run `some-lang run` or `some-lang build` in the project directory. The interpreter compiles a C host for the local machine. A native build uses the target platform. Dynamically linked packages may depend at run time on `.some-build/` next to the executable.

For a C++ library, pass the `.cpp` source to `some_add_c_shim`. CMake
selects the compiler from the file extension. Declare the bindings in
the package that owns the C++ shim. The generated header gives C linkage
to the bindings in that package, including those in private modules.
Use `bool` in C++ and `_Bool` in C11 for Boolean arguments and results.
Catch exceptions inside the shim and return an error to some-lang.
See the [crypto shim](../../../std/crypto/shim.cpp) and its
[CMake target](../../../std/crypto/CMakeLists.txt). The command-line
option `--c-shim` still compiles its input as C.

**Exercise** Change `mark` to overwrite the last byte, keeping the empty-slice test. Modify both the C implementation and the model so that, after confirming the length is non-zero, both write to index `n - 1`. Use `[66, 66]` as the initial data; the expected output is `BA`.

[Previous chapter](10a-sharing.md) · [Next chapter · Metaprogramming](12-meta.md) · [Contents](../SKILL.md)
