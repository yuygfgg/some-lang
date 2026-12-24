# Prove assertions across C calls

A [program goal](../skills/some-lang/references/15-proofs.md#152-proof-declarations) such as `prove { holds main#ok; }`
covers every visit to `#ok` from the selected executable entry. A visit
must finish with `true` in the same invocation.
The proof covers all legal schedules and all permitted external replies.
When [entry proof checking](cli.md#select-proofs-for-an-entry) is disabled,
normal builds skip shadow files. A checked assertion still uses shadows
from the declarations it calls, even when `reuse_dependencies = false`
or the dependency's own assertions are outside the checking scope.

| Input | Consumer | Purpose |
| --- | --- | --- |
| [C declaration](syntax.md#c-bindings) | Compiler and Lean | Fix the ABI, callback signatures and slice permissions. |
| Optional `model` block | Ownership checker | Describe resource use, including callback count and order. |
| Optional `some_lang refine` declaration | Lean proof | Select a trusted implementation of the external behavior. |
| C shim | Rust interpreter and native executable | Perform the real call. |

A `model` that returns 42 gives Lean no reason to assume that C returns 42.
A refinement cannot change the ownership check. The Lean interpreter
rejects real external calls. Use the Rust interpreter or a native build
to execute these programs.

## Prove a property without a refinement

Without a refinement, each external call can return any value of its result type.
The [value coverage theorem](../lean/SomeLang/FFI/Basic.lean) proves that
the default choices cover exactly the declared values. This includes all
floating-point bit patterns and independent choices for nested fields and
fixed array elements.
Two calls with the same arguments can return different values. This guard
proves the assertion independently of the device reading.

Save the three files in one directory.

```c sensor.c
#include <stdint.h>

int32_t read_sample(void) {
    return 17;
}
```

```some-lang main.lang
extern "C" fn read_sample() -> i32;

fn main() -> void {
    let n = unsafe { read_sample() };
    if (n > 0) { #nonnegative assert n >= 0; }
}

prove { holds main#nonnegative; }
```

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- External: read_sample (unconstrained)

set_option maxHeartbeats 1800000 in
-- main.lang:5:18
-- #nonnegative assert n >= 0
-- fn main() -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith main.program main.program.body 0
theorem main.program.assertion_nonnegative_proof : main.program.assertion_nonnegative := by
  some_auto
```

```output
```

Run `some-lang check main.lang` to verify the assertion.
Run `some-lang run main.lang --c-shim sensor.c` to call C.
The program exits without output. Replacing the condition of the assertion
with `n == 17` makes the proof fail. Other positive readings remain possible.

### What an external call can do

- A C struct supplies its fields in declaration order.
- A shared reference supplies the value of its target. A slice supplies
  the elements in the borrowed range.
- An exclusive reference permits a replacement of the target. A writable
  slice permits changes to its elements within the borrowed range.
- Each byte in a mutable slice can take any value. The caller owns the
  storage and retains the original length. A write cannot extend the slice.
- A C handle has an opaque identity. Zero denotes null. Two handles can
  refer to the same external resource.
- The environment can invoke the supplied callbacks zero or more times in
  any order. The runtime enters the actual closure with its captured state.
  The next interaction observes its return value. A callback can reach
  another assertion.
- A call can stop or wait. Other runnable tasks can execute while a call
  waits. `no_park` describes task parking. It gives no termination guarantee.

A call that never returns **before** an assertion prevents that visit.
A call that never returns **during** an assertion prevents the required
completion. Moving the call across the start of the assertion changes the
property.

## Generate a shadow file

For external functions in `device.lang`, the compiler loads
`device.ffi.lean` beside the declaration. The same rule applies to
project dependencies and SDK modules. A module can supply this file
without a `main` function.

1. Run `some-lang proof show device.lang` to preview the templates.
2. Run `some-lang proof init device.lang` to create the files.
3. Edit `device.ffi.lean` to specify the calls that need stronger guarantees.
4. Run `some-lang check device.ffi.lean` to check each specification against its declaration.
5. Run `some-lang proof list main.lang` to review the caller's assumptions.

Each generated `FFI.Shadow` starts with `.unknown`. This value permits
the full default behavior. Use `some-lang proof add device.lang` to
append templates for new functions. The same [commands](cli.md#proof-templates)
manage the assertion proofs in `device.lean`.

Use a separate Lean namespace for each binding. Two automatically loaded
modules cannot define the same public Lean name. A library's shadow file
and its imports can register only functions declared in that library
source file.

## Supply a pure Lean function

The following C function widens the input before multiplication.
The Lean function specifies the result and promises normal completion.
The binding author must check both guarantees.

```c interval.c
#include <stdint.h>

uint64_t interval_ms(uint32_t seconds) {
    return (uint64_t)seconds * 1000;
}
```

```some-lang main.lang
extern "C" fn interval_ms(seconds: u32) -> u64 no_park;

fn main() -> void {
    #converted assert unsafe { interval_ms(3) } == 3000;
}

prove { holds main#converted; }
```

```lean main.ffi.lean
import SomeLang.FFI.Refine

def milliseconds (seconds : UInt32) : UInt64 :=
  seconds.toUInt64 * 1000

some_lang refine "interval_ms" using milliseconds
```

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- External: interval_ms (trusted: milliseconds) [entry]

set_option maxHeartbeats 1800000 in
-- main.lang:4:5
-- #converted assert unsafe { interval_ms(3) } == 3000
-- fn main() -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith main.program main.program.body 0
theorem main.program.assertion_converted_proof : main.program.assertion_converted := by
  some_auto
```

```output
```

Run `some-lang proof list main.lang` to inspect the assumptions.
Run `some-lang check main.lang` to verify the theorem.
Run `some-lang run main.lang --c-shim interval.c` to execute the C function.
The runtime keeps the check and the effects of the expression.

Use the C symbol in the shadow file. A caller can also use the qualified
name shown by the compiler, such as `device::interval_ms`. The compiler
rejects an unknown local selector, conflicting selections at the same
level and ABI mismatches.

### Select a specification in a caller

The compiler uses the first matching selection in this table.

| Location | Scope |
| --- | --- |
| `some_lang refine` before `some_lang assertions` in a proof file | All assertion theorems in that file |
| `main.ffi.lean` beside the selected executable entry `main.lang` | All assertion files for that entry, including dependencies |
| `device.ffi.lean` beside the declaration in `device.lang` | Every caller without an override |
| No selection | All ABI behaviors |

For example, if a dependency declares `interval_ms`, put the definition
of `milliseconds` and its registration in `main.ffi.lean` to use that
specification throughout the program. The entry can specify imported
functions even if the entry declares no external functions. The template
commands generate placeholders only beside the declarations.

Check each proof file in `some-lang proof list main.lang`. The deployed
implementation must satisfy **all** assumptions used by these files.
Two incompatible local assumptions cannot describe one implementation.

### Match the C signature

The [pure adapter](../lean/SomeLang/FFI/Pure.lean) accepts curried functions.
A constant describes a function with no parameters.

| some-lang | Lean |
| --- | --- |
| `bool` | `Bool` |
| `i8` through `i64` | `Int8` through `Int64` |
| `u8` through `u64` | `UInt8` through `UInt64` |
| `usize` | `SomeLang.FFI.Size` with a 64-bit value |
| Opaque handle | `SomeLang.FFI.Handle` |
| `&[u8]` | `List UInt8` |
| `void` result | `Unit` |

## Describe writes and callbacks

Use [`FFI.Shadow`](../lean/SomeLang/FFI/Basic.lean) for a writable slice,
a callback, raw floating-point bits, partial execution or a choice of
results. Its two indices specify the parameter list and result type.
The following shadow writes one byte at offset zero of argument zero.
The caller passes a slice that starts at index one of the array.

```c mark.c
#include <stddef.h>
#include <stdint.h>

int32_t mark(uint8_t *dst, size_t n) {
    if (n == 0) return -1;
    dst[0] = 65;
    return 1;
}
```

```some-lang main.lang
extern "C" fn mark(dst: &mut [u8]) -> i32;

fn main() -> void {
    let @dst: [u8; 3] = [1, 2, 3];
    let n = unsafe { mark(&mut dst[1..]) };
    #updated assert n == 1 && dst[0] == 1 && dst[1] == 65 && dst[2] == 3;
}

prove { holds main#updated; }
```

```lean main.lean
import SomeLang
open SomeLang SomeLang.Proof

def mark : FFI.Shadow [.bytes true] (.int .i32) where
  run input _ := match input.args with
    | [.bytes (_ :: _)] => .ret (.int 1) [(0, [65])]
    | _ => .ret (.int (-1))

some_lang refine "mark" using mark
some_lang assertions

-- External: mark (trusted: mark) [proof file]

set_option maxHeartbeats 1800000 in
-- main.lang:6:5
-- #updated assert n == 1 && dst[0] == 1 && dst[1] == 65 && dst[2] == 3
-- fn main() -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith main.program main.program.body 0
theorem main.program.assertion_updated_proof : main.program.assertion_updated := by
  some_auto
```

```output
```

Run `some-lang run main.lang --c-shim mark.c`. The program exits without
output. If the shadow requests an out-of-bounds write, the adapter stops
the modeled execution. In this example the call precedes the assertion.
That path cannot reach the assertion. If the call occurs inside the
expression, the same stop prevents the expression from finishing.

The runtime gives the shadow a snapshot of the arguments and a fresh
`FFI.Sample`. Use the sample to select any permitted reply. The proof
quantifies over all samples. `input.history` lists completed calls with
the most recent call first. `input.results` lists the callback results of
this invocation in the same order.

| Action | Effect |
| --- | --- |
| `.ret result writes updates` | Apply the byte writes, then the typed updates. Return the result. |
| `.call index args writes updates` | Apply the writes and updates. Invoke the callback at the zero-based argument index. Resume the shadow after the callback returns. |
| `.stop` | Stop this execution. An outstanding assertion fails. |
| `.invalid` | Stop the modeled execution with `.foreignContract`. An outstanding assertion fails. |

Both lists default to empty. Set `total := false` to allow the environment
to stop or wait at any interaction. The default value `true` makes the
shadow responsible for describing all behavior, including any stop or
repeated callback. For a bounded result, `sample.between lo hi` can
choose every integer in the inclusive interval. See the
[callback and short read tests](../tests/proof_ffi.rs).

## Describe C structs and typed borrows

Use `some-lang proof init` to generate the exact signature. Lean checks the
record name, field names, field order, types and fixed array lengths.
A shadow receives field values in declaration order. The C compiler checks
padding and offsets separately.

| some-lang | Shadow parameter | Argument snapshot |
| --- | --- | --- |
| `p: Point` | `.scalar point` | `.record [x, y]` |
| `p: &Point` | `.ref false point` | `.record [x, y]` |
| `p: &mut Point` | `.ref true point` | `.record [x, y]` |
| `ps: &[Point]` | `.slice false point` | `.slice points` |
| `ps: &mut [Point]` | `.slice true point` | `.slice points` |
| `row: &[Point; 2]` | `.ref false (.array point 2)` | `.array [a, b]` |

Here `point` names the Lean type description in the example below.
The existing `.bytes` parameter and `.bytes` snapshot apply to byte slices.
A callback takes and returns the same snapshots as a by-value call.

Each entry of `updates` pairs an argument index with a replacement value.
For a slice, supply a prefix of the borrowed range. The adapter rejects
writes to shared arguments, excess elements, invalid scalar values and
incorrect record or array shapes. A callback sees the effects of earlier
updates. When the shadow resumes, it receives fresh argument snapshots.

### Swap the first point and return its previous value

Save the three files in one directory. The shim must leave the rest of
the slice unchanged. The assertion checks both the return value and the
effect on the caller's array.

```c points.c
#include "some_lang_ffi.h"

Point swap_first(Point *points, size_t count) {
    if (count == 0) return (Point){0};
    Point first = points[0];
    points[0] = (Point){first.y, first.x};
    return first;
}
```

```some-lang main.lang
extern "C" struct Point { x: i32; y: i32; }
extern "C" fn swap_first(points: &mut [Point]) -> Point no_park;

fn main() -> void {
    let @points = [Point { x: 1, y: 2 }, Point { x: 3, y: 4 }];
    #ok assert {
        let first = unsafe { swap_first(&mut points[..]) };
        first.x == 1 && points[0].x == 2 && points[1].x == 3
    };
}

prove { holds main#ok; }
```

```lean main.lean
import SomeLang
open SomeLang.FFI

def point : Scalar := .record "Point" [("x", .int .i32), ("y", .int .i32)]

def swapFirst : Shadow [.slice true point] point where
  run input _ := match input.args with
    | [.slice []] => .ret (.record [.int 0, .int 0])
    | [.slice (.record [x, y] :: _)] =>
      .ret (.record [x, y]) (updates := [(0, .slice [.record [y, x]])])
    | _ => .invalid

some_lang refine "swap_first" using swapFirst
some_lang assertions

theorem main.program.assertion_ok_proof : main.program.assertion_ok := by
  some_auto
```

```output
```

Run `some-lang check main.lang` to check the proof with the shadow.
Run `some-lang run main.lang --c-shim points.c` to execute the C shim.
Both commands finish without output. The proof assumes the specified
behavior of the shim. It does not verify the C implementation.

## Review and override standard specifications

The SDK supplies the following specifications. The compiler loads the
relevant shadow files when it captures the program. Check that the
assumptions apply to the deployed runtime.

| Declaration companion | Assumptions |
| --- | --- |
| [`runtime/task_abi.ffi.lean`](../std/runtime/task_abi.ffi.lean) | Descriptor reads and writes can be short. A successful read preserves the suffix. An error can follow a partial modification. The file also covers open, close, waiting, length changes, synchronization and deadlines. |
| [`time/time.ffi.lean`](../std/time/time.ffi.lean) | The monotonic clock does not wrap during the program. Wall time can change in either direction. Clock queries can fail. |
| [`os/os.ffi.lean`](../std/os/os.ffi.lean) | The process ID and platform remain stable in this process. The processor count is positive and can change. |

The [integer reply rule](../lean/SomeLang/Runtime/Assertion/Foreign.lean)
connects a checked read-only reply to the actual frame, return cell and
external history. For example, `SomeLang.FFI.IO.write_region` requires
the selected implementation to match the descriptor shadow. It covers
a short write, a full write, an error, a stop and a wait. The caller
must still prove its retry loop and all subsequent visits. An override
changes which implementation the proof must justify.

```some-lang main.lang
import /os as os;

fn main() -> void {
    #stable assert os::pid() == os::pid();
}

prove { holds main#stable; }
```

```lean main.lean
import SomeLang

open SomeLang SomeLang.Proof

some_lang assertions

-- External: some_os_pid (trusted: SomeLang.FFI.OS.pid) [declaration]

set_option maxHeartbeats 1800000 in
-- main.lang:4:5
-- #stable assert os::pid() == os::pid()
-- fn main::main() -> void
-- Cover all legal schedules from main::main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith main.program main.program.body 0
theorem main.program.assertion_stable_proof : main.program.assertion_stable := by
  some_auto
```

```output
```

Run `some-lang proof list main.lang`. The entry for `some_os_pid` names
`SomeLang.FFI.OS.pid` as trusted. Run `some-lang check main.lang` to
verify the theorem.

To remove that assumption for this proof file, insert these lines
before `some_lang assertions`.

```lean
def anyPid : FFI.Shadow [] (.int .u32) := .unknown
some_lang refine "some_os_pid" using anyPid
```

Run `some-lang proof list main.lang` again. The entry now says
`unconstrained`. Verification fails because the default behavior permits
different process IDs and calls that do not complete.

### Prove a bound on a write

The write can block, fail or return a short count. Check the upper
bound on the success path. The assertion starts after the result arrives.
The generated template gives each external assertion a larger Lean
elaboration budget. This example uses the same setting.

```some-lang main.lang
import /io as io;

fn main() -> void {
    match (io::write(io::stdout(), "test\n")) {
        Result::Ok(n) => { #length assert n <= 5; },
        Result::Err(_) => {},
    };
}

prove { holds main#length; }
```

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- External: sl_std_fd_close (trusted: SomeLang.FFI.IO.fdStatus) [declaration]
-- External: sl_std_fd_write (trusted: SomeLang.FFI.IO.write) [declaration]

set_option maxHeartbeats 1800000 in
-- main.lang:5:28
-- #length assert n <= 5
-- fn main::main() -> void
-- Cover all legal schedules from main::main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith main.program main.program.body 0
theorem main.program.assertion_length_proof : main.program.assertion_length := by
  some_auto
```

```output
test
```

Run `some-lang check main.lang`. Changing the assertion to `n == 5`
requires an extra guarantee that the descriptor writes the entire
buffer. The SDK permits a short write. A failure can occur after an
external effect, for example, when the runtime restores descriptor flags.

## Review the trust boundary

The [host](../lean/SomeLang/Host/Refinements.lean) puts the selected
definitions into the proposition. It introduces no new Lean axiom.
`Runtime.AssertionHoldsWith` quantifies over every external choice stream.
Each choice can depend on the preceding execution. The compiler audits
the theorem against the selected program and those definitions.

For the proof to apply to the executable, the external implementation
must respect the [C binding rules](syntax.md#c-bindings). Its observable
behaviors must be a subset of the behaviors allowed by the shadow.
Check returned values, writes, callback order, lifetime, blocking and
termination. The proof does not establish that the C code satisfies the
specification. A wrong trusted specification can invalidate the conclusion.

The generated proposition uses the complete program. Each visit must
finish with `true` under the selected shadows. A malformed reply, an
invalid callback or a forbidden write stops the modeled execution.

| When the call stops | Effect on the selected assertion |
| --- | --- |
| Before the expression starts | This path cannot reach the site. Other paths can still reach it. |
| During evaluation | The expression cannot finish. The assertion fails. |
| After the expression returns `true` | The completed visit stays valid. Check later visits on every path that continues. |

If a trusted shadow always stops before `#fail assert false;`, the goal
`holds main#fail;` holds vacuously. The goal `reach main#fail;` fails.
If the real C function returns, the proof
does not apply to that execution. Review the trusted bindings with
`some-lang proof list` before relying on the proof.

An optional `FFI.ScalarReplies` certificate states that a shadow
returns a legal scalar without writes or callbacks on valid input.
The runtime still executes the call and validates the response.

When no visit is pending and only one task can run, an external stop
or wait ends the path. The [response rule](../lean/SomeLang/Runtime/Assertion/Respond.lean)
checks the responding path with the selected shadow. It keeps the
sample, buffer writes, callbacks, history and future oracle choices.

For an unused reply, the [read-only rule](../lean/SomeLang/Runtime/Assertion/ExternalFrame.lean)
can cover all possible return values without evaluating the shadow.
The declaration must have no writable buffer or callback target. The
rule still records the argument snapshots and the replacement reply.
A later shadow can read this history. If that shadow needs an exact
reply, `some_auto` can retry with the original call. These rules cannot
assume that a call inside a pending assertion finishes.

`some_auto` uses a bounded scan and splits remaining symbolic choices. The
[external scan](../lean/SomeLang/Proof/Assertion/External.lean) uses
classical choice to select a counterexample if one exists. A proof for
that selection rules out every counterexample. Large I/O
loops, recursive callbacks or an insufficient bound can leave obligations
open. Use `mir_assert fuel n` to change the bound. For unbounded behavior,
prove an invariant and progress in Lean. See the
[proof guide](../skills/some-lang/references/15-proofs.md#159-verification-boundary) for other assumptions.
