# 15 Program Proofs with Lean

A sensor counts the readings in a batch. After 41 readings, the next
reading should bring the count to 42. The counter uses a single byte.
What happens after 255 readings?

We will check that the new count exceeds the old count. Lean can prove
that this check succeeds on every visit, even in a program that aborts
on overflow. To understand why, we will follow the check into Lean and
change one line at a time.

The compiler gives Lean a model of the compiled program. Some properties
fit directly in some-lang. Others need a statement in Lean.

| Question | How to ask it |
| --- | --- |
| Does execution reach this line? Does the check succeed on every visit? | [Name a point in some-lang](#151-from-source-to-a-lean-theorem) and select a goal with `prove`. |
| What does this function return? When does it abort? | [Bind the function in Lean](#154-specify-a-result-in-lean) and state the result directly. |
| Which implementations satisfy a property? What can a caller assume? | [Export a predicate from Lean](#155-use-a-lean-predicate-in-some-lang) and use it as a law in some-lang. |

Sections 15.1 to 15.3 use the same two files. The compiler generates all
the Lean code for these sections. Later examples use separate directories.
The last two sections cover [C calls](#156-check-a-call-to-c) and
[project settings](#157-check-proofs-in-a-project).

Use the [some-lang toolchain](../../../docs/cli.md#toolchain) and trusted
source files. Lean commands and source transformations can execute code
on the build machine.

## 15.1 From source to a Lean theorem

### Generate a proof file

Save this program as `main.lang` in an empty directory.

```some-lang main.lang
fn increment(count: u8) -> u8 {
    let next = count + 1;
    #grew assert next > count;
    next
}

fn main() -> void {
    let _ = increment(41);
}

prove { holds increment#grew; }
```

The statement `#grew assert next > count;` names the check `grew`.
At runtime the program evaluates `next > count` once per visit. A false
result aborts the program. A named assertion by itself requires no theorem.

The `prove` block adds a compile-time obligation. Read
`holds increment#grew;` as follows. Start at `main`. Every time a call to
`increment` reaches `#grew`, the expression must finish with `true` in
that call. The compiler requires a proof before it runs or builds this
standalone program.

Preview the proof, create `main.lean`, then check the program.

```sh
some-lang proof show main.lang
some-lang proof init main.lang
some-lang check main.lang
```

The generated `main.lean` is complete for this example.

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- main.lang:3:5
-- #grew assert next > count
-- fn increment(count: u8) -> u8
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt increment.program increment.program.body 0
theorem increment.program.assertion_grew_proof : increment.program.assertion_grew := by
  some_auto
```

Run `some-lang run main.lang`. The program exits successfully without output.

```output
```

Read the last two lines as `theorem name : claim := by ...`.
In Lean, a proposition has type `Prop`. A proof is a term whose type is
that proposition. A **tactic** is a command that helps construct the term.

Here the compiler supplies the proposition `increment.program.assertion_grew`
and requires a theorem named `increment.program.assertion_grew_proof`.
The tactic `some_auto` constructs the proof. A handwritten proof can replace
the tactic. Adding an extra hypothesis or proving an easier claim would
change the required type and fail the check.

### How Lean gets the program

The proof file contains no definition of `increment`. Where does Lean find
the addition and the comparison?

The some-lang compiler lowers the source to its **mid-level intermediate
representation** (MIR). MIR gives each function a body of basic blocks with
explicit operations, calls and branches. After ownership analysis, the Rust
driver embeds Lean and passes the selected graph of MIR bodies to it.
Lean represents the program as a value of type `SomeLang.Runtime.Program`.

```text
main.lang  ─► MIR and selected goal ─► required proposition ───┐
                                                               ├─► Lean kernel
main.lean  ─► tactics ────────────────► proof term ────────────┘
```

This is a **deep embedding**. The language's instructions are data in
Lean. The Lean function [`Runtime.step`](../../../lean/SomeLang/Runtime/Step.lean)
defines what one step does to the program state. That state includes the
call stack, heap, loans, tasks and external interactions. A proof can reason
about those steps, including steps in callees.

The [compiler bridge](../../../src/lean/capture.rs) constructs the program
in memory. The compiler combines the selected entry, marker and goal with
this program to define a proposition. It installs both definitions in the
Lean environment before Lean reads the theorem.

In the proof file, `import SomeLang` loads the runtime and proof tools.
`some_lang assertions` also makes the generated definitions available
when [opening the proof in an editor](../../../lean/README.md#lean-in-vs-code).
The editor can read the last saved bindings. The compiler checks the
proof against the current source.

### Inspect the claim

Append these commands to `main.lean`. Run `some-lang check main.lean`
to see their output.

```lean
#print increment.program.assertion_grew
#reduce increment.program.entry
#reduce increment.program.body
#reduce increment.program.sites.grew
```

```text
def increment.program.assertion_grew : Prop :=
Runtime.AssertionHoldsAt increment.program 1 0 FFI.World.empty
0
1
0
```

`Runtime.AssertionHoldsAt` takes the program, the body containing the
assertion, the site within that body and the initial external world.
The last three lines show how the compiler selected the entry and site.

| Binding | Value | Meaning in this graph |
| --- | --- | --- |
| `increment.program.entry` | `0` | Start execution in `main`. |
| `increment.program.body` | `1` | Watch the body of `increment`. |
| `increment.program.sites.grew` | `0` | Watch the first site in that body. |

`FFI.World.empty` gives the initial external world for this program.
Use the generated names in Lean. Adding a precondition later in this
chapter changes the site number.

Remove the four inspection commands before continuing. The command
`some-lang run --interpreter lean main.lang` runs one execution of this
program. The theorem covers every execution specified by its proposition.

## 15.2 What a visit guarantees

### Why 255 passes `holds`

Change `increment(41)` to `increment(255)` in `main.lang`. Leave the
proof file unchanged.

```sh
some-lang check main.lang
some-lang run main.lang
```

The check succeeds. The run reports `integer overflow`. To see the order
of events, run `some-lang dump mir main.lang`. The relevant operations in
`increment` appear in this order, with temporary storage omitted.

```text
                       count = 41                 count = 255
Add                    next = 42                  abort
ProofStart #grew       begin the visit
Gt                     42 > 41
ProofAssert #grew      finish with true
Return                 return 42
```

`ProofStart` marks the start of evaluation. `ProofAssert` reads the
computed Boolean. The addition runs **before** `ProofStart`. When the
addition overflows, the failing execution has no visit to `#grew`.
The `holds` obligation on that path is therefore true.

### Require progress with `reach`

Keep the input at 255. Replace the `prove` block with this one.

```text
prove {
    holds increment#grew;
    reach increment#grew;
}
```

Append the missing theorem and check again.

```sh
some-lang proof add main.lang
some-lang check main.lang
```

The check now fails with `P002`. The `reach` goal requires every legal,
fair execution to visit the **start** of `#grew` at least once. Restore
the input to 41. Both goals now pass.

For a single call with no other visits, moving a computation across the
marker changes which claim fails.

| What happens | `reach` | `holds` |
| --- | --- | --- |
| The addition overflows before `#grew`. | Fails | Passes |
| The addition overflows inside `#grew assert count + 1 > count;`. | Passes | Fails |
| The expression finishes with `false`. | Passes | Fails |
| The expression finishes with `true`, then the program aborts. | Passes | Passes |

A return or infinite loop before the marker also prevents a visit.
Once a visit starts, an early exit, an abort or an infinite loop that
prevents the matching result violates `holds`. To require progress beyond
a call, place a bare marker such as `#saved;` after the call and request
`reach` there. A bare marker has no expression for `holds` to check.

An assertion expression can call functions, move values and update storage.
The ordinary ownership and short-circuit rules apply. Selecting both goals
still evaluates the expression only once. See the
[example that increments a counter inside an assertion](../../../lean/Tests/assertions/effects.lang).

### Visits and schedules

Suppose `main` calls `increment(41)` and then `increment(255)`.
The first call reaches `#grew` and finishes the check. The second call
aborts before the marker. **Both program goals pass.** One visit suffices
for `reach`, and the only visit satisfies `holds`.

In a loop, `holds` must cover every iteration that reaches the marker.
In a recursive call, a successful inner check cannot finish an outer
check. The runtime identifies the invocation that started each evaluation.

With several tasks, the [visit rule](../../../lean/SomeLang/Runtime/Assertion.lean)
considers every state reachable by a finite sequence of legal scheduling
choices. From each start, every legal, fair continuation must produce the
matching `true` result in finitely many steps.

[Weak fairness](../../../lean/SomeLang/Runtime/Trace.lean) means that a task
that stays runnable must eventually run. The model also includes every
finite sequence of legal choices followed by the default scheduler.
A finite failure counts even if the default run succeeds. For example,
a second task can abort the program before a worker reaches its marker.
The [worker counterexample](../../../lean/Tests/AssertionScope.lean) proves
that this worker reaches the point when run alone and that the program
can miss it.

## 15.3 Select an entry

So far `main` supplies the only input to `increment`. A library author
might want the same two guarantees for every input the function accepts.
Keep the program goals and add a second block.

```text
prove increment {
    holds #grew;
    reach #grew;
}
```

Run `some-lang proof add main.lang`, then `some-lang check main.lang`.
The program goals still pass for 41. The new `reach` goal fails because
the **independent entry** must also cover 255.

| | `prove { ... }` | `prove increment { ... }` |
| --- | --- | --- |
| Starting point | The selected executable | A fresh invocation of `increment` |
| Inputs to `increment` | Values and storage supplied by callers in this program | All independent inputs allowed by the signature |
| `holds` | Every visit to `increment#grew` | Every visit to `#grew` from this entry, including recursive calls |
| `reach` | A visit in any invocation on each fair execution | A visit in the initial invocation for each admitted input on each fair execution |

Both entries use `Runtime.step`. The starting state changes.
An independent goal can name a function that `main` never calls.
A program goal needs a concrete body in the executable graph. A call in
an unreachable branch can put a body in the graph without producing a
visit. For a [generic function](../../../lean/Tests/assertions/generic.lang),
a program goal covers each concrete instance in the graph.

### Who must establish a precondition?

Add `requires(count < 255)` to the signature. Here is the complete program.

```some-lang main.lang
fn increment(count: u8) -> u8 requires(count < 255) {
    let next = count + 1;
    #grew assert next > count;
    next
}

fn main() -> void {
    let _ = increment(41);
}

prove {
    holds increment#grew;
    reach increment#grew;
}

prove increment {
    holds #grew;
    reach #grew;
}
```

Run `some-lang proof add main.lang` again. The compiler adds two theorems
for the precondition. It also reports that the proof context of the four
existing goals changed. The precondition now occupies site zero and
`#grew` occupies site one. The names of the four theorems stay the same.

Run `some-lang proof show main.lang` to inspect the new comments.
Here are the six declarations in a fresh template, with comments omitted.

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

theorem increment.requires0_proof : increment.requires0 := by
  some_auto
theorem increment.program.assertion_grew_proof : increment.program.assertion_grew := by
  some_auto
theorem increment.program.reach_grew_proof : increment.program.reach_grew := by
  some_auto
theorem increment.independent.requires0_proof : increment.independent.requires0 := by
  some_auto
theorem increment.independent.assertion_grew_proof : increment.independent.assertion_grew := by
  some_auto
theorem increment.independent.reach_grew_proof : increment.independent.reach_grew := by
  some_auto
```

Run `some-lang check main.lang`. All six goals pass. Running the program
produces no output.

```output
```

Follow the input 255 through each entry to see why there are two
precondition theorems.

- **Independent entry.** `increment.independent.requires0` requires
  the condition to finish with a Boolean. In the initial invocation,
  the condition returns `false` for 255. This excludes 255 from the
  inputs that must reach `#grew`. An abort or divergence inside the
  condition fails the proof.
- **Program entry.** `increment.requires0` requires every call in this
  program to pass the check. Changing `main` back to `increment(255)`
  violates that goal. A recursive call inside an independent proof must
  also pass the precondition.

At runtime a false precondition aborts the call. Several `requires` clauses
run once each in source order until one fails. Each later clause and the
body see the effects of earlier clauses. A condition that rejects every
input can leave the body with no visits. Check that the condition admits
the intended inputs.

### Which storage does an independent entry cover?

An independent invocation starts with one task and fresh storage.
The proof must show that at least one argument list fits the signature.
It must also show that the runtime can initialize every valid argument
list that matches the parameter types and layouts. The function then
evaluates its preconditions.

Each reference or slice in an input gets **separate backing storage**,
including references inside aggregates. Two shared references in a real
call may point to the same value. Even two disjoint mutable slices may
come from the same array.

A precondition can filter the inputs the runtime constructs. It cannot
create a missing alias. To check two halves of one array, split the array
inside a wrapper and prove the wrapper, or select the actual calling
program. Construct live handles inside a caller as well. The
[storage example](../../../docs/lean-mir.md#input-storage-and-aliasing)
shows why `recombine_slices` can distinguish the two arrangements.

## 15.4 Specify a result in Lean

With `increment(41)` in `main`, try one more change. Replace the final
`next` in `increment` with `count`. Keep the calculation and `#grew` unchanged.
All six theorems still pass, but the function now returns 41 instead of 42.
The assertion describes a local value. The caller cares about the return
value.

### Bind a function directly

Start a new directory. This version keeps only the arithmetic so we can
specify both the normal result and the overflow case.

```some-lang main.lang
fn increment(count: u8) -> u8 { count + 1 }

fn main() -> void {
    let _ = increment(41);
}
```

Create `main.lean` by hand. The file will supply both the statements
and their proofs. An ordinary function needs no source annotations for
this use of Lean.

```lean main.lean
import SomeLang
open SomeLang SomeLang.Proof

some_lang counter function "increment"

@[some_contract]
theorem increment_result (n : Int) (lo : 0 ≤ n) (hi : n < 255) :
    Returns counter [.int .u8 n] (.int .u8 (n + 1)) := by
  mir_vcg

theorem increment_small (n : Int) (lo : 0 ≤ n) (hi : n < 100) :
    Returns counter [.int .u8 n] (.int .u8 (n + 1)) := by
  have fits : n < 255 := by omega
  some_auto fuel 0

theorem increment_full :
    Aborts counter [.int .u8 255] .arithmeticOverflow := by
  mir_vcg
```

Run `some-lang check main.lang` to check the companion. The program runs
without output.

```output
```

This time the request starts in Lean. When the [embedded Lean frontend](../../../lean/SomeLang/Host/Frontend.lean)
reaches `some_lang counter function "increment"`, it pauses. The Rust
driver resolves `"increment"` in the neighboring `main.lang` and captures
the function and its callees. Lean resumes with the program bound to the
name `counter`. The theorems below that line can use `counter` as data.

### Run the captured program in Lean

Append these commands to `main.lean` and run `some-lang check main.lean`.

```lean
#reduce SomeLang.execute counter [.int .u8 41] 64
#reduce SomeLang.execute counter [.int .u8 255] 64
```

```text
Observation.stopped (Outcome.returned (Value.int IntTy.u8 (Int.ofNat 42)))
Observation.stopped
  (Outcome.failed { body := 0, block := 0, operation := 10 } (Fault.abort AbortReason.arithmeticOverflow))
```

`SomeLang.execute` initializes the program with the argument list,
runs the default scheduler and reports the outcome. Lean computes these
steps directly from `counter`. The final `64` limits each experiment to
64 runtime steps. The first run returns 42. The second stops at the
addition. The instruction index can change when the compiler changes.
The theorem about overflow names only the reason.

### Quantify over the inputs

Read `increment_result` from left to right.

1. `n : Int` introduces a mathematical integer.
2. `lo` and `hi` restrict the theorem to `0 ≤ n < 255`.
3. `[.int .u8 n]` supplies a list containing one machine value.
4. `Returns` requires a finite execution that returns the byte `n + 1`.

The bounds are hypotheses of this Lean theorem. They insert no runtime
checks. `increment_full` covers the remaining byte and specifies the
exact reason for the abort.

Replace `count + 1` with `count` and run `some-lang check main.lang`.
The proof now leaves the impossible goal `n = n + 1`. This is the
return-value error that the assertion missed. Restore the addition
before continuing.

The [result predicates](../../../lean/SomeLang/Proof/Result.lean) start a
fresh entry with the **default scheduler and default external world**.
This choice matters for concurrent programs. A `holds` goal quantifies
over all legal schedules as described in [Section 15.2](#visits-and-schedules).

| Predicate | What the proof establishes |
| --- | --- |
| `Returns` | The function returns the specified value and updates to exclusive inputs. |
| `Aborts` | The function aborts for the specified reason. |
| `Total` | Execution reaches an observable outcome that satisfies a predicate. |
| `Safe` | The entry accepts the inputs. If execution stops, the outcome must satisfy the predicate. Execution may continue forever. |

For an exclusive input, the result can also specify what remains in its
storage. See the [array proofs](../../../lean/Examples/Arrays.lean).
For a function in another file, supply a [source path or project
entry](../../../docs/lean-mir.md#select-a-function) in the `some_lang` command.

### Automatic proof search

`mir_vcg` follows the MIR and generates conditions for the branches it
encounters. For `increment_result`, Lean must establish that the sum fits
in a byte. The hypotheses supply that bound.

`@[some_contract]` makes the first theorem available to `some_auto`.
In `increment_small`, `omega` derives the missing bound by integer arithmetic.
The tactic can then apply `increment_result`. The zero execution budget in
`some_auto fuel 0` makes this reuse visible.

For a generated assertion, start with `some_auto`. It tries matching
theorems and can [skip work](../../../docs/lean-mir.md#choose-a-proof-method)
if it proves that the work cannot affect the claim. It can also explore
the original execution paths. Use `some_auto using [myTheorem]` to supply
a candidate. Lean must verify its premises. When the tactic uses the
[optional Z3 executable](../../../docs/cli.md#toolchain), Lean still
checks the reconstructed proof.

A call inside another program sees its caller's heap and other tasks.
To use a theorem during that call, the proof must account for this live
state. For example, the [sorting rules](../../../docs/lean-mir.md#use-the-sdk-sorting-proofs)
check the actual comparator and slice cells. They supply the resulting
state so the proof can continue in the caller.

## 15.5 Use a Lean predicate in some-lang

In the previous section, the author of `main.lean` chose the statement
of `increment_result`. Suppose several counters must all meet this
specification. A **law** lets the author of each some-lang module request
the same property by name.

### Export the property from Lean

Start another directory. Save this definition as `Counting.lean`.

```lean Counting.lean
import SomeLang
open SomeLang SomeLang.Proof

@[some_law "step: fn(u8) -> u8"]
def CountsOne (step : Law.Operation) : Prop :=
  step.environment = none ∧
  ∀ n : Int, 0 ≤ n → n < 255 →
    Returns { step.program with entry := step.body }
      [.int .u8 n] (.int .u8 (n + 1))
```

The attribute `@[some_law "..."]` describes the arguments that some-lang
can supply. Here the subject is a function that takes one byte and returns
one byte. The compiler passes its [`Law.Operation`](../../../lean/SomeLang/Proof/Law.lean)
to the Lean predicate. The operation identifies the captured program and
the selected body. Two functions with identical signatures can have
different bodies.

Read the formula as two requirements joined by `∧`. The first requires
a direct function with no closure environment. The second uses `∀` to
say “for every” and `→` to introduce each condition.
It selects that function's body as the entry of the captured program.
This law uses the same default scheduler as before and leaves the case
`n = 255` open. A law author can use `Law.Operation.Returns` for fresh
calls that must cover all legal, fair schedules, permitted external
replies and admitted captures.

### Request the law in source

Save the following as `main.lang` beside `Counting.lean`.

```some-lang main.lang
import law ./Counting as spec;

fn increment(count: u8) -> u8 { count + 1 }

prove spec::CountsOne(increment);

fn main() -> void {}
```

`import law` makes the exported predicate available under `spec`.
`prove` selects the actual implementation of `increment`. The empty
`main` is sufficient because the law selects its own subject.

Run `some-lang proof init main.lang`. Add the binding and the result
theorem from the previous section. Complete the generated theorem as
follows.

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

some_lang counter function "increment"

theorem increment_result (n : Int) (lo : 0 ≤ n) (hi : n < 255) :
    Returns counter [.int .u8 n] (.int .u8 (n + 1)) := by
  mir_vcg

-- main.lang:5:7
-- spec::CountsOne(increment)
-- Prove CountsOne(increment)
theorem laws.spec_CountsOne_increment.holds_proof : laws.spec_CountsOne_increment.holds := by
  exact ⟨rfl, increment_result⟩
```

Run `some-lang check main.lang` to verify the law. Running `main.lang`
produces no output.

```output
```

`exact ⟨rfl, increment_result⟩` supplies both parts of the conjunction.
Lean reduces the selected operation's environment to `none`, so `rfl`
proves the first equality. For the second part, Lean checks that the
program in `increment_result` and the program selected by the law reduce
to the same value. This is an example of **definitional equality**.
A matching function signature alone would give no such guarantee.

### Use a law about a type

The [standard library](../../../std/algorithm/README.md#comparison-laws)
combines several predicates in a some-lang module. Use a regular import
for that module. The [Boolean equality example](../../../lean/Tests/assertions/equivalence.lang)
requests one of its laws.

```text
import /algorithm/laws as rules;
prove rules::Equivalence(bool);
```

The law parameter `T: PartialEq` tells the compiler which operation to
supply in a `Law.TypeBinding`. The bound identifies the implementation
of equality. The [proof](../../../lean/Tests/assertions/equivalence.lean)
establishes that this implementation is reflexive, symmetric and transitive.
Other types can implement `PartialEq` without satisfying all three laws.

### Fix a callback or assume a property

The [ordering example](../../../examples/ordering.lang) chooses one
implementation for a proof of a sorting function.

```text
prove check_pair[less = asc] {
    reach #ordered;
    holds #ordered;
}
```

The brackets fix `less` to `asc` in this proof. They can also fix type
parameters. For example, `[T = u8, less = asc]` fixes two parameters by
name. The remaining type and callback parameters range over all
[compatible instances](../../../docs/lean-mir.md#conditional-proofs-and-generic-functions),
including ones that `main` never uses. Runtime calls keep their ordinary
argument lists.

The [departure example](../../../examples/earliest.lang) asks a different
question. Its function `check_next` passes two departure hours, 14 and 9,
to `min_by`. Under what conditions on the comparator will `min_by` select 9?

```text
import law ./Proof/Compare as cmp;

law ByTime(less: fn(&u8, &u8) -> bool) =
    cmp::Plain(less) + cmp::Refines(less, earlier);

prove check_next {
    given ByTime(less);
    reach #earliest;
    holds #earliest;
}
```

The `+` combines two [Lean predicates](../../../examples/Proof/Compare.lean).
`Plain` requires an empty capture and a program without resources or
custom destructors. `Refines` requires the same result and effects
whenever the reference comparison `earlier` returns in the caller's state.
This matters because a comparator can change state between calls.

Write `given` before the first goal in an independent block.
Here `given ByTime(less);` makes both predicates hypotheses of each
theorem in the block.
The [proof](../../../examples/earliest.lean) establishes the conclusion
for every compatible instance satisfying both hypotheses. It also exhibits
an instance that satisfies them. Unsatisfiable premises would make the
implication true without covering any implementation.

The some-lang file also contains `prove { holds check_next#earliest; }`.
A program block cannot assume a law with `given`. Changing the actual
callback in `main` to descending order breaks the program proof. The
conditional claim about `ByTime` still stands.

| Form | When does it matter? |
| --- | --- |
| `requires(expr)` | Runs on every call. Generates precondition obligations in checked graphs. |
| `given Law(...)` | Supplies a hypothesis in one independent proof block. It cannot restrict runtime calls or select an interface implementation. |
| `prove Law(...);` | Requires evidence for the named application when proof checking is enabled. |

## 15.6 Check a call to C

[Chapter 11](11-ffi.md#111-passing-numeric-values) used a C function to
convert the sensor's sampling interval to milliseconds. How can a proof
depend on the conversion when Lean has only the C declaration?

Create a new directory with the following two files.

```c interval.c
#include <stdint.h>

uint64_t interval_ms(uint32_t seconds) {
    return (uint64_t)seconds * 1000;
}
```

```some-lang main.lang
extern "C" fn interval_ms(seconds: u32) -> u64 no_park;

fn main() -> void {
    #delay assert unsafe { interval_ms(3) } == 3000;
}

prove { holds main#delay; }
```

Run `some-lang proof init main.lang`. This time the compiler creates
**two** files.

| File | Role |
| --- | --- |
| `main.lean` | Proves the caller's claim for every behavior allowed by the selected external specifications. |
| `main.ffi.lean` | Describes the behavior Lean may assume for the C functions declared in `main.lang`. |

Run `some-lang check main.lang`. Expect `P002`. The generated shadow starts
as `.unknown`. A call can return any `u64`, wait or stop. A reply of 3001
already refutes the claim. The optional `model` block from Chapter 11
supplies ownership information only.

Replace `main.ffi.lean` with this **trusted shadow**.

```lean main.ffi.lean
import SomeLang.FFI.Refine

def milliseconds (seconds : UInt32) : UInt64 :=
  seconds.toUInt64 * 1000

some_lang refine "interval_ms" using milliseconds
```

Run `some-lang proof list main.lang`. The line for `interval_ms` now
identifies `milliseconds` as trusted. The declaration in `main.lean` stays
the same. Here is the template with its assumption comment refreshed
from `some-lang proof show main.lang`.

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- External: interval_ms (trusted: milliseconds) [entry]

set_option maxHeartbeats 1800000 in
-- main.lang:4:5
-- #delay assert unsafe { interval_ms(3) } == 3000
-- fn main() -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsWith main.program main.program.body 0
theorem main.program.assertion_delay_proof : main.program.assertion_delay := by
  some_auto
```

Check the proof, then execute the real C function with the Rust interpreter.

```sh
some-lang check main.lang
some-lang run main.lang --c-shim interval.c
```

```output
```

The generated `Runtime.AssertionHoldsWith` proposition covers every
sequence of external replies permitted by the selected shadows. The
Lean interpreter cannot execute the C shim. Use the Rust interpreter
or a native build to test the external implementation.

Change the multiplier in the C file to 1001. The Lean proof still checks
because its assumption has not changed. The run now aborts because the
real call returns 3003. The binding author must establish that the actual
C behavior agrees with the shadow.

The same visit rule applies to external calls. Moving `interval_ms(3)`
before the assertion would let a stopped call prevent the visit. Inside
`#delay`, a stopped call prevents the required result. A faulty shadow
can make an assertion hold by excluding all visits. Review
[shadow selection, writes and callbacks](../../../docs/lean-ffi.md) when
a dependency supplies an external function.

## 15.7 Check proofs in a project

The preceding examples pass `main.lang` directly to the compiler. This
selects proof checking for all loaded source modules. In a project,
each entry starts with checking disabled. A library can provide a
verification executable while ordinary clients keep their own policy.

### Choose the files to check

For the first counter example, save this `some.toml` beside `main.lang`
and `main.lean`. Both entries select the same source.

```toml
manifest_version = 1

[package]
name = "readings"
kind = "project"

[project]
default = "demo"

[project.entries]
demo = "main.lang"
verify = "main.lang"

[proof.entries.verify]
check = true
```

```sh
some-lang check --entry demo
some-lang proof list --entry verify
some-lang check --entry verify
```

Both executables evaluate the same assertions and preconditions.
Only `verify` requires the proofs. Try moving `main.lean` out of the
directory. The `demo` check still succeeds. The `verify` check reports
`P001`. Restore the file before continuing.

The scope of `verify` includes the loaded modules of the entry package
and their ordinary Lean companions, even files with no generated goals.
A missing required proof blocks `check`, `run` and `build` for this entry.

To check goals declared in a dependency against this executable, use
`check_dependencies`. To control automatic discovery of published theorems,
use `reuse_dependencies`. These settings are independent. A proof about a
library's test executable covers the calls made by that executable.
See [entry settings](../../../docs/cli.md#select-proofs-for-an-entry).

Keep the proof files under version control. Use the same entry for
generation and verification.

| Command | Use it to |
| --- | --- |
| `proof init` | Create missing companions for a new example. An existing target prevents creation. |
| `proof show` | Preview fresh templates without editing files. |
| `proof add` | Append missing declarations and preserve handwritten proofs. |
| `proof list` | Inspect the selected entry, goals, premises, trusted shadows and candidate theorems. |
| `check` | Verify the statements and proofs against the current program. |

The companion belongs beside the module containing `prove`. A shadow
belongs beside the external declaration. A library with only independent
goals and laws can run `some-lang check lib.lean` without an executable.
An explicit check of a Lean file selects that file and its imports
regardless of the project policy.

### Read a failed proof

First identify the claim. Run `proof list` with the same target. Check the
entry, the marker, each fixed parameter and each hypothesis. A `deferred`
line means that the listing left proof search for `check`.

| Diagnostic | Next step |
| --- | --- |
| `P001` | Create the missing file with `proof init` or add missing declarations with `proof add`. |
| `P002` | Read the Lean message. Inspect the generated proposition and the failing input, branch or remaining goal. |
| `P003` | Check the reported path and access to the proof inputs. |

A failed search can leave a true claim unproved. A concrete execution that
violates the claim requires a change to the program or specification.
Increasing a step budget cannot make 255 fit the counter's precondition.

- `mir_assert fuel 128` scans runtime paths. `mir_slice` tries to remove
  irrelevant work. The fuel bounds proof search. The theorem still covers
  executions of arbitrary length.
- For a loop with no fixed bound, a proof can use induction or an invariant.
  The [counter proof](../../../lean/Examples/Count.lean) uses `mir_step`
  to verify individual segments and carries pending visits across them.
- For a reusable call theorem, see the [MIR proof guide](../../../docs/lean-mir.md#reuse-a-theorem).
  Run `some-lang check --std` to prepare the standard library's proof modules.

### What a successful check establishes

A successful check covers the obligations selected by the entry. A proof
about an assertion leaves [general runtime safety](../../../lean/SomeLang/Runtime/Safety.lean)
and termination of the rest of the program open.

The compiler checks the required theorem names and types, replays safe
declarations in the Lean kernel and audits theorem dependencies. The
permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
A proof that depends on `sorry`, an extra axiom or `native_decide` fails
the audit.

The conclusion concerns the captured MIR under the selected assumptions.
The [verification boundary](../../../docs/lean-mir.md#verification-boundary)
includes the translation to MIR, the construction of Lean values, agreement
with the Rust interpreter and native code generation. The theorem does
not verify those components.

Before relying on the result, read the claim back in program terms.
For the counter, `holds` checks every visit, `reach` requires a visit,
and `Returns` specifies the value that leaves the function. Only the last
claim detects a function that checks `next` and then returns `count`.

[Previous chapter](14-services.md) · [Back to contents](../SKILL.md)
