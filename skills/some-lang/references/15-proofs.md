# 15 Program Proofs with Lean

**The proof of each required `proof_assert` starts at the selected executable
entry.** Each time execution reaches the assertion, the expression must
finish with `true` in the invocation that started it. Changing a caller
can add new visits to an existing assertion.

Standalone sources require proofs. In `some.toml`, use `check = true`
under `[proof.entries.NAME]` to enable checking for one entry. With
checking disabled, the program still evaluates the expression and aborts
on a false result. See [project settings](../../../docs/cli.md#select-proofs-for-an-entry).

Use `local_assert` and `local_reach` to [select an independent function
entry](#152-select-an-entry) directly in some-lang. Both entries use
the same heap, instruction semantics and scheduler. The entry determines
which initial states the proof covers.

| Task | Lean interface |
| --- | --- |
| Identify the exact goal for an assertion | [Compiler bindings](#151-from-source-to-a-lean-environment) |
| Generate templates for the missing theorems | [Proof files](#generate-a-proof-file) |
| Check all visits from the program entry | [`Runtime.AssertionHoldsAt`](#155-the-runtime-proposition-and-schedule-search) |
| Describe a foreign function | [Lean shadows and external assumptions](../../../docs/lean-ffi.md) |
| Prove an additional assertion for every function input | [`Runtime.AssertionHolds`](#152-select-an-entry) |
| Automate an assertion proof | [`some_auto`, `mir_slice` and `mir_assert`](#153-choose-a-proof-method) |
| Apply a theorem inside a running program | [Checked calls](#154-use-a-call-theorem) |
| Specify termination, return values or exclusive updates | [`Returns`, `Safe`, `Total` and `mir_vcg`](#156-function-contracts-and-proof-reuse) |
| Work directly with states and traces | [Machine API](#157-machine-and-proof-api) |

## 15.1 From source to a Lean environment

The compiler lowers `proof_assert(e)` into `Op.proofStart site`, the ordinary
MIR for `e`, and `Op.proofAssert site operand`. Both markers
carry the same site number. The evaluation can span multiple basic blocks
and calls. A diverging path can contain the start without reaching the
check. The expression can mutate state. The check reads the computed
operand once. See the [short-circuit example](../../../lean/Tests/assertions/effects.lang)
and [its two obligations](../../../lean/Tests/assertions/effects.lean).

For a checked entry, after ownership analysis the [driver](../../../src/driver.rs) calls
[`verify_files`](../../../src/lean/proof.rs) through `lean::verify`.
The verifier groups start markers by source file, MIR body and site.
A site in a checked module `path/f.lang` requires `path/f.lean`. If that module has a
companion proof file, the verifier checks that file even when the module
has no sites. The driver constructs the `CheckedProgram` for the execution
backends only after verification succeeds.

The Rust driver embeds Lean. The [bridge](../../../src/lean/capture.rs)
captures a graph of concrete instances for each entry. All `proof_assert`
and `proof_reach` sites use the executable graph. Each function with a local
site has its own graph. The [frontend](../../../lean/SomeLang/Host/Frontend.lean)
installs the graph as ordinary Lean definitions. A proof reduces these
definitions without a compiler callback.

For a `proof_assert` at site zero in `f`, the compiler provides `f.assertion0 : Prop`
and requires a theorem named `f.assertion0_proof`. The type of the theorem
must be definitionally equal to the generated proposition. Use `#print f`
to inspect the program and `#print f.assertion0` to inspect the proposition.

| Generated binding | Meaning |
| --- | --- |
| `f : SomeLang.Runtime.Program` | The captured program. `f.entry` identifies its executable entry. |
| `f.body : Nat` | The body that contains the assertion. It can differ from `f.entry`. |
| `f.assertion0 = SomeLang.Runtime.AssertionHoldsAt f f.body 0` | The graph has no external calls. Check all visits under the runtime scheduling rules. |
| `f.assertion0 = SomeLang.Runtime.AssertionHoldsWith f f.body 0 bindings` | The graph contains external calls. Also cover every external choice allowed by the selected bindings. |
| `f.sources` | Source names and positions for diagnostics. These do not enter the program value. |

The graph retains calls after the last assertion. All bindings have
the same [runtime representation](../../../lean/SomeLang/Runtime/IR.lean).
The [runtime step](../../../lean/SomeLang/Runtime/Step.lean) defines
the effect of each instruction.

The graph includes calls in branches that execution might never take.
A site in such a branch still needs a theorem. If the executable graph
has no concrete body for a program assertion or reach marker, the compiler
reports `P002`. This also
applies to a generic function with no instantiation. Select an entry
that calls the function.

Distinct implementations or instances can have the same source spelling.
The compiler uses `f.instance0`, `f.instance1` and so on when it needs to
disambiguate them. Anonymous bodies use available names such as `closure0`.
If Lean already defines `id`, the program name becomes `id.program`.
The theorem name remains `id.assertion0_proof`.

### Generate a proof file

Save this program as `main.lang`.

```some-lang main.lang
fn verify(flag: bool) -> void {
    proof_assert(flag);
}

fn main() -> void { verify(true); }
```

Run these commands in order. The first previews the template. The
second creates `main.lean`. The third checks the result.

```sh
some-lang proof show main.lang
some-lang proof init main.lang
some-lang check main.lang
```

The generated file contains one theorem.

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- main.lang:2:5
-- proof_assert(flag)
-- fn verify(flag: bool) -> void
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt verify verify.body 0
theorem verify.assertion0_proof : verify.assertion0 := by
  some_auto
```

```output
```

`main` calls `verify` only with `true`, so the proof succeeds. Add
`verify(false);` to `main` and run `some-lang check main.lang` again.
The new visit fails. Move the second call into `if (false) { ... }`
and the proof succeeds again. Adding an atomic operation after the
assertion leaves the choice of entry unchanged.

The [template generator](../../../lean/SomeLang/Host/Templates.lean)
uses the declarations that the Lean frontend installs for verification.
Each theorem starts with `by some_auto`. Source comments record the
expression, concrete signature, entry and goal.
The [scalar proof](../../../lean/Tests/assertions/scalar.lean) uses the
generated tactic unchanged. The [loop proof](../../../lean/Tests/assertions/loop.lean)
uses an induction theorem for the independent entry.

The template is ordinary Lean source. Keep the file under version control.
Use `some-lang proof list main.lang` to inspect declarations and
`some-lang proof add main.lang` to append missing theorems and
[foreign function shadows](#external-calls). Both commands
use the Lean environment to resolve names. An existing theorem keeps its
body even if the tactic fails. Review numbered sites after inserting or
reordering assertions. Both commands also flag old generated comments
that refer to all function inputs. To retain that guarantee, add the
[explicit function proof](#152-select-an-entry) below.
The compiler checks each theorem against the current MIR.

For [project entries](../../../docs/cli.md#select-proofs-for-an-entry), select the
same manifest and entry for generation and verification. The template
commands process loaded modules in the entry package, including sibling
modules imported by a source file. The `list` command marks required
and skipped files. Add a dependency key to `check_dependencies` to check
the dependency in this program. The compiler can still load
[published theorems](../../../docs/lean-mir.md#publish-library-theorems)
and FFI shadows from packages outside this list.
A library can declare its own CLI to check its assertions. For a
library with only local sites or [explicit contracts](#156-function-contracts-and-proof-reuse),
run `some-lang check lib.lean` directly.

Each example below is a separate pair of files. Run the following commands
in the directory that holds the pair.

```sh
some-lang check main.lang
some-lang run --interpreter lean main.lang
```

Both interpreters and LLVM apply the same proof policy.
The line `some_lang assertions` also exposes the generated declarations to
the [Lean language server](../../../lean/README.md#lean-in-vs-code).
Omitting that line does not remove a compiler obligation.

## 15.2 Select an entry

### State a property in some-lang

An assertion checks each visit. A reach marker requires a visit. Both
expressions have type `void`. Use the prefix to choose where execution starts.

| Start | Check each visit | Require a visit on every fair execution |
| --- | --- | --- |
| Selected executable | `proof_assert(expr)` | `proof_reach()` |
| Enclosing function | `local_assert(expr)` | `local_reach()` |

The function below states a property for every byte below 255. The program
never calls `check_successor`. The compiler still generates its obligations.

```some-lang main.lang
fn successor(x: u8) -> u8 { x + 1 }

fn check_successor(x: u8) -> void
    requires(x < 255)
{
    let y = successor(x);
    local_assert(y > x);
    local_reach();
}

fn main() -> void {
    let y = successor(41);
    proof_assert(y == 42);
    proof_reach();
}
```

```lean main.lean
import SomeLang

some_lang assertions
open SomeLang SomeLang.Proof

theorem main.assertion0_proof : main.assertion0 := by some_auto
theorem main.reach1_proof : main.reach1 := by some_auto

theorem check_successor.independent.requires0_proof : check_successor.independent.requires0 := by
  some_auto
theorem check_successor.independent.assertion1_proof : check_successor.independent.assertion1 := by
  some_auto
theorem check_successor.independent.reach2_proof : check_successor.independent.reach2 := by
  some_auto
```

```output
```

Consider replacing `successor(x)` with a call that never returns. The assertion
after the call has no visit on that path. The reach proof fails because
execution never reaches the marker. Writing `local_assert(successor(x) > x)`
also requires the call to finish, since the call runs inside the assertion.

Only the initial invocation of `check_successor` can reject 255. A caller of
`check_successor`, including a recursive call, must establish `x < 255`.
Preconditions run once in source order. Each condition that starts must
produce a Boolean. A false result stops the function before the next
condition. An abort or an infinite loop in the condition fails its proof.
The body observes the effects of the checks that passed.

The independent entry starts with a single task. References receive fresh
backing storage. Construct shared storage, live handles or additional tasks
inside an ordinary function to describe a specific environment. The
[partition example](../../../examples/shards.lang) uses a worker index as
a parameter to check every batch. Its [proof](../../../examples/shards.lean)
combines scalar input proofs with a handwritten division lemma.

### Select a function explicitly in Lean

The following example proves two different statements about one site.
The first theorem checks calls from `main`. The second selects `advance`
as the entry and introduces both integer parameters.

```some-lang main.lang
fn advance(lo: i64, hi: i64) -> void {
    if (lo < hi) { proof_assert(lo + 1 <= hi); }
}

fn main() -> void { advance(1, 7); }
```

```lean main.lean
import SomeLang

some_lang assertions
open SomeLang SomeLang.Proof

theorem advance.assertion0_proof : advance.assertion0 := by
  some_auto

some_lang allInputs function "advance"

theorem advance_all : Runtime.AssertionHolds allInputs 0 := by
  some_auto
```

```output
```

The explicit binding captures the specified function and its callees.
`Runtime.AssertionHolds allInputs 0` means
`Runtime.AssertionHoldsAt allInputs allInputs.entry 0`. The
[scalar input rule](../../../lean/SomeLang/Proof/Assertion/Inputs.lean)
checks that the arguments have the declared types and valid layouts.
It covers every legal integer or Boolean argument. Here, `lo < hi` and
the upper bound on `hi` imply that `lo + 1` fits in `i64`.

Change the condition to `lo <= hi`. The call from `main` still succeeds.
The second theorem now fails at equal arguments. At the largest signed
integer, the addition itself overflows. The compiler requires the first
theorem for the assertion. The second theorem is an extra specification
that you can retain in the same file.

An independent entry cannot invent an owner for an existing task,
generator, atomic object or foreign handle. Use the actual caller to
construct these resources. For external choices, state
`Runtime.AssertionHoldsWith` with the required bindings.

## 15.3 Choose a proof method

### Automatic proof search

Start with `some_auto`. The [tactic](../../../lean/SomeLang/Proof/Assertion.lean)
uses the goal to choose a rule.

| Goal | Action |
| --- | --- |
| Program assertion | Try matching theorems. Use checked slices and call summaries. Search the original paths if necessary. |
| `Returns`, `Aborts`, `Safe` or `Total` | Try entry theorems. Use `mir_vcg` to check a bounded runtime execution. |
| Other Lean proposition | Try arithmetic, equality and local hypotheses. Use additional checked proof search if needed. |

The [search procedure](../../../lean/SomeLang/Proof/Tactic/Reduction.lean)
can use `omega`, `grind`, `decide +kernel`, `simp_all`,
`solve_by_elim` and Crush. Crush requires the Z3 executable on `PATH`
for its default solver. The tactic forces proof reconstruction.
The [automation tests](../../../lean/Tests/Automation.lean) check that
a user option cannot turn a solver answer into a trusted axiom.

Use `mir_assert` to follow individual runtime steps without slices or
registered call rules. Use `mir_vcg` for a standalone result.
These tactics can expose obligations for a handwritten proof.
Use `set_option trace.some_auto true in` before a theorem to inspect
the choices that `some_auto` makes.

### Backward slicing

The [slice rules](../../../lean/SomeLang/Proof/Assertion/Slice.lean) reduce
the work needed to prove one assertion. They leave the executable program
unchanged. Use `mir_slice` to try only the built-in rules and a bounded
scan without case splits. Use `mir_slice fuel 64` to set the step limit.

For example, a program can divide an integer by an unknown external reply,
discard the quotient and check an independent local. Division by zero
ends the path before the visit. Every continuing path must still satisfy
the assertion. The [slice tests](../../../lean/Tests/Slice.lean) check
this case. They also check that reading the quotient or moving the
division inside the assertion changes the obligation.

The tactic uses a backward pass over local variables to propose unused
results. It must prove the continuation for every replacement value.
An alias or a later external call can still expose a value. If the proof
needs a precise result, `some_auto` retries with the original operations.
The tactic can also finish a path when a control-flow invariant excludes
all later visits. Neither rule can discard a pending evaluation.

### Symbolic branches

The runtime checks arithmetic and storage operations during execution.
The tactic keeps symbolic values when it cannot choose a branch.
It can exclude a branch by proving its condition inconsistent with
the path hypotheses. It must establish every remaining branch.

For example, `x + 1` on an `i64` requires the bound
`x < 9223372036854775807`. A guard can supply this fact. Without that
guard, a contract can classify both normal return and overflow.
The [arithmetic examples](../../../lean/Examples/Arithmetic.lean)
cover division, shifts, integer conversions and bit casts.

## 15.4 Use a call theorem

The easiest way to use a library theorem is to start with a normal
program assertion. For example, see [sort_by](../../../lean/Tests/assertions/sort_by.lang)
and [stable_sort_by](../../../lean/Tests/assertions/stable_sort_by.lang).
Both proofs give the caller 64 steps. They also check that the resulting
proof terms depend on the selected SDK theorems.

For a concrete SDK body from `/algorithm`, the compiler looks beside
`algorithm.lang` for `Proof/Auto/<function>.lean`. For example,
[the stable sort module](../../../std/algorithm/Proof/Auto/stable_sort_by.lean)
registers a theorem with `@[some_contract "algorithm::stable_sort_by"]`.
The compiler uses the actual SDK source and the concrete call graph.
A source label indexes candidates. A theorem must still justify its
proposed effect on this call. Use `some-lang proof list main.lang`
to see candidate names separately from FFI assumptions.
For a generated template or a final declaration, `deferred` means
the command stopped before the search. Run `some-lang check main.lang`
to check the complete theorem.

Run `some-lang check --std` to prepare the SDK before checking an
application. With the bundled SDK, unchanged generated proofs can
also reuse complete assertion theorems. Use `SOME_PROOF_TRACE=1` to
report hits. See [proof reuse and invalidation](../../../docs/lean-mir.md#precompute-and-reuse-proofs).

### Define a summary

A [summary](../../../lean/SomeLang/Runtime/Assertion/Summary.lean)
has two parts. `check` receives the selected assertion body, the
site number, the callee index and the full current state. It returns
`none` when it cannot handle the call. `post` describes the
relationship between the original state and the result.

```lean
open SomeLang.Runtime SomeLang.Runtime.Assertion

-- The kernel requires this field for every successful check.
example {check : CheckCall} {post : State → State → Prop}
    (h : Summary check post) {body site callee : Nat} {s t : State}
    (ok : check body site callee s = some t) :
    Call body site callee s t ∧ post s t :=
  h.valid ok
```

The [call relation](../../../lean/SomeLang/Runtime/Assertion/Segment.lean)
requires a finite execution. Every legal dispatch must agree on the
next state. The call must reach the first return to its caller's task,
activation and continuation. A step inside the call cannot start or
finish the selected assertion. The continuation preserves every
evaluation that was already pending. A call with a competing runnable
task can fall back to the ordinary schedule search.

To select a theorem explicitly, use `some_auto using [mySummary]`.
Use `some_auto fuel 64 using [mySummary]` to set the caller's budget.
Each successful summary consumes one caller step. A concrete replay
inside the summary has a separate budget. For example, the SDK
[sorting rules](../../../std/algorithm/Proof/Calls.lean) check the
original slice cells before and after a call. They retain the complete
resulting state, including any effects of a closure. The stable rule
checks equal-key order as well as the permutation and ordering.
The default key accepts integer slices. For a different key, see
[stable_key.lean](../../../lean/Tests/assertions/stable_key.lean).
The `accepts` field selects the slice element type. The `value` field
maps an observed element to its ordering key.
The SDK checks the actual sort and comparator. It uses a precomputed
proof for a matching [depth loop](../../../std/algorithm/Proof/DepthLimit.lean)
or [midpoint loop](../../../std/algorithm/Proof/NodePower.lean).
Each loop proof checks the code, live slots, loans and scheduler before
it supplies a new state.

An entry theorem can leave a `Continuation` premise for each possible
return. The tactic resumes the proof at each of those states. If the
theorem already covers all visits, it can leave an `Accepted` premise
for each reachable start. The tactic then [checks each expression](#check-a-single-visit)
without executing the surrounding code again. The
[pair examples](../../../lean/Examples/Contracts/README.md#sorting)
precompute all paths through two specific sort calls and check the
callers separately. Changing the comparator or layout can prevent a
match. A [terminal region](../../../lean/SomeLang/Runtime/Assertion/Region.lean)
can end the search only if no visit is pending and the region proves
that no remaining step can visit the selected site.

The [segment tests](../../../lean/Tests/AssertionSegments.lean)
show how to apply a contract by hand with `Contract.resume`.
They include two calls during a pending evaluation, a changed return
value and a marker inside a callee.

## 15.5 The runtime proposition and schedule search

The [runtime machine](../../../lean/SomeLang/Runtime/Step.lean) embeds the
program in its state. A step can select a runnable task, execute an
instruction or resume a cleanup, then schedule the next task. Allocation,
cell and activation identities remain available across calls and suspension.

An atomic reference illustrates why the entry matters. The caller creates
an atomic with value `true`. The callee exchanges it for `false`. The
assertion observes the old value.

```some-lang main.lang
fn exchange(flag: &Atomic<bool>) -> void {
    proof_assert(atomic_exchange(flag, false));
}

fn main() -> void {
    let flag = atomic(true);
    exchange(&flag);
    if (atomic_load(&flag)) { abort(); }
}
```

```lean main.lean
import SomeLang

some_lang assertions
open SomeLang SomeLang.Proof

-- main.lang:2:5
-- proof_assert(atomic_exchange(flag, false))
-- fn exchange(flag: &Atomic<bool>) -> void
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt exchange exchange.body 0
theorem exchange.assertion0_proof : exchange.assertion0 := by
  change Runtime.AssertionHoldsAt exchange exchange.body 0
  exact Runtime.AssertionHoldsAt.ofScan 128 (by decide +kernel)

example : exchange.assertion0 := by
  mir_assert fuel 128
```

```output
```

In this example, `exchange.entry` identifies `main`. The separate constant
`exchange.body` identifies the callee. An arbitrary caller could supply an
atomic containing `false`. The theorem applies to the captured calling graph.

### Quantifiers and fairness

The [runtime obligation](../../../lean/SomeLang/Runtime/Assertion.lean) is a
structure in `SomeLang.Runtime`. With `Assertion` open, its fields have the
following types.

```lean
structure AssertionHoldsAt (p : Program) (body site : Nat) (world : FFI.World := {}) : Prop where
  present : existsStart p body site = true
  independent : ∀ t ∈ parameterTypes p, Independent p t
  inhabited : ∃ args, Arguments p args
  check : ∀ args, Arguments p args →
    ∃ s, init p args world = .running s ∧ Visits body site s
```

`Arguments` checks the **entry's** declared types, validity and layouts
separately from `init`. The theorem must exhibit an admissible input and
successful installation for every admissible input. In the example,
`main` has no parameters. It supplies the actual reference for `exchange`.

`Visits` quantifies over all finite reachable prefixes and every legal next
choice. When a step observes a start, it records the frame's activation ID.
`MustFinish` requires every legal, fair continuation to reach a matching
check in finitely many steps. The first matching event in the same
activation must be a result with value `true`. A second start cannot
replace that result. This distinguishes simultaneous calls to the same body.

A stop before a visit prevents the visit. A stop after a completed visit
leaves its result unchanged. Every path that continues must satisfy all
later visits. This rule applies to every stop reason.
[`Runtime.ValidStep` and `Runtime.ValidExecution`](../../../lean/SomeLang/Runtime/Safety.lean)
describe runtime safety separately. Neither is a premise of an assertion proof.

`Fair` admits weakly fair schedules and any finite sequence of choices
followed by the default scheduler. A continuously runnable task must
eventually run under weak fairness. A stopped run cannot exclude a finite
failure on fairness grounds. The [cancellation regression](../../../lean/Tests/Assertion.lean)
exhibits a successful default execution and a failing legal interleaving.

### Check a single visit

When an invariant gives a state `s` at a start marker, use `some_auto`
on `Runtime.Assertion.Accepted body site s choice`. The
[evaluation rule](../../../lean/SomeLang/Runtime/Assertion/Evaluation.lean)
executes the expression in the selected task. It stops at the first
matching result and leaves the equality `value = true`. The bound in
`some_auto fuel n` counts the instructions after the start marker,
including the result check. The rule requires a single runnable task
after the start. Use `EvaluatesTo.ofStep` to cover multiple choices.

A proof of `Accepted` covers one dispatch. A proof of `Visits` must
cover every reachable dispatch, including later iterations.

`AssertionHoldsAt.atRun` gives `Accepted` at any state reached on the
default schedule. The [pair counterexample](../../../lean/Examples/Contracts/Algorithm/CheckPair.lean)
uses `accepted_iff_value` to refute an assertion at such a state.

### Reason backward from a visit

[`Runtime.Assertion.Backward.assertion_iff`](../../../lean/SomeLang/Runtime/Assertion/Backward.lean)
gives an equivalent proof rule for `AssertionHoldsAt`. Use the same
entry conditions and one invariant for the states after initialization.
For each legal choice, prove both obligations.

1. Preserve the invariant on every running successor. The weakest
   liberal precondition (`wlp`) permits a stopped path.
2. At a start, prove that the step has a running successor. The weakest
   precondition (`wp`) also requires a finite derivation of `Finish`
   for each legal, fair continuation. The first matching event in the
   same activation must return `true`.

The [loop test](../../../lean/Tests/Backward.lean) proves that a silent
loop satisfies the first obligation and cannot finish a pending visit.

### External calls

For a program that calls C, the compiler generates
`Runtime.AssertionHoldsWith p body site bindings`. It quantifies over
an oracle that supplies fresh choices at each external interaction.
The assertion still starts from the same executable entry.

An external function's `model` describes effects for ownership analysis.
The default Lean semantics allow arbitrary results of the declared type,
changes within writable buffers, callbacks, waiting and stopping.

For an external function in `device.lang`, the compiler automatically loads
the neighboring `device.ffi.lean`. Use `some-lang proof init device.lang`
to create this file or `some-lang proof add device.lang` to append new
shadows. A module with external declarations and no assertions needs
no `main` for these commands. The generated `SomeFFI.foo.shadow` for a function
named `foo` has a `SomeLang.FFI.Shadow` type derived from its signature.
The initial value `.unknown` preserves the default behavior.

Check a shadow file directly with `some-lang check device.ffi.lean`.
The [SDK's descriptor shadows](../../../std/runtime/task_abi.ffi.lean)
show how to relate a returned count to a prefix of a writable slice.
To supply a replacement for all assertions in a program, put the
replacement in `main.ffi.lean` beside the selected entry `main.lang`.
To override an imported specification for one proof file, put
`some_lang refine "interval_ms" using millis` before `some_lang assertions`.
Run `some-lang proof list main.lang` to inspect the selected assumptions
and candidate call theorems. A shadow is a trusted assumption. An invalid
response stops the modeled path. A stop during evaluation fails the
assertion. A shadow that always stops before a site can make the
assertion hold vacuously.
See [FFI proofs](../../../docs/lean-ffi.md) for the scope and trust
requirements of each shadow.

### What the fuel bounds

`mir_assert fuel 128` uses `AssertionHoldsAt.ofScanWith` with no
call summaries. The explicit `ofScan` proof above uses the same rule.
Both establish the following equality in the kernel.

```lean
Runtime.Assertion.inspect exchange exchange.body 0 128 = none
```

The checker starts a parameterless entry and explores the possible next
steps. It checks the default choice once and the other ready tasks by ID.
It tracks pending activations. For `ofScan`, every explored path must
stop within the bound with no pending activation. A successful scan
does not establish normal return or the correctness of a shadow.
The default bound is 256 steps per path. For a goal that quantifies
over external oracles, the default is 1,536 steps per path.

If the scan runs out of steps, `mir_assert` can try a
[cycle proof](../../../lean/SomeLang/Runtime/Assertion/Cycle.lean).
This rule checks a finite path from the entry and a nonempty cycle.
Only one task can run at each step. The complete machine state must
repeat, including the heap, task state and external world. A repeated
instruction address alone is insufficient. No evaluation may remain
pending at either end of the cycle. These conditions can establish
every visit in a loop that runs forever.

Neither rule places a step bound on the proposition. A failed search
need not refute it. For other unbounded executions, use
`Runtime.Assertion.Visits.ofInvariant` to prove
initialization, preservation under each legal step and acceptance at every
reachable start. Use `MustFinish.ofStep` with an induction argument to
prove progress during a visit. `AssertionHoldsAt.noArgs` packages a proof
of `Visits` for a parameterless entry.

The [counter proofs](../../../lean/Examples/Count.lean) use induction
over the remaining iterations. `mir_step` checks one equation between
runtime states or observations. Each hypothesis must determine the
branch taken in that segment. `Runtime.Assertion.approach` records the
pending assertions at the end of a segment. Use `Continuation.ofApproach`
to join the segment to the next iteration. `Runtime.Assertion.ofInputs`
combines the resulting proofs for all legal scalar arguments. Each
argument can require a different number of iterations.

## 15.6 Function contracts and proof reuse

Use `some_lang` to select an entry. State a result for the inputs
you want to cover. In the following example, the first theorem covers
every valid `i64`. The second theorem uses it for a smaller domain.

```some-lang main.lang
fn keep(n: i64) -> i64 { n }
fn main() -> void { if (keep(42) != 42) { abort(); } }
```

```lean main.lean
import SomeLang
open SomeLang SomeLang.Proof

some_lang keep function "keep"

@[some_contract] theorem keep_correct (n : Int) (valid : IntTy.i64.inRange n) :
    Returns keep [.int .i64 n] (.int .i64 n) := by
  mir_vcg

theorem keep_small (n : Int) (lo : 0 ≤ n) (hi : n < 100) :
    Returns keep [.int .i64 n] (.int .i64 n) := by
  have valid : IntTy.i64.inRange n := by simp; omega
  some_auto fuel 0
```

```output
```

The zero budget in `keep_small` prevents an execution proof. The
registered theorem supplies the conclusion. The new proof supplies
its range premise. The [reuse tests](../../../lean/Tests/ProofReuse.lean)
inspect the actual proof dependencies and reject a wrong program or
an unproved premise.

The [result contracts](../../../lean/SomeLang/Proof/Result.lean) use
fresh input storage, the default scheduler and the default foreign world.

| Proposition | Required result |
| --- | --- |
| `Returns p args v updates` | A finite execution returns `v` and the given exclusive updates. |
| `Aborts p args reason` | A finite execution aborts for that reason. |
| `Total p args post` | The entry accepts the arguments and reaches an observable outcome satisfying `post`. |
| `Safe p args post` | The entry accepts the arguments. Every finite execution that stops has an observable outcome satisfying `post`. |

Each exclusive argument contributes a `Slot` in parameter order.
A slot can be dead, vacant or present. An empty argument list and
an empty update list are different claims. See the
[exclusive access examples](../../../lean/Examples/Arrays.lean)
and [vacancy examples](../../../lean/Examples/Vacancy.lean).
A call in a live heap needs a [call theorem](#154-use-a-call-theorem).

## 15.7 Machine and proof API

Use `SomeLang.Runtime` for the execution state. The [observation
API](../../../lean/SomeLang/Runtime/Observe.lean) reads the visible
part of a state without moving the values.

| Operation | Meaning |
| --- | --- |
| `Runtime.init p args world` | Create the entry frame and install the arguments. |
| `Runtime.step s choice` | Select a runnable task and execute one instruction or resume a cleanup. |
| `Runtime.run n status` | Advance at most `n` steps with the default scheduler. |
| `Runtime.execute p args n` | Initialize and run the entry with the default world. |
| `Runtime.State.observeLocal s i` | Read the value of local slot `i` in the active frame. |
| `SomeLang.execute p args n` | Observe the result of `Runtime.execute p args n`. |

A running observation contains a program point. To resume an execution,
keep the runtime status with its storage and task queue. An opaque handle
can require information that a value snapshot cannot represent.
A single default run cannot establish a claim for all legal schedules.

### Verification boundary

The compiler replays new safe declarations in the Lean kernel. It audits
the dependencies of named theorems. The permitted axioms are `propext`,
`Quot.sound` and `Classical.choice`. An additional hypothesis changes the
required theorem type. A proof that depends on `sorry`, a user axiom or
`native_decide` fails the audit.

A theorem applies to the selected Lean program and transition system.
The translation from source to MIR, construction of the graph through the
FFI, agreement between Rust and Lean and LLVM code generation remain outside
that theorem. The [comparison tests](../../../src/lean/compare/tests.rs)
check concrete executions. A proof with a trusted shadow assumes that the
external implementation stays within the specified behavior. To execute
actual external calls, use the Rust interpreter or a native build.

Use `some-lang check main.lang` to reproduce a failure. `P001` indicates
a missing proof file. For `P002`, inspect the Lean error and the first
residual goal. For `P003`, check the compiler's access to proof inputs.
Use `some-lang dump mir main.lang` to inspect the exact start marker,
operand and control flow. The [MIR proof guide](../../../docs/lean-mir.md)
links additional contracts, loop proofs and machine invariants.

[Previous chapter](14-services.md) · [Back to contents](../SKILL.md)
