# 15 Program Proofs with Lean

**The proof of every `proof_assert` starts at the selected executable
entry.** Each time execution reaches the assertion, the expression must
finish with `true` in the invocation that started it. Changing a caller
can add new visits to an existing assertion.

For a property of a function on arbitrary inputs, select the function
explicitly in Lean. This chapter shows both proofs for the same source
code. The proofs assume familiarity with Lean 4, dependent types and
tactic elaboration.

| Task | Lean interface |
| --- | --- |
| Identify the exact goal for an assertion | [Compiler bindings](#151-from-source-to-a-lean-environment) |
| Generate templates for the missing theorems | [Proof files](#generate-a-proof-file) |
| Check all visits from the program entry | [`Runtime.AssertionHoldsAt`](#155-the-runtime-proposition-and-schedule-search) |
| Describe a foreign function | [Lean shadows and external assumptions](../../../docs/lean-ffi.md) |
| Prove an additional assertion for every function input | [`AssertionHolds`, `AssertionAt` and `Assertion.scan`](#152-the-sequential-proposition) |
| Automate the proof for symbolic inputs | [`some_auto` and `mir_assert`](#153-how-mir_assert-constructs-a-proof) |
| Prove initiation and preservation at loop headers | [`Plan` and `AssertionAt.loop`](#154-cutpoints-and-invariants) |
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

After ownership analysis, the [driver](../../../src/driver.rs) calls
[`verify_files`](../../../src/lean/proof.rs) through `lean::verify`.
The verifier groups start markers by source file, MIR body and site.
A site in `path/f.lang` requires `path/f.lean`. If a module has a
companion proof file, the verifier checks that file even when the module
has no sites. The driver constructs the `CheckedProgram` for the execution
backends only after verification succeeds.

The Rust driver embeds Lean. The [bridge](../../../src/lean/capture.rs)
captures a graph of concrete instances from the executable entry. All
assertions in the program use this graph. The [frontend](../../../lean/SomeLang/Host/Frontend.lean)
installs the graph as ordinary Lean definitions. A proof reduces these
definitions without a compiler callback.

For the first assertion in `f`, the compiler provides `f.assertion0 : Prop`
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

For a [proof prefix](../../../docs/lean-ffi.md#review-the-trust-boundary),
the first argument of the proposition becomes `Compiler.Prefix.project f cuts`.
The compiler retains the original body and site numbers.

The graph includes calls in branches that execution might never take.
A site in such a branch still needs a theorem. If no concrete instance
of the body occurs in the graph, the compiler reports `P002`. This also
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
Both the [scalar proof](../../../lean/Tests/assertions/scalar.lean)
and the [loop proof](../../../lean/Tests/assertions/loop.lean) use the
generated tactic unchanged.

The template is ordinary Lean source. Keep the file under version control.
Use `some-lang proof list main.lang` to inspect declarations and
`some-lang proof add main.lang` to append missing theorems and
[foreign function shadows](#external-calls). Both commands
use the Lean environment to resolve names. An existing theorem keeps its
body even if the tactic fails. Review numbered sites after inserting or
reordering assertions. Both commands also flag old generated comments
that refer to all function inputs. To retain that guarantee, add the
[explicit function proof](#152-the-sequential-proposition) below.
The compiler checks each theorem against the current MIR.

For [project entries](../../../docs/cli.md#proof-templates), select the
same manifest and entry for generation and verification. The template
commands process loaded modules in the entry package, including sibling
modules imported by a source file. Dependencies supply their own proofs.
The `list` command includes dependency assertions and their assumptions.
A library that contains assertions needs an executable caller. For a
library with only [explicit contracts](#156-function-contracts-and-proof-reuse),
run `some-lang check lib.lean` directly.

Each example below is a separate pair of files. Run the following commands
in the directory that holds the pair.

```sh
some-lang check main.lang
some-lang run --interpreter lean main.lang
```

The compiler requires the proof with either interpreter and with LLVM.
The line `some_lang assertions` also exposes the generated declarations to
the [Lean language server](../../../lean/README.md#lean-in-vs-code).
Omitting that line does not remove a compiler obligation.

## 15.2 The sequential proposition

The generated theorem covers visits from the executable entry. You can
also prove that a function satisfies the assertion on every admissible
input. Give the function a separate name with
`some_lang guardedAll function "guarded"`. The
[sequential projection](../../../lean/SomeLang/Compiler/Image.lean)
must accept the selected function and its callees to use this proof rule.

In `SomeLang.Proof`, the definition of
[`AssertionHolds`](../../../lean/SomeLang/Proof/Assertion/Trace.lean)
unfolds to the following proposition.

```lean
Assertion.existsStart p site = true ∧
  ∀ args initial, init p p.entry args = .running initial →
    Assertion.Visits p site initial
```

`existsStart` is a structural check. A nonexistent site cannot be proved
by vacuity. An existing site can be unreachable for some or all inputs.
`Visits` requires `Assertion.Accepted p site s` at every state reachable
from `initial`. In a state with a start event, `Accepted` requires a successor
and an inductive witness `Pending p site s.stack.length` at that successor.

- `Pending.hit` requires the matching true check at the original stack depth.
- `Pending.more` takes one running step. It excludes a return below that
  depth and a new start at the same depth. A recursive callee can reach
  its own check without satisfying the caller's obligation.

The inductive witness is finite. An abort, a return from the activation
or divergence during the evaluation cannot discharge the obligation.
An abort before the start or after the check can coexist with this theorem.

### Derive the theorem for all inputs without the tactic

```some-lang main.lang
fn guarded(flag: bool) -> void {
    if (!flag) { return; }
    proof_assert(flag);
}

fn main() -> void {
    guarded(false);
    guarded(true);
}
```

```lean main.lean
import SomeLang

some_lang assertions
open SomeLang SomeLang.Proof

example : guarded.assertion0 =
    Runtime.AssertionHoldsAt guarded guarded.body 0 := rfl

theorem guarded.assertion0_proof : guarded.assertion0 := by
  some_auto

some_lang guardedAll function "guarded"

theorem guarded_all : AssertionHolds guardedAll 0 := by
  refine AssertionHolds.ofInputs ?_ (by cbv)
  intro flag
  change AssertionAt guardedAll 0 [.bool flag]
  cases flag <;> apply AssertionAt.straight
  all_goals repeat' (cbv <;> simp)

theorem guarded_reaches {args : List Value} {s u : State}
    (entry : init guardedAll guardedAll.entry args = .running s)
    (reachable : Reachable guardedAll s u)
    (start : Assertion.event guardedAll 0 u = .start) :
    ∃ k v, 0 < k ∧ run guardedAll k (.running u) = .running v ∧
      v.stack = u.stack ∧ Assertion.event guardedAll 0 v = .passed := by
  have visits := guarded_all.2 args s entry
  exact (visits u reachable).reaches start

example : AssertionHolds guardedAll 0 := by
  some_auto
```

```output
```

The first `rfl` checks the generated proposition. The theorem
`guarded.assertion0_proof` covers the two calls from `main`.
The separate theorem `guarded_all` uses two sufficient rules.

1. [`AssertionHolds.ofInputs`](../../../lean/SomeLang/Proof/Assertion/Inputs.lean)
   proves the structural check by reduction and exposes
   `∀ flag : Bool, AssertionAt guardedAll 0 [.bool flag]`.
2. [`AssertionAt.straight`](../../../lean/SomeLang/Proof/Assertion/Segment.lean)
   reduces each instance to a `Start` goal with a finite scan as its
   continuation. The two concrete scans reduce with `cbv` and `simp`.

The `false` case exits without a visit. The `true` case must reach the
matching check. The theorem `guarded_reaches` extracts an execution fact
from the resulting proof. `Assertion.Accepted.reaches` gives a positive
step count and equality of the complete caller stacks. The last example
asks the tactic to prove the same proposition.

## 15.3 How `mir_assert` constructs a proof

### Automatic proof search

[`some_auto`](../../../lean/SomeLang/Proof/Assertion.lean) tries **`omega`
and `grind` on both sequential MIR path conditions and ordinary Lean
goals**. For a MIR goal, it first selects the tactic that generates the
conditions.

| Original goal | Tactic | What it checks |
| --- | --- | --- |
| Generated program assertion | `mir_assert` | Each reachable visit under the [runtime schedule rules](#155-the-runtime-proposition-and-schedule-search) |
| Explicit sequential assertion | `mir_assert` | Each reachable visit for the selected function inputs |
| `Returns`, `Aborts`, `Safe`, `Total` or `∃ y, P y ∧ Returns ...` | `mir_vcg` | The function contract |
| `Plan.entry` or a single `Plan.transition` | `mir_vcg_phase` | One phase of the proof |

The [solver](../../../lean/SomeLang/Proof/Tactic/Reduction.lean) processes
each verification condition independently. An ordinary Lean proposition
goes directly to the solver. Each row shows the order of attempts.
The solver stops as soon as the goal closes.

| Solver input | Initial tactics | Additional tactics in `some_auto` |
| --- | --- | --- |
| Sequential MIR path, loop or call obligation | `contradiction` → `simp_all` with MIR lemmas → `omega` → `grind` | `decide +kernel` → `simp_all` → `solve_by_elim` → `crush` |
| Input layout or validity check | Input-specific simplification → `omega` | `decide +kernel` → `simp_all` → `solve_by_elim` → `crush` |
| Ordinary Lean proposition | `omega` → `grind` | `decide +kernel` → `simp_all` → `solve_by_elim` → `crush` |

The solver skips `decide +kernel` when the target contains free variables
or metavariables. Runtime assertions use separate proof rules for the
schedule search and repeated states. A failed schedule check never falls
through to `crush`.

#### Which proof state does the next tactic see?

- **Initial tactics pass on their progress.** For example, `omega` sees the
  target and hypotheses that the MIR-specific `simp_all` produced.
- **Each additional tactic must close its goal.** If the second `simp_all`
  leaves a goal open, Lean restores its input before `solve_by_elim` runs.
- **A changed MIR goal gets a second attempt.** If the first pass leaves
  a simplified goal open, `some_auto` restores the target and hypotheses
  from before simplification. It skips both calls to `simp_all`. A
  `simp only` step restores arithmetic and Boolean notation for `omega`
  and `grind`. If both fail, the solver tries `decide +kernel` on closed
  targets, then `solve_by_elim` and `crush` on the original goal.
  If the retry fails, Lean returns the simplified obligations and
  diagnostics from the first pass.

For example, a local `simp` lemma can rewrite `a < b` and `b < c` as
`earlier a b` and `earlier b c`. Restoring the original hypotheses lets
`omega` prove `a < c` by transitivity. See the
[regression tests](../../../lean/Tests/Proof.lean).

On sequential goals, calling `mir_assert`, `mir_vcg` or `mir_vcg_phase` directly
runs the initial tactics and leaves open goals for a handwritten proof.

#### Plans, call contracts and solver settings

Use `some_auto plan with i` for a sequential proof to supply a loop invariant
and name the logical state. A contract or phase can use
`some_auto using [lemma]`. An assertion scan follows calls directly.
Use `mir_assert fuel n` to change the runtime search bound.

[Crush](https://github.com/AD1024/lean-crush) uses the `z3` executable on
`PATH` by default. Install Z3 4.15.4 or later. A solver verdict alone
cannot discharge an obligation.
`some_auto` forces `crush.trust` to `"reconstruct"` and disables native
decision procedures in reconstruction. The compiler replays the result
and audits its axioms. Use `set_option trace.some_auto true` in Lean
to inspect the attempts. Use `set_option trace.crush.result true`
to inspect solver results.

### How a sequential assertion reaches Crush

In the following example, `square.assertion0_proof` checks the call with
`x = 1`. The explicit theorem `square_all` checks every byte. Its scan
produces two obligations on the path where `0 < x ∧ x < 16`. The
multiplication must fit in `u8`, and its result must be positive.

```some-lang main.lang
fn square(x: u8) -> void {
    if (0 < x && x < 16) { proof_assert(x * x > 0); }
}

fn main() -> void { square(1); }
```

```lean main.lean
import SomeLang

some_lang assertions
open SomeLang SomeLang.Proof

theorem square.assertion0_proof : square.assertion0 := by
  some_auto

some_lang squareAll function "square"

theorem square_all : AssertionHolds squareAll 0 := by
  some_auto
```

```output
```

The scan checks each failure path by proving `False` from the path
hypotheses. The MIR simplifier, `omega` and `grind` leave both goals open.
The target `False` is closed, so `decide +kernel` runs. It cannot use the
hypotheses. After `simp_all` and `solve_by_elim` also fail, the solver
supplies Crush with `Int.mul_pos` and
`productBounds`. For positive factors below `m` and `n`, the latter
lemma bounds their product by `(m - 1) * (n - 1)`. Here both limits
are 16, so `0 < x * x ∧ x * x ≤ 225` proves both obligations.
Replacing 16 with 17 admits the input 16. Its square exceeds 255, so
`square_all` fails at the multiplication. The generated proof still
succeeds with the original call. Change `main` to call `square(16)` to
make the generated proof fail too.

### Assertion rules

[`mir_assert`](../../../lean/SomeLang/Proof/Assertion.lean) is a Lean tactic
elaborator. It dispatches on the target after unfolding a generated
proposition. The sequential and runtime cases use different soundness
theorems.

| Goal | Rule selected by the tactic | Remaining proof obligation |
| --- | --- | --- |
| `AssertionHolds p site` | `AssertionHolds.ofInputs` | One `AssertionAt` per admissible input, with the site-presence check discharged by reduction |
| `AssertionAt p site args` without cuts | `AssertionAt.straight` | A scan from the entry with no cuts |
| `AssertionAt p site args` with a closed suffix | `AssertionAt.pruned` | A proof of closure and a scan up to the region boundary |
| `AssertionAt p site args` with an inferred or explicit plan | `AssertionAt.loop plan` | An entry scan and a preservation scan for every invariant state |
| `Runtime.AssertionHoldsAt p body site` | `Runtime.AssertionHoldsAt.ofScan` or `Runtime.Assertion.ofCycle` | A successful schedule scan or a proof that a complete state repeats |
| `Runtime.AssertionHoldsWith p body site bindings` | [`External.allOracles`](../../../lean/SomeLang/Proof/Assertion/External.lean) and `Runtime.AssertionHoldsAt.ofScan` | Rule out a counterexample across all allowed sequences of external choices |

You can prove the generated target
with any Lean proof term that satisfies the compiler's [audit](../../../lean/SomeLang/Audit.lean).

### Symbolic inputs and checked arithmetic

```some-lang main.lang
fn record_one(count: u8) -> u8 {
    if (count == 255) { return count; }
    proof_assert(count + 1 > count);
    count + 1
}

fn main() -> void {
    if (record_one(41) != 42) { abort(); }
}
```

```lean main.lean
import SomeLang

some_lang assertions
open SomeLang SomeLang.Proof

theorem record_one.assertion0_proof : record_one.assertion0 := by
  some_auto

some_lang recordAll function "record_one"

theorem record_all : AssertionHolds recordAll 0 := by
  refine AssertionHolds.ofInputs ?_ (by cbv)
  intro n hn
  change AssertionAt recordAll 0 [.int .u8 n]
  mir_assert
```

```output
```

The input rule for `record_all` [folds over the parameter types](../../../lean/SomeLang/Proof/Assertion/Inputs.lean).
It introduces an `Int` and a range hypothesis for an integer, a `Nat` and a
bit-width bound for a float, and a `Bool` for a Boolean. Shared and exclusive
references use `.frozen` and `.unique`. Byte slices use `List UInt8`.
[`Fields.exists_bytes`](../../../lean/SomeLang/Bytes.lean) derives this
representation from validity and layout. The read rule for `Fields.bytes`
checks the index bound before it returns `byteAt xs i`. Other slices expose
`Fields`, validity and layout hypotheses. These facts follow from successful
entry, including the installation of backing slots for exclusive arguments.

The slice input rule gives no bound on the length. The MIR `len` instruction
checks conversion to `usize`. A successful `len` before the start marker
establishes that the length fits. A `len` inside the assertion must also
prove that the conversion succeeds.

Here `hn : IntTy.u8.inRange n` unfolds to `0 ≤ n ∧ n ≤ 255`. After the
`change`, the straight-line rule reduces the goal to

```lean
Start recordAll [.int .u8 n]
  (Assertion.scan recordAll 0 [] (fun _ => False)
    (Assertion.allowance recordAll) none)
```

`Start p args K` matches on `init p p.entry args`. A running state `s`
requires `K s`. A failed initialization requires `False`. This sufficient
rule therefore also proves that the supplied arguments install successfully.

The [scan](../../../lean/SomeLang/Proof/Assertion/Segment.lean) computes a
proposition from the same `step` function as the sequential interpreter.
Its cursor is an optional caller depth. A start records a pending check.
A matching true check clears it. Tracking fails on an unsupported reentry.
A stopped path with a pending check produces a false verification condition
at the MIR point. A stopped path with no pending check contributes `True`.

The [entry and segment tactics](../../../lean/SomeLang/Proof/Tactic.lean)
construct proofs of these conditions.

1. `verifyEntry` applies `Start.intro` and `Machine.enter_eq` for symbolic
   inputs. It separates input validity and layout obligations from execution.
2. `verifySegment` uses Lean's proof-producing call-by-value evaluator.
   [Reduction rules](../../../lean/SomeLang/Proof/Tactic/Reduction.lean)
   keep symbolic arithmetic visible. A branch with an unknown condition
   yields two paths with complementary hypotheses.
3. For each path condition, `mir_assert` tries `contradiction`, `simp_all`
   with MIR-specific lemmas, `omega` and `grind`. The direct call above
   leaves any unsolved conditions as Lean goals. With `some_auto`, those
   conditions continue to the [additional tactics](#automatic-proof-search).

On the path `n = 255`, execution returns before the start. On the other
path, the arithmetic content of the verification conditions is

```lean
∀ n : Int, 0 ≤ n ∧ n ≤ 255 → n ≠ 255 →
  (0 ≤ n + 1 ∧ n + 1 ≤ 255) ∧ n + 1 > n
```

The first conjunct excludes overflow during evaluation. The second gives
the Boolean result. Remove the guard and `n = 255` makes the first conjunct
false in `record_all`. The compiler reports `P002` and tags the residual goal with
`Fault.abort AbortReason.arithmeticOverflow`. The context below uses a
shorter name for the generated branch hypothesis.

```text
n : Int
hn : 0 ≤ n ∧ n ≤ 255
overflow : 0 ≤ n + 1 → 255 < n + 1
⊢ False
```

At `n = 255` both hypotheses hold. No sound arithmetic tactic can close
this branch. Compare this with a missing invariant, where the goal can
be true for all reachable states yet false for some abstract cut states.

Moving the addition to a preceding `let` changes the specification.
An overflow in that `let` would stop execution before the start marker.
Use a total function contract to exclude failures on the entire path.

The scan's allowance is a computed block bound times the maximum block
width, including the terminator. Exhaustion yields `Exhausted`, defined as
`False`. The allowance occurs only in the proof rule. It does not appear
in `AssertionHolds`. The sequential tactic follows calls on the interpreter
stack. Its single pending depth cannot track overlapping recursive
evaluations of the same site. Prove those cases from `Visits` and `Pending`
directly. Callee contract lists belong to `mir_vcg`.

## 15.4 Cutpoints and invariants

The rules in this section apply to an explicitly selected sequential
function. A generated program assertion uses the [runtime rules](#155-the-runtime-proposition-and-schedule-search).

A [`Plan α`](../../../lean/SomeLang/Proof/Plan.lean) contains a list of
cut blocks, a reconstruction function, an invariant, a rank and a validity
check. The logical parameter `x : α` need not represent the entire frame.
For an actual state `s`, `plan.holds p x s` expands to

```lean
s = plan.rebuild p x s ∧ plan.check p x ∧ plan.invariant x
```

The first conjunct checks equality with the actual successor. The second
checks the proposed bindings. For `Plan.named`, the slots must be distinct,
have the declared types and correspond to parameters or source bindings.

### Automatic cuts

Without an explicit plan, the tactic uses the compiler's loop headers.
It can stop at a [closed region](../../../lean/SomeLang/Proof/Assertion/Region.lean)
of entry blocks. Each successor must stay in the region. The region must
contain no calls and no markers for the selected site. The scan can stop
at the boundary only if no evaluation is pending. This rule covers a
loop after the last possible visit, even if the loop diverges.

For a single header, the [counter analysis](../../../lean/SomeLang/Proof/Assertion/Counter.lean)
traces constants and copies back to inputs or initial bindings. It tries
`Plan.range` for an integer range and `Plan.loop` for a counter compared
with a limit. For `i < n` with initial value `s`, the first candidate is
`ty.inRange i ∧ s ≤ i ∧ i ≤ max s n`. The second drops the upper bound
when the stride can overshoot the limit. Decreasing counters use the
symmetric bounds. With no counter candidate, the tactic can try a fixed
state that retains the inputs.

Every candidate must prove entry, reconstruction, preservation and the
assertion itself. A failed attempt restores the goal and the tactic falls
back to the scan without cuts. An explicit plan bypasses this search.

### An explicit plan for two theorems

The generated `by some_auto` checks the calls from `main`. A separate
binding named `countAll` lets the proof use a single loop plan for two
statements about all inputs.

```some-lang main.lang
fn count(n: i64) -> i64 {
    let @i = 0;
    while (i < n) {
        proof_assert(0 <= i && i < n);
        i += 1;
    }
    i
}

fn main() -> void {
    if (count(-1) != 0 || count(4) != 4) { abort(); }
}
```

```lean main.lean
import SomeLang

some_lang assertions
open SomeLang SomeLang.Proof

theorem count.assertion0_proof : count.assertion0 := by
  some_auto

some_lang countAll function "count"

def counterPlan (n : Int) : Plan Int :=
  Plan.named countAll.loop0
    (fun i => [(countAll.locals.n, .int .i64 n), (countAll.locals.i, .int .i64 i)])
    (fun i => 0 ≤ i ∧ i ≤ max n 0)
    (fun i => (max n 0 - i).toNat)

theorem count_all : AssertionHolds countAll 0 := by
  refine AssertionHolds.ofInputs ?_ (by cbv)
  intro n hn
  mir_assert (counterPlan n) with i

theorem count_returns (n : Int) (hn : IntTy.i64.inRange n) :
    Returns countAll [.int .i64 n] (.int .i64 (max n 0)) := by
  mir_vcg (counterPlan n)
```

```output
```

For a fixed program `p`, site `j` and plan, abbreviate the following predicate
on states as `K`.

```lean
Assertion.scan p j plan.blocks (fun t => ∃ x, plan.holds p x t)
  (Assertion.allowance p) none
```

`AssertionAt.loop plan` produces two obligations.

- **Entry** requires `Start p args K`.
- **Preservation** requires
  `∀ x old, plan.invariant x → K (plan.rebuild p x old)`.

A scan takes a real step before testing the next cut. A cut applies at
operation zero of an entry-body block with an empty caller stack. A scan
cannot stop at a cut with a pending assertion. The obligation at a
successful cut includes an existential witness for the next logical state.

Here the first witness is 0. A back edge needs a witness `i + 1`. The
condition `i < n` and the input bound imply that this increment fits in
`i64`. The invariant admits negative limits at entry and `i = n` at exit.
The `with i` clause names the logical parameter in residual goals.

The theorems `count_all` and `count_returns` use the same plan.
The assertion rule ignores the rank.
It covers every visit even if the surrounding loop runs forever.
For `count_returns`, the total correctness rule
`Plan.total` additionally requires a strict rank decrease on each transition
to a new cut. The rank above measures remaining increments.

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
true check in finitely many steps, with no intervening start in that
activation. This distinguishes simultaneous calls to the same body.

`Fair` admits weakly fair schedules and any finite sequence of choices
followed by the default scheduler. A continuously runnable task must
eventually run under weak fairness. A stopped run cannot exclude a finite
failure on fairness grounds. The [cancellation regression](../../../lean/Tests/Assertion.lean)
exhibits a successful default execution and a failing legal interleaving.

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
and any calls that end the proof prefix. An invalid response from a
shadow during the scan fails verification even before the first visit.
See [FFI proofs](../../../docs/lean-ffi.md) for the scope and trust
requirements of each shadow.

### What the fuel bounds

On the runtime goal, `mir_assert fuel 128` applies the same
`AssertionHoldsAt.ofScan` theorem as the explicit proof above. The proof
term `by decide +kernel` establishes

```lean
Runtime.Assertion.inspect exchange exchange.body 0 128 = none
```

The checker starts a parameterless entry and explores the possible next
steps. It checks the default choice once and the other ready tasks by ID.
It tracks pending activations. For `ofScan`, every explored path must
stop within the bound with no pending activation and no foreign contract
error. A stop outside an assertion does not establish normal return.
The default bound is 256 steps per path.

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

## 15.6 Function contracts and proof reuse

For a sequential function, use [`some_lang`](../../../lean/SomeLang/Compiler.lean)
to introduce a program independently of any assertion site. The compiler
resolves the selector and supplies the checked MIR. An unqualified selector
starts in the companion source module. A `from` clause selects a separate
source or project entry relative to the proof file.

```lean
some_lang count from "count.lang" function "count"
some_lang digit from "programs/some.toml" entry "all-bytes" function "ascii::is_digit"
```

A sequential binding also exposes names for unambiguous slots, headers,
callees and layouts. Examples include `count.locals.n`, `count.loop0`,
`countTwice.functions.count` and `read.resultLayout`. Use `#print` to
inspect a declaration. See the [selector tests](../../../lean/Tests/Compiler.lean).

The [contract API](../../../lean/SomeLang/Proof/Contract.lean) uses
`Start p args` to require successful initialization. Its continuations
quantify over executions of the sequential runner.

| Proposition | Required evidence after initialization at state `s` |
| --- | --- |
| `Safe p args post` | `∀ k o, run p k (.running s) = .stopped o → post o` |
| `Total p args post` | `∃ k o, run p k (.running s) = .stopped o ∧ post o` |
| `Returns p args v updates` | `Total` with outcome `.returned v updates`. Exclusive writebacks appear in parameter order. The default is `[]`. |
| `Aborts p args reason` | `Total` with outcome `.failed pc (.abort reason)` for some `pc`. An interpreter fault cannot satisfy this contract. |

`Safe` permits divergence. A postcondition must explicitly rule out faults
if the specification requires their absence. Determinism gives
`Total.safe`. Given a concrete stopped execution, use `Safe.result` to
obtain the postcondition. Use `Returns.execute` to extract a fuel witness.

### Compose two verified calls

```some-lang main.lang
import /ascii as ascii;

fn channel(code: u8) -> u8 {
    ascii::lower(ascii::upper(code))
}

fn main() -> void {
    if (channel(65) != 97 || channel(49) != 49) { abort(); }
}
```

```lean main.lean
import Examples.Contracts.Ascii.Scalar

open SomeLang SomeLang.Proof SomeLang.Examples.Contracts.Ascii

-- main.lang:3:1
-- fn channel(code: u8) -> u8
some_lang channel function "channel"

theorem channel_correct (x : Int) (hx : IntTy.u8.inRange x) :
    Returns channel [.int .u8 x] (.int .u8 (toLower x)) := by
  some_auto using [upper_correct, lower_correct]
```

```output
```

The [ASCII example contracts](../../../lean/Examples/Contracts/Ascii/Scalar.lean) quantify over
the caller's layout table. `some_auto using` delegates to `mir_vcg`,
which instantiates the selected
theorems, checks their premises and resumes the caller with the result
and exclusive updates. The second call must receive the first call's
actual output. The final goal equates the composed result to `toLower x`.

An independently compiled program can assign different indices to the
same bodies. The [transport rules](../../../lean/SomeLang/Proof/Transport.lean)
require a `Renaming` witness for the relevant layout table and bodies.
`Returns.reuse` and `Aborts.reuse` infer the call order and try to discharge
that witness by reduction. Use `.restrict` to select a reachable subprogram
before transport. See [proof reuse](../../../lean/Tests/ProofReuse.lean)
and the [example contract index](../../../lean/Examples/Contracts/README.md).
The Lean import selects the example. Importing `/ascii` in some-lang
alone does not load or check these example proofs.

This example contains no `proof_assert`. Its adjacent proof file is still
part of the compilation. A failed contract prevents execution and emission.

## 15.7 Machine and proof API

Import `SomeLang` for the complete interface. The table lists smaller
modules when you want a more specific dependency. The first five rows
use the sequential representation. Qualify names with `SomeLang.Runtime`
when working with the concrete store and scheduler.

| Module | Main API | Purpose |
| --- | --- | --- |
| [`SomeLang.Mir`](../../../lean/SomeLang/Mir.lean) | `Program`, `Body`, `Block`, `Op`, `Term`, `Value` | Inspect finalized declarations, operands and values. |
| [`SomeLang.Machine.State`](../../../lean/SomeLang/Machine/State.lean) | `State`, `Frame`, `Caller`, `Slot`, `Status`, `Outcome` | Inspect the active frame and suspended callers. Distinguish dead, vacant and initialized slots. |
| [`SomeLang.Machine`](../../../lean/SomeLang/Machine.lean) | `init p body args`, `step p s`, `run p k status`, `execute p args k` | Install arguments, execute one instruction or resume a bounded run. |
| [`SomeLang.Machine`](../../../lean/SomeLang/Machine.lean) | `run_add`, `run_stable`, `run_unique`, `reachable_iff`, `finishes_iff` | Compose allowances, prove uniqueness of a stop and relate traces to finite runs. |
| [`SomeLang.Proof`](../../../lean/SomeLang/Proof.lean) | `Start.intro`, `Start.map`, `AssertionAt.loop`, `Plan.safe`, `Plan.total`, `Plan.phases` | Build proofs from explicit entry, preservation and termination lemmas. |
| [`SomeLang.Runtime`](../../../lean/SomeLang/Runtime/Step.lean) | `init p args world`, `step s choice`, `run k status`, `execute p args k` | Retain the heap, task queue, frames and external world. `none` selects the default step. |
| [`SomeLang.Runtime.Assertion`](../../../lean/SomeLang/Runtime/Assertion.lean) | `AssertionHoldsAt`, `AssertionHoldsWith`, `Assertion.Visits`, `Assertion.MustFinish`, `Assertion.inspect` | State the program property and check a finite family of schedules. |
| [`SomeLang.FFI`](../../../lean/SomeLang/FFI/Basic.lean) | `Shadow`, `Input`, `Sample`, `Action`, `Oracle` | Specify the permitted responses, callback requests, writes and progress of external functions. |
| [`SomeLang.Audit`](../../../lean/SomeLang/Audit.lean) | `#check_mir_proof name : spec` | Check a named contract against a separately stated type and inspect transitive axioms. |

The [manual proof](../../../lean/Examples/Manual.lean) builds a `Returns`
witness with `Start.intro` and a specific step count. For a larger proof,
[heap sort](../../../lean/Examples/Contracts/Algorithm/Sort/Heap.lean) separates several
cutpoint transitions and composes them with `Plan.phases`.

### Verification boundary

The compiler replays new safe declarations in the Lean kernel. It audits
the dependencies of named theorems. The permitted axioms are `propext`,
`Quot.sound` and `Classical.choice`. An additional hypothesis changes the
required theorem type. A proof that depends on `sorry`, a user axiom or
`native_decide` fails the audit.

A theorem applies to the selected Lean program and transition system.
The translation from source to MIR, construction of the graph through the
FFI, agreement between the machines and LLVM code generation remain outside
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
