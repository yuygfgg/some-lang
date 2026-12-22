# Program proofs over MIR with Lean

For every required `proof_assert(expr)`, the proof starts at the **selected
executable entry**. Each time the program reaches the site, `expr` must
finish with `true` in the same invocation. This rule applies to ordinary
functions, generic instances, closures and tasks.

The compiler generates a Lean proposition from the finalized MIR and
checks the proof before running either interpreter or emitting LLVM code.
Standalone sources require these proofs. In a project, select the
[entries and packages to check](cli.md#select-proofs-for-an-entry).
Skipping a dependency's proof obligations leaves its instructions,
including its runtime assertions, in the caller's MIR.
Use [independent entries](#independent-entries) to state properties in
some-lang for inputs the executable never supplies. A [function contract](#prove-a-separate-function-contract)
can also specify return values and heap updates directly in Lean.

For the Lean API and proof rules, read [Chapter 15](../skills/some-lang/references/15-proofs.md).
For setup, see the [toolchain](cli.md#toolchain), [quick start](../lean/README.md#quick-start)
and [Lean in VS Code](../lean/README.md#lean-in-vs-code).
Use trusted sources. A Lean file can run commands on the build machine.

## What the tactic proves

The generated theorem starts with `by some_auto`. For the first assertion
in function `f`, use `#print f.assertion0` to inspect the goal.
`f.entry` identifies the executable entry, usually `main`. The separate
constant `f.body` identifies the function that contains the site.

| Goal | Scope |
| --- | --- |
| `Runtime.AssertionHoldsAt f f.body 0` | All reachable visits in the program, including other invocations and legal task schedules |
| `Runtime.AssertionHoldsWith f f.body 0 bindings` | The same visits for every sequence of external choices allowed by the [FFI specifications](lean-ffi.md) |

The second form applies when the graph contains external calls. Both
forms allow a function to return before the site or to diverge after a
successful check. Neither establishes the function's return value.

All bindings use [`Runtime.Program`](../lean/SomeLang/Runtime/IR.lean)
and [`Runtime.step`](../lean/SomeLang/Runtime/Step.lean). The compiler
keeps the entire graph, including calls after the last assertion.
The entry determines which arguments, owners and other tasks can
reach a site.

`some_auto` tries registered theorems before it scans a program.
It uses `mir_vcg` for separate return and abort contracts.
See [automatic proof search](../skills/some-lang/references/15-proofs.md#automatic-proof-search)
for the solver order.

## Independent entries

Each `local_assert` or `local_reach` selects its enclosing function as a
separate entry. The compiler checks the function even if the executable
never calls it. A function can contain both program and local sites.
[Chapter 15](../skills/some-lang/references/15-proofs.md#152-select-an-entry)
includes a complete source and proof pair.

| Source | Initial state | Obligation |
| --- | --- | --- |
| `proof_assert(e)` | Executable entry | At every visit, finish evaluating `e` with `true`. |
| `proof_reach()` | Executable entry | Visit the site in some invocation on each fair execution. |
| `local_assert(e)` | Independent entry | At every visit, finish evaluating `e` with `true`. |
| `local_reach()` | Independent entry | Reach the site in the initial invocation on each admitted fair execution. |

All four goals use the same [machine](../lean/SomeLang/Runtime/Step.lean).
The compiler [captures each root](../src/lean/proof/roots.rs) with its
callees. For `f.independent`, `Runtime.init` starts with one task, fresh
storage and an empty external history. The proof quantifies over every
valid input and every allowed external oracle. The function can create
other tasks. A reach marker in a recursive call cannot discharge the
initial invocation's local reach goal.

Each input reference has its own fresh backing storage. To describe two
views of the same array, construct both views inside the function.
For a live task, generator or foreign handle, construct the owner there
as well. Select an ordinary non-generic function as the independent entry.
A wrapper can instantiate generic code or supply a closure environment.

A local theorem carries its captured program. Applying it to a different
caller requires a proof that transfers the property to that caller.
For example, a worker can always reach a marker in isolation. Another
task can abort the whole program before the worker runs.
The [Lean counterexample](../lean/Tests/AssertionScope.lean) proves both
statements about the same worker.

### Preconditions and progress

A `requires(e)` clause runs once in parameter scope before the body.
The compiler numbers clauses, assertions and reach markers in a body
from zero in source order. An independent root gets a separate
`Runtime.RequireHoldsAt` obligation for each clause. Each evaluation
must produce a Boolean. Only a normal `false` result in the initial
invocation can exclude an input. A fault or a diverging expression
fails that obligation. Later clauses and the body observe the effects
of earlier successful clauses.

A check from the executable requires each visited clause to succeed.
The same rule applies to checked callees of an independent entry,
including recursive calls. A function with only preconditions needs a
caller to generate these obligations. An unsatisfiable precondition can
exclude every input. A local proof does not establish that any input passes.

A [reach theorem](../lean/SomeLang/Runtime/Assertion/Scope.lean) uses
`Runtime.ReachHoldsAt` with `none` for the executable, or `some guards`
for an independent entry. The latter lists the initial precondition sites.
For each legal, fair execution the theorem supplies a finite visit or a
permitted rejection. A return, abort, deadlock or infinite loop before the
marker cannot establish a visit. Reaching a marker once says nothing
about later iterations or subsequent code. Place a marker after a call
to require that the call return. The `With` forms of both predicates
quantify over the selected external bindings.

## Require a proof

Save the program as `main.lang`.

```some-lang
fn successor(value: u8) -> u8 {
    if (value == 255) { return value; }
    proof_assert(value + 1 > value);
    value + 1
}

fn main() -> void {
    if (successor(41) != 42 || successor(255) != 255) { abort(); }
}
```

Run `some-lang proof init main.lang` to create `main.lean`. The compiler
uses the same MIR and names for the template and the verification step.
Without a proof file, `some-lang check main.lang` reports `P001`.

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- main.lang:3:5
-- proof_assert(value + 1 > value)
-- fn successor(value: u8) -> u8
-- Cover all legal schedules from main.
-- Prove Runtime.AssertionHoldsAt successor successor.body 0
theorem successor.assertion0_proof : successor.assertion0 := by
  some_auto
```

Run `some-lang check main.lang` to check the generated proof. The program
exits without output.

```output
```

```sh
some-lang check main.lang
some-lang run --interpreter rust main.lang
some-lang run --interpreter lean main.lang
some-lang build main.lang -o app
```

The last command requires the native backend. The proof covers the two
calls from `main`. For 41, the increment must finish without overflow
and produce a larger byte. For 255, the function returns before the site.
Delete the guard and run `some-lang check main.lang` again. The second
call now overflows inside the assertion. If you also remove the call with
255, the program proof succeeds with the remaining call.

The compiler binds `successor` to the calling program. The first site
has the generated proposition `successor.assertion0`. Its theorem must have the name
`successor.assertion0_proof`. Each function numbers its sites from zero.
An additional premise changes the proposition. The compiler rejects a
missing theorem, a different type, an unfinished proof or an extra axiom.
After adding an assertion, use `some-lang proof add main.lang` to append
its theorem. See [proof templates](cli.md#proof-templates) for project
entries and declaration status.
If Lean already defines a name such as `id`, the compiler places the program
at `id.program` and keeps `id.assertion0` as the proposition.

### Check every function input

Restore the guard. Use `local_assert` to select the independent entry in
source. To keep the program assertion and prove an additional property
of the same site, add this binding and theorem to the Lean file.

```lean
some_lang successorAll function "successor"

theorem successor_all : Runtime.AssertionHolds successorAll 0 := by
  some_auto
```

Now removing the guard breaks `successor_all` even if `main` only calls
`successor(41)`. `Runtime.AssertionHolds successorAll 0` abbreviates
`Runtime.AssertionHoldsAt successorAll successorAll.entry 0`.
The new entry takes a byte. The tactic introduces a symbolic integer
and proves the assertion for every value from 0 to 255. The compiler
checks both theorems. Only the theorem for the executable entry
discharges the source obligation.

For an existing project, run `some-lang proof list` on each executable
entry. Both `list` and `add` warn when old generated comments describe a
proof over all function inputs. Review each site and add a separate
theorem for any guarantee you want to keep. Comments record the template
at the time of generation.

### Meaning of a visit

Each visit to `proof_assert(expr)` starts an obligation. The evaluation must
reach the matching check with value `true` in the same invocation. An abort,
an early return or an infinite loop during evaluation fails the obligation.
A recursive call cannot satisfy an outer invocation's check. Code can exit
or diverge before it reaches the site.

Only a start at the selected site creates an obligation. A stop before
the start prevents that visit. A stop after a successful check cannot
change its result. On paths that continue, the next visit creates a new
obligation. These rules also apply to internal faults and to a stop in
a [trusted FFI shadow](lean-ffi.md#review-the-trust-boundary).

`AssertionHoldsAt.atRun` specializes a proof to one state on the default
schedule. The [evaluation rule](../lean/SomeLang/Runtime/Assertion/Evaluation.lean)
checks that visit up to the first matching result. If the result is
`some value`, the remaining goal is `value = true`. The rule uses the
same MIR for literals, local reads, arithmetic and calls. An entry
theorem can prove which starts are reachable and leave an
`Accepted` premise at each start. In that case `some_auto` checks only
the expression at each state. A proof for one state alone cannot cover
all visits.

[Runtime safety](../lean/SomeLang/Runtime/Safety.lean) is a separate
property. An assertion theorem does not prove `Runtime.ValidStep` or
`Runtime.ValidExecution`.

The expression has the usual ownership and evaluation rules. The assertion
has type `void`. The compiler preserves the expression and its effects.
The [short-circuit example](../lean/Tests/assertions/effects.lang) updates a
counter in the left operand of `||`. The [second proof](../lean/Tests/assertions/effects.lean)
establishes that the counter is 1. The right operand never runs.

### Choose a proof method

Try `some_auto` first. The [counting example](../lean/Tests/assertions/loop.lang)
uses it for two concrete calls. The [independent proof](../lean/Tests/assertions/loop.lean)
applies an induction theorem for all signed 64-bit inputs. The
[runtime proposition](../lean/SomeLang/Runtime/Assertion.lean) covers
every finite prefix of legal choices. A pending assertion must succeed
under every weakly fair continuation. It must also succeed if the
default scheduler takes over after any finite prefix.

`some_auto` can [slice an assertion proof](../lean/SomeLang/Proof/Assertion/Slice.lean).
It follows the dependencies of the selected result backward through MIR.
For an unused calculation, the proof can quantify over every replacement
result. It retains the operand reads, destination effects, cleanup and
scheduling. An incorrect dependency estimate can make this stronger
claim fail. In that case the tactic retries the precise operations.
If a wrapper forwards a result, the analysis follows the caller's return
slot until it finds a use or a discarded value.
Use `mir_slice` to run only the built-in slice rules and a bounded scan
without case splits.

After a result, a [control-flow invariant](../lean/SomeLang/Runtime/Assertion/Suffix.lean)
can exclude every future visit. The same check applies when a branch
skips the assertion block. It checks the actual stack and the possible
targets of calls, callbacks and destructors. An edge back to the site
prevents this shortcut. If one branch satisfies the invariant, the tactic
can check the other branch for every guard value. The [branch rule](../lean/SomeLang/Runtime/Assertion/Branch.lean)
preserves the guard read and the jump. Unsupported transitions, including
task and generator transfers, use the ordinary search.

`mir_assert` searches legal schedules. The default bound is 256 steps
per path or 1,536 for a goal that quantifies over external oracles. The `AssertionHoldsAt.ofScan` rule
requires each path to stop with no pending evaluation of the selected site.
The scan accepts any stop when there is no pending evaluation. The scan
rejects every stop while an evaluation is pending.
Use `mir_assert fuel 512` to increase the bound.

If the search reaches the bound, the tactic can try a
[cycle proof](../lean/SomeLang/Runtime/Assertion/Cycle.lean). Each step
must have a single runnable task. Lean checks that the entire machine
state repeats with no assertion pending at the cut. The same instruction
with a different counter value cannot establish a cycle. The proposition
itself has no step bound. For a general invariant, see
[schedule search](../skills/some-lang/references/15-proofs.md#155-the-runtime-proposition-and-schedule-search).

For a separate function entry, `some_auto` and `mir_assert` support
symbolic Boolean and integer parameters. Use a caller to supply a
reference, a task handle or another value that needs an owner.
Use `Runtime.Assertion.Visits.ofInvariant` for a proof by induction.
A timeout leaves the obligation open.

The [counter proofs](../lean/Examples/Count.lean) cover all signed
64-bit inputs without a fixed bound on the number of iterations.
`mir_step` proves an equation for a finite execution segment. The
entry proof reaches a checkpoint. The iteration proof reaches the
next checkpoint with the counter increased by one. Both equations
include the complete heap and stack. For the marked loop,
`Runtime.Assertion.approach` also tracks unfinished evaluations.
Induction on the remaining increments proves the assertion at every visit.

| Case | Binding |
| --- | --- |
| [Call to a function with an atomic reference](../lean/Tests/assertions/atomic.lean) | `exchange` denotes the calling program. `exchange.body` selects the callee. |
| [Generic call](../lean/Tests/assertions/generic.lean) | A single instance uses the source name. Multiple instances use `checked.instance0`, `checked.instance1` and so on. |
| [Closures](../lean/Tests/assertions/closure.lean) | Anonymous bodies with assertions use `closure0`, `closure1` and so on in the file. |
| [Generator](../lean/Tests/assertions/generator.lean) | The graph retains each suspended frame. |
| [Task](../lean/Tests/assertions/task.lean) | The proof includes the cases where the parent waits and where the child finishes first. |

Use the same executable entry for template generation and verification.
The graph can contain a call in an unreachable branch. A site in a
checked module still needs a theorem. If a body has no concrete instance in the
graph, the compiler reports `P002`. A library that contains assertions
also needs a calling program. A library with only explicit function
contracts can use `some-lang check lib.lean` without an executable entry.

## Prove a separate function contract

A proof file can specify a return value, abort reason or other property
without adding an assertion to the source. The compiler still checks the
file on every build of that module. Use `some_lang` in Lean to select the
function. This command asks the driver for the already compiled body.
The graph can contain external declarations. Use
`Runtime.AssertionHoldsWith` to quantify over the permitted foreign
replies. A default-world result alone cannot cover those choices.

Save this program as `main.lang` in a new directory.

```some-lang
fn larger(x: i64, y: i64) -> i64 {
    if (x < y) { y } else { x }
}

fn main() -> void {
    if (larger(3, 9) != 9) { abort(); }
}
```

Save the following contract as `main.lean` in the same directory.

```lean main.lean
import SomeLang

open SomeLang SomeLang.Proof

-- main.lang:1:1
-- fn larger(x: i64, y: i64) -> i64
some_lang larger function "larger"

theorem larger_correct (x y : Int) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) :
    Returns larger [.int .i64 x, .int .i64 y] (.int .i64 (max x y)) := by
  mir_vcg

#check_mir_proof larger_correct :
  ∀ x y : Int, IntTy.i64.inRange x → IntTy.i64.inRange y →
    Returns larger [.int .i64 x, .int .i64 y] (.int .i64 (max x y))
```

Run `some-lang run main.lang`. The program exits without output.

```output
```

The theorem covers every pair of signed 64-bit inputs. The constant call in
`main` supplies no premise to the theorem. The final command checks the
entire theorem type against an explicit specification.

### Select a function

Paths in a `some_lang` command are relative to the Lean source file.
A manifest can select a named project entry. For example, the
[compiler tests](../lean/Tests/Compiler.lean) load the byte sweep and
select an imported function.

```lean
some_lang digit from "programs/some.toml" entry "all-bytes" function "ascii::is_digit"
```

Without `from`, an unqualified selector first looks in the source module
beside the proof. With `from`, it first looks in the requested entry module.
Use a qualified name to select an imported function. A generic helper can
have several concrete instances. Select a non-generic entry that calls the
required instance.

The command defines the program and a separate source table such as
`digit.sources`. The compiler also generates names for unambiguous
declarations. Use
`#print` or `#eval` to find these names. Source locations do
not enter the program value.

| Example | Meaning |
| --- | --- |
| `count.locals.i` | Slot of the source binding `i` |
| `count.loop0` | First loop header of the selected body |
| `countTwice.functions.count` | Callee index in the capture of `count_twice` |
| `swapTokens.layouts.Token` | Layout of the noncopyable record in [Tokens](../lean/Examples/Contracts/Algorithm/Tokens.lean) |
| `swapEnds.resultLayout` | Array result in [Disjoint](../lean/Examples/Disjoint.lean) |
| `reverseBytes.functions.reverse.loop0` | Loop in a captured callee |
| `reverseBytes.functions.reverse.locals.n` | Slot of the callee's binding `n` |
| `counter.functions.closure0.layout` | Layout of the closure environment |
| `counter.functions.closure0.tag` | Implementation tag in that layout |

The function table can contain two instances with the same source
name. For example, the [overload test](../lean/Tests/Names.lean) calls
`algorithm::swap` for both copyable and noncopyable elements. Each
instance has a separate body index. Use the caller as the proof entry
when a source name alone cannot select an instance.

### State a result

The [entry contracts](../lean/SomeLang/Proof/Result.lean) use the
default scheduler, fresh inputs and the default foreign world. Quantify
over inputs in the theorem. For example, the [arithmetic proofs](../lean/Examples/Arithmetic.lean)
give range assumptions for each input.

| Statement | Requirement |
| --- | --- |
| `Returns p args v updates` | The entry returns `v`. Each exclusive argument has the stated final slot, in parameter order. |
| `Aborts p args reason` | Execution stops with the specified abort reason. |
| `Total p args post` | Initialization succeeds. Execution terminates with an observable outcome that satisfies `post`. |
| `Safe p args post` | Initialization succeeds. Each finite run that stops has an observable outcome that satisfies `post`. |

`mir_vcg` checks up to 256 steps. `mir_vcg fuel 512` changes the
bound. A timeout cannot establish `Safe`. See the [loop example](../lean/Tests/Proof.lean)
for a safety proof by induction over the step count.

## Precompute and reuse proofs

Run `some-lang check --std` after you install the compiler. This command
checks the SDK theorems and adjacent foreign specifications. A subsequent
check loads the modules that the program needs. A missing or stale module
triggers a rebuild. The same theorem can serve different callers if each
caller satisfies its premises.

A second cache stores complete proofs for unchanged programs. To inspect
both checks, run the following commands in a project that has a generated
assertion file.

```sh
SOME_PROOF_TRACE=1 some-lang check main.lang
SOME_PROOF_TRACE=1 some-lang check main.lang
```

A `saved` message identifies a new certificate. A `reused` message
identifies a matching certificate. Each certificate contains only
theorems. The kernel checks them before publication. On reuse the host
binds the current MIR, resolves the foreign specifications and matches
every proposition against the imported theorems. The kernel checks the
references and the host audits their dependencies. A cache hit does not
suppress program execution or any C call at run time.

The standard `some_lang assertions` template uses this cache automatically
with the bundled SDK. The file can contain comments and a `some_auto`
fuel bound.

For a file with handwritten proofs, use `some_lang assertions cached` as
the first command after the imports. The [partition example](../examples/shards.lean)
uses this form. The compiler can reuse a theorem of the form
`theorem f.assertion0_proof : f.assertion0 := by ...` at its original
position. Keep effects out of those proof bodies. The compiler still
processes helper declarations, explicit MIR bindings, other theorems and
top-level commands. The Lean editor always checks the source.

The certificate must close over the generated program data, checked
theorems and tracked imports. A dependency on another local definition,
a project shadow or an untracked import can prevent reuse. An edit to
the proof, a different MIR graph, a changed SDK dependency or a changed
proof runtime invalidates the old result. Moving a project without
changing the code or proof can retain a hit.

The compiler owns the checked modules under `lean/.lake/build/lib/lean`.
The `.assertions` subdirectory retains up to 256 certificates and
256 MiB. An active import can delay eviction. Treat the compiler and
its module directory as trusted. A file digest detects accidental
changes. It cannot authenticate an object from an untrusted distributor.
The compiler never accepts an editor snapshot from `.some-build` as an
assertion certificate. A standalone editor checks the proof independently.

## Reuse a theorem

Mark an entry theorem with `@[some_contract]` to make it available
to `some_auto` in the current scope and in modules that import it.
The tactic checks the program, arguments, result and all premises.
A failed premise leaves the original goal available to the next
candidate. The [reuse example](../lean/Examples/Reuse.lean) applies
imported theorems with a zero execution budget.

A call in another program can access its caller's heap, loans,
other tasks and external history. For that case, register a
[call summary](../lean/SomeLang/Runtime/Assertion/Summary.lean)
with `@[some_contract "module::function"]`. The source name
selects candidates. Each summary must prove a call on the actual
runtime states. The proof must account for every legal dispatch and
return to the original caller without crossing a visit to the
selected site. The continuation keeps every unfinished evaluation.

A theorem can instead prove that the rest of a region cannot visit the
site. The [region rules](../lean/SomeLang/Runtime/Assertion/Region.lean)
require every legal dispatch in the region to skip the selected markers.
A stopped path has no successor. Every normal exit leaves a proof
obligation for the caller. A `TerminalSummary` has no such
exits. The tactic can use it only when no evaluation is pending.
A wait or abort during the evaluation of the assertion still requires
a proof of completion.

A [`FrameSummary`](../lean/SomeLang/Runtime/Assertion/Frame.lean) can
describe a family of possible successors. Its checker receives the
current body index and the full runtime state. Its theorem must cover
all visits from that state if the caller proves the continuation for
every running successor in the family. The rule requires an inhabited
result type and no pending evaluation. A library can register the
theorem under the source name of the body that contains the instruction.
See the [example with an abstract reply](../lean/Tests/Slice.lean).

An entry theorem can leave premises of the form
`∀ ..., Runtime.Assertion.Continuation body site pending state`.
The tactic introduces the arguments and checks the remaining instructions
from each specified state. Use `mir_checkpoint program state` to store a
concrete state in a library definition. The kernel compares the extracted
state with the proposed state. The theorem must still prove that execution
reaches that state.

Use `some_auto using [myTheorem]` to try a theorem first.
Use `set_option trace.some_auto true in` before a theorem to inspect
candidate selection. Use `mir_assert` for a scan without summaries.

### Publish library theorems

An exported source module can provide checked theorems to its clients.
For example, suppose package `gauges` exports `gauge = "src/gauge.lang"`.
The following files serve different purposes.

| File | Use |
| --- | --- |
| `src/gauge.lean` | Check assertions and other theorems when the entry selects this package. A file with only independent theorems can also be imported as `SomeLang.Packages.gauge`. |
| `src/Proof/Calls.lean` | Import reusable declarations with `import SomeLang.Packages.gauge.Calls`. |
| `src/Proof/Auto/read.lean` | Supply automatic theorems for a concrete call to `read` defined in the exported source. |
| `src/gauge.ffi.lean` | Supply trusted foreign assumptions for calls used in an assertion proof. |

Put reusable theorems in `Proof/` when the companion also depends on
a particular executable. A provider can import `SomeLang.Packages.gauge.Calls`
and register a theorem with `@[some_contract "gauge::read"]`. The label
uses the source file stem. The import uses the export name. For a nested
export such as `sensors/gauge`, use `SomeLang.Packages.sensors.gauge`.
The caller's source alias affects neither name.

Use `some-lang proof list --entry app` in the client to see candidates and
foreign assumptions. The compiler checks automatic providers and their
imports on demand. It stores their objects in `.some-build/lean` beside
the caller. A provider cannot install a foreign refinement, even through
an import. Disable automatic imports with `reuse_dependencies = false`
or select a list of dependency keys. Explicit imports remain available.

Selecting a package in `check_dependencies` checks its own assertions
against the client's program. It does not transfer the result of the
library's test CLI to a new caller. See the
[package tests](../tests/proof_targets.rs) for both cases.

### Use the SDK sorting proofs

With automatic SDK imports enabled, the compiler checks the assertion's graph
for SDK functions. For each such function, it looks
for `Proof/Auto/<function>.lean` beside the SDK source. It loads the
matching module and its dependencies. A local function with the same
name cannot select that module. The compiler rejects automatic proof
modules that introduce FFI refinements.

Save the following program as `main.lang`.

```some-lang main.lang
import /algorithm as alg;

fn main() -> void {
    let @data: [u8; 2] = [9, 2];
    alg::stable_sort_by(&mut data[..], |a: &u8, b: &u8| *a < *b);
    proof_assert(data[0] == 2 && data[1] == 9);
}
```

The generated proof needs no additional import.

```lean main.lean
import SomeLang

some_lang assertions
open SomeLang SomeLang.Proof

theorem main.assertion0_proof : main.assertion0 := by
  some_auto
```

```output
```

Run `some-lang proof list main.lang` to see the candidate for
`algorithm::stable_sort_by`. The `candidate` line identifies a checked
theorem. Each `external` line describes an assumption about foreign code.
A template command can report `deferred` for an expensive assertion in
a generated file. In a custom file, the command can defer only the final
declaration. A later Lean command can inspect earlier proof terms.
Run `some-lang check main.lang` to check the proof.

The [sorting summaries](../std/algorithm/Proof/Calls.lean) check the
actual execution and read the original slice cells before and after
the call. The default key accepts only integer slices and orders the
integers by value. The checker requires an ordered permutation. For `stable_sort_by` it also checks
that each key retains its complete input subsequence. The
[stability proof](../std/algorithm/Proof/Stability.lean) assigns input
indices to the output in increasing order within each key. The indices
distinguish occurrences of a value. They do not track allocation identities.

For a different order, supply a `SortKey` and pass
the corresponding theorem to the tactic. For example, use
`some_auto using [checkedSort myKey 4096 true]`. The
[custom key example](../lean/Tests/assertions/stable_key.lean) orders
records by their first byte. The two records have equal keys and
distinct tags. The tags must stay in their original order.

Each successful summary costs one caller step. A separate budget allows
2,048 steps for `sort_by` and 4,096 steps for `stable_sort_by`. A step can
use the precomputed [depth loop](../std/algorithm/Proof/DepthLimit.lean)
or [midpoint loop](../std/algorithm/Proof/NodePower.lean). The checker
matches the MIR instructions, slots, loans and scheduler state. It can
then advance the entire loop. Other instructions, including effects of
the comparator, still use the ordinary runtime. Failure to match leaves
the original instructions available to the checker.

The [pair examples](../lean/Examples/Contracts/README.md#sorting)
precompute the entire call for two specific wrapper layouts. They cover
all byte keys and any continuation blocks after the call. Each wrapper
must have the same setup, comparator and storage layout as its theorem.
The public list theorems and these runtime theorems have different input
domains. Source obligations still start at the executable entry.

## Use the full runtime

The [concrete machine](../lean/SomeLang/Runtime/Step.lean) uses allocation,
cell and frame identities. It keeps references valid across calls, loans,
frame suspension and moves. It tracks the pending value of a store while
a destructor runs. The machine implements growable arrays, boxes, closures,
slice recombination, row views, generators, shared storage, atomics, task
groups, cancellation and joins.

| Operation | Effect |
| --- | --- |
| `Runtime.init p args world` | Install the entry arguments, initial task and optional external world. |
| `Runtime.step s` | Step the current task, then rotate the ready queue. |
| `Runtime.step s (some id)` | Select a runnable task for one step. |
| `Runtime.run k status` | Advance a status by at most `k` steps. |
| `Runtime.execute p args k` | Start the entry and run the default scheduler. |
| `Runtime.State.observeLocal s i` | Read a snapshot of slot `i` without moving the value. |

The [scheduler](../lean/SomeLang/Runtime/Scheduler.lean) keeps a queue of
runnable tasks. The default policy rotates the queue at instruction
boundaries. An explicit choice can explore another legal interleaving.
A single run does not establish a property for all schedules.

`SomeLang.execute p args k` is the read-only expression
`(Runtime.execute p args k).observe`. A running observation contains
the current program point. Resume execution from the original
`Runtime.Status`. The concrete outcome retains storage and resource identities. Reading
a local follows references to their contents. A snapshot can report
`.invalidLayout` for values that contain resource handles.

The compiler needs a finite set of concrete function instances. It follows
every captured branch, including branches a particular input never takes.
An unbounded family of generic calls can exhaust the specialization budget.

### External calls in a proof

For an external declaration, the optional `model` block supplies facts to
ownership analysis. The [Lean adapter](../lean/SomeLang/Runtime/Foreign.lean) uses
the ABI and a separate Lean specification. By default, a foreign call
can return any legal value, modify writable buffers, invoke callbacks,
wait or stop. The generated proposition quantifies over a sequence of
choices for these interactions.

For a C declaration in `device.lang`, place the shadow in
`device.ffi.lean`. The compiler loads this companion automatically.
For instance, the [descriptor declarations](../std/runtime/task_abi.lang)
have [adjacent shadows](../std/runtime/task_abi.ffi.lean) for reads,
writes and other I/O operations. The assertion theorems for sites in
`device.lang` stay in `device.lean`.

Use `some-lang proof init device.lang` to generate a new shadow file.
For a function named `foo`, the initial `SomeFFI.foo.shadow` has a
`SomeLang.FFI.Shadow` type derived from the declaration and the value
`.unknown`. This value preserves all default choices. Check an edited
shadow with `some-lang check device.ffi.lean`. A module with only C
declarations needs no executable entry for these commands.

To override a dependency for the whole program, put the replacement
in the entry's `main.ffi.lean`. To select it for one proof file, put
`some_lang refine "interval_ms" using millis` before `some_lang assertions`.
Run `some-lang proof list main.lang` to review the assumptions for the
selected program. See [FFI proofs](lean-ffi.md) for shadow implementations,
allowed effects and progress requirements.

The MIR proof uses the shadow. To execute external calls, including
standard output, use the Rust interpreter or a native build. The Lean
interpreter rejects external implementations and expansion services.

## Verification boundary

1. The [driver](../src/driver.rs) expands the source, resolves declarations,
   lowers the program and checks ownership. The compiler retains each
   assertion's start, Boolean operand, site number and source span.
2. The [graph builder](../src/lean/capture.rs) follows calls, closure targets,
   generator frames and destructors. It supplies concrete type arguments.
   [Lean constructors](../lean/SomeLang/Compiler/Bridge.lean) build an
   in-memory graph. No Lean proof calls the Rust compiler.
3. The driver binds each source assertion to its body in the executable
   graph. A function binding changes the entry and captures the functions
   that it can call. The same runtime executes both graphs. A checked
   call summary must justify its result in the original calling context.
4. The [embedded frontend](../lean/SomeLang/Host/Frontend.lean) creates
   ordinary Lean definitions. It replays new declarations in the kernel.
   It checks each required theorem against the complete generated type.
   The [audit](../lean/SomeLang/Audit.lean) accepts `propext`,
   `Classical.choice` and `Quot.sound`. It rejects dependencies on `sorry`,
   additional axioms and `native_decide`.
5. A successful check produces a read-only program for the interpreters
   and LLVM. Both interpreters and generated code retain the assertion
   check. A false value aborts execution.

The [execution comparisons](../src/lean/compare/tests.rs) compare Rust
and Lean directly before each instruction and at the final outcome.
They check frame locations, observable storage, alias relationships and
exclusive updates on selected inputs. They provide regression evidence.
A general simulation theorem between Rust and Lean remains open.

Review a theorem's hypotheses and postcondition. A proof applies to the
specified Lean semantics of the supplied MIR. A trusted FFI specification
assumes that the external implementation stays within its allowed
behaviors. The source compiler, graph translation, Rust runtime and
native code generator remain trusted. Host limits on time and memory lie
outside the contract. A host can also choose a different NaN sign or
payload in floating-point arithmetic.
