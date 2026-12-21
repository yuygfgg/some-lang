# Program proofs over MIR with Lean

For every `proof_assert(expr)`, the compiler starts at the **selected
executable entry**. Each time the program reaches the site, `expr` must
finish with `true` in the same invocation. This rule applies to ordinary
functions, generic instances, closures and tasks.

The compiler generates a Lean proposition from the finalized MIR and
checks the proof before running either interpreter or emitting LLVM code.
Use a [separate function contract](#prove-a-separate-function-contract)
to specify a property for inputs the current program never supplies.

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
If the compiler ends a [proof prefix](#verification-boundary) before an
irrelevant call, the first argument of the generated goal is
`Compiler.Prefix.project f cuts`. The body and site numbers stay the same.

The target selects `mir_assert` for assertions, `mir_vcg` for contracts
or `mir_vcg_phase` for one phase of a proof. The runtime rules check
schedules. Sequential proofs use symbolic inputs and path conditions.
See [automatic proof search](../skills/some-lang/references/15-proofs.md#automatic-proof-search)
for the solver order.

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

Restore the guard. Add the following declaration and theorem to the proof
file to check `successor` independently on every byte.

```lean
some_lang successorAll function "successor"

theorem successor_all : AssertionHolds successorAll 0 := by
  some_auto
```

Now removing the guard breaks `successor_all` even if `main` only calls
`successor(41)`. The independent theorem uses the
[sequential proposition](../lean/SomeLang/Proof/Assertion/Trace.lean).
The generated theorem still checks every visit from `main`. The compiler
checks both theorems.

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

The expression has the usual ownership and evaluation rules. The assertion
has type `void`. The compiler preserves the expression and its effects.
The [short-circuit example](../lean/Tests/assertions/effects.lang) updates a
counter in the left operand of `||`. The [second proof](../lean/Tests/assertions/effects.lean)
establishes that the counter is 1. The right operand never runs.

### Choose a proof method

Try `some_auto` first. It proves the [counting program](../lean/Tests/assertions/loop.lang)
with the [generated proof](../lean/Tests/assertions/loop.lean). The
[runtime proposition](../lean/SomeLang/Runtime/Assertion.lean) covers
every finite prefix of legal choices. A pending assertion must succeed
under every weakly fair continuation. It must also succeed if the
default scheduler takes over after any finite prefix.

For a parameterless entry, `mir_assert` searches legal schedules with a
default bound of 256 steps per path. The `AssertionHoldsAt.ofScan` rule
requires each path to stop with no pending assertion. A source abort
before a site can satisfy this condition. A missing callback target, an
internal machine fault or an invalid foreign reply cannot.
Use `mir_assert fuel 512` to increase the bound.

If the search reaches the bound, the tactic can try a
[cycle proof](../lean/SomeLang/Runtime/Assertion/Cycle.lean). Each step
must have a single runnable task. Lean checks that the entire machine
state repeats with no assertion pending at the cut. The same instruction
with a different counter value cannot establish a cycle. The proposition
itself has no step bound. See [schedule search](../skills/some-lang/references/15-proofs.md#155-the-runtime-proposition-and-schedule-search)
for the explicit proof term and runtime invariant rule.

For an explicit `Proof.AssertionHolds` theorem over a sequential function,
`mir_assert` applies `AssertionHolds.ofInputs` to quantify over the parameter
types. It then selects `AssertionAt.straight`, `AssertionAt.pruned` or
`AssertionAt.loop`. These rules reduce the interpreter between cutpoints
and split symbolic branches. For an explicit loop plan, apply
`AssertionHolds.ofInputs`, introduce the parameters and use
`mir_assert plan`. See [cutpoints and invariants](../skills/some-lang/references/15-proofs.md#154-cutpoints-and-invariants).

| Case | Binding |
| --- | --- |
| [Call to a function with an atomic reference](../lean/Tests/assertions/atomic.lean) | `exchange` denotes the calling program. `exchange.body` selects the callee. |
| [Generic call](../lean/Tests/assertions/generic.lean) | A single instance uses the source name. Multiple instances use `checked.instance0`, `checked.instance1` and so on. |
| [Closures](../lean/Tests/assertions/closure.lean) | Anonymous bodies with assertions use `closure0`, `closure1` and so on in the file. |
| [Generator](../lean/Tests/assertions/generator.lean) | The graph retains each suspended frame. |
| [Task](../lean/Tests/assertions/task.lean) | The proof includes the cases where the parent waits and where the child finishes first. |

Use the same executable entry for template generation and verification.
The graph can contain a call in an unreachable branch. The corresponding
site still needs a theorem. If a body has no concrete instance in the
graph, the compiler reports `P002`. A library that contains assertions
also needs a calling program. A library with only explicit function
contracts can use `some-lang check lib.lean` without an executable entry.

## Prove a separate function contract

A proof file can specify a return value, abort reason or other property
without adding an assertion to the source. The compiler still checks the
file on every build of that module. Use `some_lang` in Lean to select the
function. This command asks the driver for the already compiled body.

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
`digit.sources`. For a sequential program, the compiler also generates
names for unambiguous declarations. Use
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

## Use the sequential interpreter directly

[Manual](../lean/Examples/Manual.lean) proves a generic identity call with
`Proof.Start.intro` and reduction of the runner. The proof specifies the
number of executed instructions. This interface remains available when
the automation cannot infer an invariant or close a goal.

| Operation | Result |
| --- | --- |
| `init p body args` | Install checked arguments and produce a running state or an entry fault |
| `step p s` | Execute one MIR operation or terminator |
| `run p k status` | Execute at most `k` more instructions from a status |
| `execute p args k` | Start the selected entry and run it for at most `k` instructions |

A running status at the limit is resumable. It says nothing about
termination. [The runner laws](../lean/SomeLang/Machine.lean) prove that
two allowances compose and that a stopped outcome is unique and stable.
[The machine invariant](../lean/SomeLang/Machine/Invariant.lean) tracks the
declared types, layouts, and ranges of occupied slots in every frame.
The [return theorems](../lean/SomeLang/Machine/Signature.lean) connect a
normal stop to the declared result and the ordered exclusive updates.

The [contract definitions](../lean/SomeLang/Proof/Contract.lean) require
successful argument installation. The postcondition inspects the entire
outcome, including a failure point and reason.

| Contract | Proposition |
| --- | --- |
| `Safe p args post` | Every finite execution that stops satisfies `post`. The function can diverge. |
| `Total p args post` | Some finite execution stops and satisfies `post`. Determinism implies `Safe`. |
| `Returns p args v updates` | The function terminates normally with value `v` and the specified exclusive argument values. The default update list is empty. |
| `Aborts p args why` | The function terminates with the specified abort reason. A machine fault cannot satisfy this contract. |

## Prove a loop with cutpoints

The loop in [count.lang](../lean/Examples/count.lang) increments `i` while
`i < n`. The invariant bounds `i` between zero and `max n 0`. The rank measures
the remaining increments. The following proof uses no execution allowance.

```lean
import SomeLang

open SomeLang SomeLang.Proof

some_lang count from "count.lang" function "count"

def counting (n : Int) : Plan Int :=
  Plan.named count.loop0
    (fun i => [(count.locals.i, .int .i64 i), (count.locals.n, .int .i64 n)])
    (fun i => 0 ≤ i ∧ i ≤ max n 0)
    (fun i => (max n 0 - i).toNat)

theorem count_correct (n : Int) (hn : IntTy.i64.inRange n) :
    Returns count [.int .i64 n] (.int .i64 (max n 0)) := by
  mir_vcg (counting n)
```

`Plan.named` takes the header, the values at named slots, an invariant,
and a natural-number rank. Use `Plan.loop` for a positional list of values
in MIR declaration order. The proof must show that the chosen values
reconstruct the actual machine state. Use `Plan.join` for multiple
cutpoints. Use `Plan.range` to identify the hidden cursor and upper bound
of an integer range loop.
Use `Plan.withRange` when an inner loop must preserve the outer cursor.
Use `Plan.forSlice` for a borrowed slice iterator. The
[append proof](../lean/Examples/Contracts/Bytes/Append.lean) supplies the iterator
value, the range, and the current contents and capacity of the output.

The [coverage check](../lean/SomeLang/Proof/Graph.lean) checks that the cuts
meet every intraprocedural cycle. The [cutpoint rules](../lean/SomeLang/Proof/Cutpoint.lean)
require progress by a positive number of real instructions. From entry and
from each cut, execution must reach an allowed stop or establish the next
invariant. For total correctness, the rank must decrease between cuts.

For nested loops, prove the entry and each transition in separate
theorems with [`mir_vcg_phase`](../lean/SomeLang/Proof/Phase.lean).
The [heap proof](../lean/Examples/Contracts/Algorithm/Sort/Heap.lean) joins
two cuts and uses `Plan.phases` to combine the three proofs. The rank
reserves one `usize` range for each inner loop.

The [tactic](../lean/SomeLang/Proof/Tactic.lean) reduces complete basic blocks
with the interpreter and splits symbolic conditions. A segment that runs out
of blocks leaves a proof obligation. The tactic reports a source location
when it can recover one. Finish residual goals with ordinary Lean tactics.

Use `mir_vcg using [lemma]` to apply a callee contract. Supply several
`Returns` or `Aborts` theorems for different cases. Lean checks the arguments
and the theorem's premises. A return also requires a proof about the
continuation after the exclusive updates. The tactic can reuse a theorem
from a separate capture. The [transport rules](../lean/SomeLang/Proof/Transport.lean)
check the layouts and every reachable body after renumbering calls,
including the candidate bodies for an indirect call. For an explicit
proof, use `.reuse` as in
[Count](../lean/Examples/Count.lean). That example also proves a recursive
function by strong induction.

If a callee can return a value that only needs to satisfy a predicate,
use a contract of the form `∃ y, P y ∧ Returns p args (value y) (updates y)`.
The tactic must prove the continuation for every witness that satisfies
`P`. The [permutation example](../lean/Tests/ProofReuse.lean) uses this
rule to preserve the multiset of bytes in an exclusive argument.

Use `.restrict` to select only the bodies reachable from a callee.
The [reuse tests](../lean/Tests/ProofReuse.lean) use `.restrict.reuse`
to move the reversal proof from a generic instance to a caller with a
different entry body and an additional tuple layout.

If a caller needs more layouts, prove the callee theorem for a variable
layout table or a variable suffix. The tactic can instantiate that
parameter with the caller's layouts. See
[the ASCII contracts](../lean/Examples/Contracts/Ascii/Scalar.lean) and
[the transport tests](../lean/Tests/Transport.lean).
[EqualCase](../lean/Examples/Contracts/Ascii/EqualCase.lean)
combines a range invariant and two calls to ASCII lowercase conversion.
[Find](../lean/Examples/Contracts/Bytes/Find.lean) proves that `/bytes::find` returns
the first match for arbitrary byte slices within the length bounds.
[Reuse](../lean/Examples/Reuse.lean) applies these contracts in another program.
The [example contract index](../lean/Examples/Contracts/README.md)
lists the import paths. For instance, `import Examples.Contracts.Ascii.Scalar`
selects the byte classification and conversion proofs. An ordinary
some-lang import of `/ascii` does not load these examples.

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

The concrete outcome retains storage and resource identities. Reading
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
   graph. The compiler can [end the proof prefix](lean-ffi.md#review-the-trust-boundary)
   before an entry call only if the call and its continuation cannot
   reach another assertion marker. External calls in this suffix must
   use the default behavior or a shadow with a
   [`ScalarReplies` certificate](../lean/SomeLang/FFI/Basic.lean).
   This certificate requires each shadow reply to return an ABI-valid
   value without writes or callbacks. The proof retains validity checks
   for user shadows that lack this certificate. Use `proof list` to review
   the cutpoints and selected external specifications.
   For explicit function bindings, the
   [projection](../lean/SomeLang/Compiler/Image.lean) checks whether the
   [sequential rules](../lean/SomeLang/Validate.lean) support the selected
   function and its callees.
4. The [embedded frontend](../lean/SomeLang/Host/Frontend.lean) creates
   ordinary Lean definitions. It replays new declarations in the kernel.
   It checks each required theorem against the complete generated type.
   The [audit](../lean/SomeLang/Audit.lean) accepts `propext`,
   `Classical.choice` and `Quot.sound`. It rejects dependencies on `sorry`,
   additional axioms and `native_decide`.
5. A successful check produces a read-only program for the interpreters
   and LLVM. Both interpreters and generated code retain the assertion
   check. A false value aborts execution.

The [execution comparisons](../src/lean/compare/tests.rs) check selected
inputs. They compare Rust and sequential Lean at instruction boundaries.
They also compare the concrete Lean machine's result with the sequential
result. These tests do not prove a general simulation between machines.

Review a theorem's hypotheses and postcondition. A proof applies to the
specified Lean semantics of the supplied MIR. A trusted FFI specification
assumes that the external implementation stays within its allowed
behaviors. The source compiler, graph translation, Rust runtime and
native code generator remain trusted. Host limits on time and memory lie
outside the contract. A host can also choose a different NaN sign or
payload in floating-point arithmetic.
