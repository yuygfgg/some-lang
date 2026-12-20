# Program proofs over MIR with Lean

A some-lang author writes a Boolean expression. The compiler generates the
proposition from the finalized MIR. A proof author proves the proposition in
Lean. The compiler checks the proof before it runs the Rust interpreter, runs
the Lean interpreter or emits LLVM code.

For the Lean API and proof rules, read [Chapter 15](../skills/some-lang/references/15-proofs.md).
For setup, see the [toolchain](cli.md#toolchain), [quick start](../lean/README.md#quick-start)
and [Lean in VS Code](../lean/README.md#lean-in-vs-code).
Use trusted sources. A Lean file can run commands on the build machine.

## What the tactic proves

The generated theorem starts with `by some_auto`. The target selects
`mir_assert` for assertions, `mir_vcg` for contracts or `mir_vcg_phase`
for a plan entry or transition. Both sequential MIR verification conditions
and ordinary Lean goals use `omega` and `grind`. If a simplified MIR
condition remains open after [automatic proof search](../skills/some-lang/references/15-proofs.md#automatic-proof-search),
`some_auto` retries the original condition without `simp_all`.
Runtime assertions use a separate bounded schedule check.

Inspect the generated goal with `#print f.assertion0`. Its type selects
the assertion rule.

- For `Proof.AssertionHolds`, the tactic applies `AssertionHolds.ofInputs`
  to quantify over the parameter types. It selects `AssertionAt.straight`,
  `AssertionAt.pruned` or `AssertionAt.loop`. It reduces the interpreter
  between cutpoints and splits symbolic branches. Unresolved conditions remain as
  Lean goals. The [manual proof](../skills/some-lang/references/15-proofs.md#152-the-sequential-proposition)
  uses the same rules without the tactic.
- For `Runtime.AssertionHoldsAt`, the tactic applies
  `AssertionHoldsAt.ofScan`. Lean must prove by kernel reduction that a
  bounded search of the legal schedule choices reports no issue. See
  [the explicit proof term](../skills/some-lang/references/15-proofs.md#155-the-runtime-proposition-and-schedule-search).

Neither proposition implies that the entire function returns successfully.
Use a [function contract](#prove-a-separate-function-contract) to specify
the result and termination.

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
-- Cover all admissible inputs to this function.
-- Prove AssertionHolds successor 0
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

The last command requires the native backend. The proof covers every byte.
For 255, the function returns before the assertion. For all other values,
the increment must finish without overflow and produce a larger byte.
Delete the guard and run `some-lang check main.lang` again. The old proof
fails, even if `main` calls the function only with 41.

The compiler binds `successor` to its MIR. The first site has the generated
proposition `successor.assertion0`. Its theorem must have the name
`successor.assertion0_proof`. Each function numbers its sites from zero.
An additional premise changes the proposition. The compiler rejects a
missing theorem, a different type, an unfinished proof or an extra axiom.
After adding an assertion, use `some-lang proof add main.lang` to append
its theorem. See [proof templates](cli.md#proof-templates) for project
entries and declaration status.
If Lean already defines a name such as `id`, the compiler places the program
at `id.program` and keeps `id.assertion0` as the proposition.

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

Try `some_auto` first. It can prove the [counting program](../lean/Tests/assertions/loop.lang)
with the [generated proof](../lean/Tests/assertions/loop.lean). For a single
integer counter, Lean checks a candidate invariant at entry and on each
back edge. A loop after the last possible visit can also pass without an
invariant if Lean proves that control cannot return to the assertion.

To supply a plan, apply `AssertionHolds.ofInputs`, introduce the parameters
and use `mir_assert plan`. See [cutpoints and invariants](../skills/some-lang/references/15-proofs.md#154-cutpoints-and-invariants).

The [sequential proposition](../lean/SomeLang/Proof/Assertion/Trace.lean)
quantifies over all legal entries and all reachable visits. It applies to
ordinary non-generic functions whose entire graph passes the sequential
validator. Parameters can be scalars, arrays or boxes of these types, or
outer borrows and slices. A vacant parameter needs its caller.

When the body needs a caller, a resource or a scheduler, the compiler
binds the executable graph and the target body number. The goal is
`SomeLang.Runtime.AssertionHoldsAt program body site`.
The [runtime proposition](../lean/SomeLang/Runtime/Assertion.lean)
checks every finite prefix of legal choices. A pending assertion must
succeed under every weakly fair continuation. It must also succeed if the
default scheduler takes over after any finite prefix.

For a parameterless runtime entry, `mir_assert` checks all schedule choices
with a default bound of 256 steps per path. This proof method needs every
path to stop within the bound. A stop outside a pending assertion can
satisfy this check, even if the program aborts. Increase the bound with `mir_assert fuel 512`. Exhausting
the bound leaves an obligation. The proposition itself has no step bound.
Use ordinary Lean reasoning when a bounded search cannot close the goal.

| Case | Binding |
| --- | --- |
| [Call to a function with an atomic reference](../lean/Tests/assertions/atomic.lean) | `exchange` denotes the calling program. `exchange.body` selects the callee. |
| [Generic call](../lean/Tests/assertions/generic.lean) | A single instance uses the source name. Multiple instances use `checked.instance0`, `checked.instance1` and so on. |
| [Closures](../lean/Tests/assertions/closure.lean) | Anonymous bodies with assertions use `closure0`, `closure1` and so on in the file. |
| [Generator](../lean/Tests/assertions/generator.lean) | The graph retains each suspended frame. |
| [Task](../lean/Tests/assertions/task.lean) | The proof includes the cases where the parent waits and where the child finishes first. |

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
| `swapTokens.layouts.Token` | Layout of the noncopyable record in [Tokens](../std/algorithm/Proof/Tokens.lean) |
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
[append proof](../std/bytes/Proof/Append.lean) supplies the iterator
value, the range, and the current contents and capacity of the output.

The [coverage check](../lean/SomeLang/Proof/Graph.lean) checks that the cuts
meet every intraprocedural cycle. The [cutpoint rules](../lean/SomeLang/Proof/Cutpoint.lean)
require progress by a positive number of real instructions. From entry and
from each cut, execution must reach an allowed stop or establish the next
invariant. For total correctness, the rank must decrease between cuts.

For nested loops, prove the entry and each transition in separate
theorems with [`mir_vcg_phase`](../lean/SomeLang/Proof/Phase.lean).
The [heap proof](../std/algorithm/Proof/Sort/Heap.lean) joins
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
[the ASCII contracts](../std/ascii/Proof/Scalar.lean) and
[the transport tests](../lean/Tests/Transport.lean).
[EqualCase](../std/ascii/Proof/EqualCase.lean)
combines a range invariant and two calls to ASCII lowercase conversion.
[Find](../std/bytes/Proof/Find.lean) proves that `/bytes::find` returns
the first match for arbitrary byte slices within the length bounds.
[Reuse](../lean/Examples/Reuse.lean) applies these contracts in another program.

## Use the full runtime

The [concrete machine](../lean/SomeLang/Runtime/Step.lean) uses allocation,
cell and frame identities. It keeps references valid across calls, loans,
frame suspension and moves. It tracks the pending value of a store while
a destructor runs. The machine implements growable arrays, boxes, closures,
slice recombination, row views, generators, shared storage, atomics, task
groups, cancellation and joins.

| Operation | Effect |
| --- | --- |
| `Runtime.init p args` | Install the entry arguments and the initial task. |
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

The Lean interpreter rejects external implementations and expansion
services. A foreign model supplies facts to ownership analysis. It cannot
establish how the C implementation executes. Use the Rust interpreter for
programs that require external calls, including standard output.

## Verification boundary

1. The [driver](../src/driver.rs) expands the source, resolves declarations,
   lowers the program and checks ownership. The compiler retains each
   assertion's start, Boolean operand, site number and source span.
2. The [graph builder](../src/lean/capture.rs) follows calls, closure targets,
   generator frames and destructors. It supplies concrete type arguments.
   [Lean constructors](../lean/SomeLang/Compiler/Bridge.lean) build an
   in-memory graph. No Lean proof calls the Rust compiler.
3. The [projection](../lean/SomeLang/Compiler/Image.lean) checks whether the
   [sequential rules](../lean/SomeLang/Validate.lean) support the entire
   selected graph. A function that needs the calling context uses the full
   runtime proposition. A required instance with no concrete entry cannot
   pass by omission.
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
specified Lean semantics of the supplied MIR. The source compiler, graph
translation, Rust runtime and native code generator remain trusted. Host
limits on time and memory lie outside the contract. A host can also choose
a different NaN sign or payload in floating-point arithmetic.
