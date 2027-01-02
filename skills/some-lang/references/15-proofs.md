# 15 Program Proofs with Lean

Mark a Boolean check with `#ok assert expr;`. Select its scope with a
[proof declaration](#152-proof-declarations). For example,
`prove { holds f#ok; }` covers each visit from the selected executable.
The evaluation must finish with `true` in the invocation that started it.
The marker alone requests no theorem.

The compiler translates the program to its mid-level intermediate
representation (MIR). It passes the MIR to Lean as data and generates
a proposition for each selected goal. Lean checks the proof before the
compiler runs either interpreter or emits LLVM code.

Standalone sources require these proofs. Project entries start with proof
checking disabled. To enable it for an entry named `verify`, set
`check = true` in `[proof.entries.verify]` in `some.toml`. The
[entry settings](../../../docs/cli.md#select-proofs-for-an-entry) select
which packages to check. Skipping a dependency's proofs leaves its
instructions and runtime assertions in the caller's MIR.

Use [independent entries](#153-independent-entries) to state properties in
some-lang for inputs the executable never supplies. A
[function contract](#155-prove-a-separate-function-contract) can also
specify return values and heap updates directly in Lean.

To generate a first proof, inspect its proposition and change its scope,
[run the `successor` example](#154-require-a-proof).

For setup, see the [toolchain](../../../docs/cli.md#toolchain),
[quick start](../../../lean/README.md#quick-start) and
[Lean in VS Code](../../../lean/README.md#lean-in-vs-code).
Use trusted sources. A Lean file can run commands on the build machine.

## 15.1 What the tactic proves

Run `some-lang proof init main.lang` to generate `main.lean`. Each
generated proof starts with `by some_auto`. This Lean tactic tries to
construct a proof of the proposition selected in `main.lang`. A handwritten
proof can replace the tactic. The kernel checks the same proposition.

```text
main.lang  ─► MIR and selected goal ─► required proposition ───┐
                                                               ├─► Lean kernel
main.lean  ─► tactics ────────────────► proof term ────────────┘
```

The compiler uses a **deep embedding**. It represents the MIR instructions
and their operands as data in Lean. The compiler supplies a
[`Runtime.Program`](../../../lean/SomeLang/Runtime/IR.lean) that contains
the entire graph, including calls after the last assertion.
[`Runtime.step`](../../../lean/SomeLang/Runtime/Step.lean) defines how one
instruction changes the stack, heap, loans, tasks and external state.

For a program goal on `f#ok`, use `#print f.program.assertion_ok` to
inspect the goal.
`f.program.entry` identifies the executable entry, usually `main`.
`f.program.body` identifies the body that contains the site.
`f.program.sites.ok` gives its site number.

| Goal for site zero | Scope |
| --- | --- |
| `Runtime.AssertionHoldsAt f.program f.program.body 0` | All reachable visits in the program, including other invocations and legal task schedules |
| `Runtime.AssertionHoldsWith f.program f.program.body 0 bindings` | The same visits for every sequence of external choices allowed by the [FFI specifications](../../../docs/lean-ffi.md) |

The second form applies when the graph contains external calls. Both
forms allow a function to return before the site or to diverge after a
successful check. Neither establishes the function's return value.

`some_auto` tries [registered theorems](#157-reuse-a-theorem) before it
scans a program. It uses `mir_vcg` for separate return and abort contracts.

## 15.2 Proof declarations

A source marker and a proof declaration have separate roles. `#done;` marks
a program point. `#ok assert e;` requires `e` to evaluate to `true`.
The [declaration syntax](../../../docs/syntax.md#proof-assertions) selects the entry and
the proposition. The compiler checks the declaration in the Lean companion
of the module that contains `prove`.

| Declaration | Compiler obligation |
| --- | --- |
| `prove { holds f#ok; }` | From the executable, each visit must finish with `true`. |
| `prove { reach f#ok; }` | Every fair execution must reach the start of the assertion. |
| `prove f { holds #ok; }` | Check all visits from an independent invocation of `f`. |
| `prove f { reach #done; }` | The initial invocation must reach the marker for each admitted input. |
| `prove f[T = u8, less = asc] { holds #ok; }` | Fix the element type and comparator for this proof only. |
| `prove Ascending(u8, asc);` | Prove the imported or composed predicate on these subjects. |

In `f#ok`, `f` names a declaration and `#ok` selects a marker inside it.
The compiler resolves `f` in the module that contains `prove`, using the
usual [import rules](13-projects.md#import-paths-and-name-resolution).
Suppose the exported function `read` in `gauge.lang` has an assertion
named `#ok`. Both goals below select the same assertion.

| Import | Program goal | Generated proposition |
| --- | --- | --- |
| `import ./gauge as g;` | `holds g::read#ok;` | `g_read.program.assertion_ok` |
| `import ./gauge;` | `holds read#ok;` | `read.program.assertion_ok` |

For a marker inside a closure, use the enclosing function's name.
For a marker inside an `impl`, use the interface operation name. The
goal covers each concrete implementation in the program graph that
declares that marker.

For an assertion, `reach` and `holds` refer to the same start marker.
If a call aborts before that point, it can invalidate `reach` while
leaving `holds` true. A call inside the assertion must finish for
`holds` to succeed. Adding a second proof never evaluates the expression
a second time. A program goal on a generic function produces one
obligation per concrete instance present in the executable graph.

### Law bindings and composition

A Lean module publishes a predicate with `@[some_law "..."]`. For example,
this predicate checks the actual type supplied to the proof.

```lean
import SomeLang
open SomeLang

@[some_law "T: type"]
def Byte (t : Law.TypeBinding) : Prop :=
  t.ty = .int .u8
```

Save the definition as `Types.lean`. A neighboring some-lang file can
write `import law ./Types as types;` and `prove types::Byte(u8);`.
The compiler checks the declared parameter list against the Lean
definition. Each binder must be explicit. The result must be `Prop`.
The [law API](../../../lean/SomeLang/Proof/Law.lean) supplies two argument types.

- `Law.TypeBinding` contains the type, its program and the operations
  selected by the declared interface bounds. For `T: Ord`, use
  `t.operation? "cmp"` to obtain the implementation selected for `T`.
- `Law.Operation` contains the selected body, its program, the FFI bindings
  and any closure environment descriptor. For example, the second binder
  of `"T: type, less: fn(&T, &T) -> bool"` receives the actual comparator.
  Two functions with the same signature may have different bodies.

`Operation.Returns` uses a fresh entry and covers all legal, fair schedules
and all foreign choices. A closure also quantifies over its admissible
captures. A theorem about a fresh entry alone cannot justify replacing a
call in a live heap. That step needs a [call theorem](#157-reuse-a-theorem)
that accounts for the state and preserves the caller's pending checks.

The import selects the module that defines the predicate. Only explicitly
exported laws in that module enter the proof namespace. Imported law
modules cannot install trusted FFI refinements.

| Source | Definition file |
| --- | --- |
| `import law ./Types;` | `Types.lean` beside the source |
| `import law ../Proof/Order as ord;` | `../Proof/Order.lean` relative to the source |
| `import law /algorithm/Order as ord;` | [`std/algorithm/Proof/Order.lean`](../../../std/algorithm/Proof/Order.lean) |
| `import law gauge/Order as ord;` | `Proof/Order.lean` beside the package export `gauge` |

A library can use `export import law` to re-export a module. It can also
export a combination of private imports. Clients of that library can
refer to the combination with the usual module alias.

```text
import law /algorithm/Order as ord;

export law Ascending(T: type, less: fn(&T, &T) -> bool) =
    ord::AcceptsSmaller(T, less) + ord::RejectsEqualOrLarger(T, less);
```

The compiler expands the conjunction in source order. If two members
include the same law on the same arguments, the conjunction contains
that application once. The combination defines a predicate.
`prove Ascending(u8, asc);` asks for
a theorem covering both results. The [standard combinations](../../../std/algorithm/README.md#comparison-laws)
also include strict weak ordering and equivalence. The
[ordering example](../../../examples/ordering.lang) and its
[companion](../../../examples/ordering.lean) prove ascending order for every
pair of bytes. The proof reuses this result to establish the strict weak
order laws. A separate goal checks one call to the sorter.

A standalone Lean file can import `SomeLang.Std` to use the
[comparison theorems](../../../std/algorithm/Algorithm.lean). For a source
goal, the compiler loads the selected law modules automatically. Run
`some-lang proof list` to inspect the fixed parameters, the premises
and the definitions of the selected laws.

Mark a Lean theorem with `@[some_contract]` to offer the theorem to
`some_auto`. The tactic can build a conjunction from separate proofs or
use a member of a proved conjunction. Each use must still match the
bound program and discharge the original premises.

### Conditional proofs and generic functions

Within `prove f`, the type and callable parameter names refer to the
signature of `f`. Put all `given` clauses before the goals. Each clause
adds the corresponding law predicates as hypotheses of each theorem in
that block. A composite supplies one hypothesis per member. The generated
proposition fixes the hypotheses. A hand-written theorem with extra
premises fails the kernel type comparison.

```text
fn check_sort<T: Ord + alg::swap>(xs: &mut [T], less: fn(&T, &T) -> bool) -> void {
    alg::sort_by(&mut *xs, move less);
    #sorted assert check_sorted(&*xs);
}

prove check_sort {
    given Ascending(T, less);
    reach #sorted;
    holds #sorted;
}
```

This block asks whether the given property suffices for the two goals.
The function uses `/algorithm` as `alg` and the ordinary
[`check_sorted` function](../../../examples/ordering.lang). An early abort in
`sort_by` violates `reach`. If `check_sorted` aborts or returns `false`,
the execution violates `holds`.

The example states a question. `Ascending` alone gives too little
information for a general sort proof. It specifies fresh comparisons.
An earlier call can change shared state. The predicate also leaves
`T`'s `cmp` and `swap` implementations unrestricted. A proof that depends
on these operations needs their behavior in the running program.

To use a conditional theorem, prove all its premises for the selected
implementation. Contradictory premises make the theorem unusable. A
program proof cannot introduce a `given`.

The [departure example](../../../examples/earliest.lang) combines two
[laws about live calls](../../../examples/Proof/Compare.lean). Its
[proof](../../../examples/earliest.lean) uses `given ByTime(less);` to check
the comparison inside `min_by`. A separate program goal checks the call
from `main` without this premise. The [callback test](../../../lean/Tests/assertions/dispatch_law.lean)
uses the same laws for a direct call.

The compiler builds a separate proof instance and resolves its operations
through the ordinary interface registry. Generic goals quantify over a
[family of MIR programs](../../../lean/SomeLang/Proof/Family.lean). An instance
supplies the remaining type layouts, compatible operation bodies, and
capture layouts. The entry and the bodies of its ordinary helpers retain
their instructions. The same instance supplies the arguments of all the
laws and the program of the conclusion. The independent input domain must
be inhabited. Each goal must establish initialization and the required
property under the runtime semantics.

An explicit interface bound such as `T: Ord` leaves its required operation
open. If an internal call selects different helpers by a marker such as
`Copy`, each distinct program needs its own theorem. The compiler checks
all cases of interface selection. It merges cases only if the program,
bindings, premises and goals agree. For the sorter above, the two cases
select different partition and small-sort implementations.

Two callback arguments with the same signature can select different
implementations. The independent entry fixes each argument's initial
callback tag. A later assignment can still change the callback. To
inspect an open proof in Lean, use the names below with its generated
prefix in place of `root`.

| Name | Value |
| --- | --- |
| `root.family` | Type, method and callback slots of the generic program |
| `root.sites.sorted` | Site number of `#sorted` |
| `root.functions.asc` | Body number of a uniquely named function in the proof graph |
| `root.callbacks.less.body` | Body number of the open comparator |
| `root.callbacks.less.layout`, `root.callbacks.less.tag` | Layout and variant of its environment |

A family can include implementations outside the executable. Its quantifier
ranges over compatible MIR substitutions. Like the rest of MIR capture,
translation of source templates and selection of the operation slots belong
to the compiler's [verification boundary](#159-verification-boundary). Using
a theorem for a concrete caller still requires matching the actual graph
and execution context. Use `proof list` to distinguish a family from one
specialization. Use `#print` on the generated label in Lean to inspect the
exact type.

## 15.3 Independent entries

`prove f { ... }` starts a separate invocation of `f`, even if no
executable calls it. The compiler [captures the root](../../../src/lean/proof/roots/declarations.rs)
and its callees. `Runtime.init` starts one task with fresh storage and
empty external history. The proof covers all independent inputs and
permitted external choices. The function can create additional tasks.

The same marker can have both program and independent goals. Both use
`Runtime.step`. The entry determines which arguments, owners and other
tasks can reach the marker.

| | `prove { ... }` | `prove f { ... }` |
| --- | --- | --- |
| Starting point | The selected executable | A fresh invocation of `f` |
| Inputs to `f` | Values and storage supplied by callers in this program | All independent inputs admitted by the signature and preconditions |
| `holds` | Every visit to `f#ok` | Every visit to `#ok` from this entry, including recursive calls |
| `reach` | A visit in any invocation on each fair execution | A visit in the initial invocation on each fair execution for each admitted input |

A recursive call cannot discharge a `reach` goal for the initial invocation.
In a calling program, a different task can abort before a worker runs.
The [Lean counterexample](../../../lean/Tests/AssertionScope.lean) proves
that the worker reaches its marker when run alone and that the program
can miss it.

### Input storage and aliasing

**Every reference in an independent input gets separate backing storage.**
The [input predicate](../../../lean/SomeLang/Runtime/Assertion.lean) quantifies
over values that match the parameter types and layouts. The
[allocator](../../../lean/SomeLang/Runtime/Storage.lean) constructs a fresh
referent for each reference, including those inside a record or a
closure. This also applies to the fresh calls in `Law.Operation.Returns`.

| Argument pair | An ordinary caller can supply | Independent inputs cover |
| --- | --- | --- |
| `&T` and `&T` | Two references to one value or two distinct values | Distinct storage, even for equal values |
| `&[T]` and `&[T]` | Overlapping windows into one array | Two separate buffers |
| `&mut [T]` and `&[T]` | Disjoint windows of the same array | Two separate buffers |
| Two `&mut [T]` | The two halves of `split_at` | Two separate buffers |

Exclusive access prevents conflicting access to a region. It does not
imply that two regions have different allocations. A precondition can
filter the constructed inputs. It cannot introduce a missing alias.

The following program passes the same element values to `can_join`
twice. [`recombine_slices`](03-collections.md#33-partitioning-non-overlapping-writable-regions)
can join the adjacent halves of one allocation. It rejects two separate
allocations. Both checks use the executable entry so that the proof
observes the actual arguments.

```some-lang main.lang
fn can_join(left: &mut [u8], right: &mut [u8]) -> bool {
    match (recombine_slices(move left, move right)) {
        Result::Ok(all) => { drop all; true },
        Result::Err((a, b)) => { drop a; drop b; false },
    }
}

fn main() -> void {
    let @data: [u8; 2] = [1, 2];
    let (left, right) = split_at(&mut data[..], 1);
    #joined assert can_join(move left, move right);

    let @a: [u8; 1] = [1];
    let @b: [u8; 1] = [2];
    #separate assert !can_join(&mut a[..], &mut b[..]);
}

prove {
    holds main#joined;
    holds main#separate;
}
```

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- main.lang:11:5
-- #joined assert can_join(move left, move right)
-- fn main() -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt main.program main.program.body 0
theorem main.program.assertion_joined_proof : main.program.assertion_joined := by
  some_auto

-- main.lang:15:5
-- #separate assert !can_join(&mut a[..], &mut b[..])
-- fn main() -> void
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt main.program main.program.body 1
theorem main.program.assertion_separate_proof : main.program.assertion_separate := by
  some_auto
```

```output
```

An independent proof of `can_join` alone covers only the second storage
arrangement. To check a shared arrangement without an executable,
select an ordinary wrapper as the independent entry. Build the views
inside the wrapper. Construct owners of live tasks, generators and
foreign handles there as well.

A proof about an independent invocation gives no general guarantee about
a call in an existing heap. Reuse at a call site needs a theorem that
accounts for the caller's state, including aliases and other tasks.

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
exclude every input. An independent proof does not establish that any input passes.

A [reach theorem](../../../lean/SomeLang/Runtime/Assertion/Scope.lean) uses
`Runtime.ReachHoldsAt` with `none` for the executable, or `some guards`
for an independent entry. The latter lists the initial precondition sites.
For each legal, fair execution the theorem supplies a finite visit or a
permitted rejection. A return, abort, deadlock or infinite loop before the
marker cannot establish a visit. Reaching a marker once says nothing
about later iterations or subsequent code. Place a marker after a call
to require that the call return. The `With` forms of both predicates
quantify over the selected external bindings.

## 15.4 Require a proof

Save the program as `main.lang` in an empty directory.

```some-lang main.lang
fn successor(value: u8) -> u8 {
    if (value == 255) { return value; }
    #larger assert value + 1 > value;
    value + 1
}

fn main() -> void {
    if (successor(41) != 42 || successor(255) != 255) { abort(); }
}

prove {
    holds successor#larger;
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
-- #larger assert value + 1 > value
-- fn successor(value: u8) -> u8
-- Cover all legal schedules from main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt successor.program successor.program.body 0
theorem successor.program.assertion_larger_proof : successor.program.assertion_larger := by
  some_auto
```

Keep the generated theorem name and type when replacing `some_auto`
with a handwritten proof. The compiler rejects a proof that adds a
premise or changes the claim.

Check the proof. Run the program with each interpreter. The last
command builds an executable and requires the native backend.

```sh
some-lang check main.lang
some-lang run --interpreter rust main.lang
some-lang run --interpreter lean main.lang
some-lang build main.lang -o app
```

Both runs finish without output.

```output
```

In `main.lean`, `import SomeLang` loads the runtime and proof tools.
`some_lang assertions` makes the generated definitions available in the
[editor](../../../lean/README.md#lean-in-vs-code). To inspect the claim,
append these commands to `main.lean`.

```lean
#print successor.program.assertion_larger
#reduce successor.program.entry
#reduce successor.program.body
#reduce successor.program.sites.larger
```

Run `some-lang check main.lean`. The compiler prints the proposition
and the three indices.

```text
def successor.program.assertion_larger : Prop :=
Runtime.AssertionHoldsAt successor.program 1 0 FFI.World.empty
0
1
0
```

Execution starts in `main` (entry 0). Lean checks visits to `#larger`
(site 0) in `successor` (body 1). `FFI.World.empty` supplies the initial
external state. Use the generated names in proofs. The indices can
change after a source edit. Remove the inspection commands.

Add `reach successor#larger;` to the existing `prove` block.
Run `some-lang proof add main.lang` to append the missing theorem.
Run `some-lang check main.lang`. **Both program goals pass.**
The call with 41 reaches the assertion and finishes it with `true`.
The call with 255 returns before the assertion. One visit suffices
for `reach`, and the only visit satisfies `holds`.

### Check every function input

Remove `|| successor(255) != 255` from `main`. Keep the guard in
`successor` and both program goals. Add this independent declaration.

```text
prove successor {
    holds #larger;
    reach #larger;
}
```

Run `some-lang proof add main.lang` to generate the independent proofs.
Run `some-lang check main.lang`. The compiler reports `P002` for
`successor.independent.reach_larger`. Although `main` now calls only
`successor(41)`, the independent entry still admits all 256 bytes.
For 255 the guard returns early. Removing the guard would make the
addition overflow inside the assertion and violate `holds`.

Add `requires(value < 255)` after the return type of `successor`.
Run `some-lang proof add main.lang` again. The compiler adds two
precondition theorems. Run `some-lang check main.lang`. All six goals
pass. The program must establish the precondition at each call.
The independent entry can reject 255 because its precondition evaluates
to `false`. The precondition now occupies site 0 and `#larger` moves
to site 1.

After an edit, `proof list` and `proof add` can flag a change in the source,
location or proof context recorded by the generated comments. Both
commands preserve existing proof bodies. Run `some-lang check` to verify
the current propositions. See [proof templates](../../../docs/cli.md#proof-templates).

### Meaning of a visit

At each visit to `#ok assert expr;`, the evaluation must finish with
`true` in the same invocation. A recursive call cannot complete an
outer invocation's check. The table shows what each program goal
requires on a single execution with at most one visit.

| Execution | `reach` | `holds` |
| --- | --- | --- |
| The function returns, aborts or loops forever before the marker. | Fails | Passes |
| The addition overflows inside the assertion. | Passes | Fails |
| The expression returns `false` or never finishes. | Passes | Fails |
| The expression returns `true` and the program then aborts. | Passes | Passes |

Each later visit creates a new obligation. The same rules apply to
internal faults and to a stop in a
[trusted FFI shadow](../../../docs/lean-ffi.md#review-the-trust-boundary).

With several tasks, the [visit rule](../../../lean/SomeLang/Runtime/Assertion.lean)
covers every state reachable by a finite sequence of legal scheduling
choices. From each start, the assertion must finish with `true` under
every weakly fair continuation. [Weak fairness](../../../lean/SomeLang/Runtime/Trace.lean)
requires a task that stays runnable to run eventually. The rule also
covers the default scheduler after any finite sequence of legal choices.

`AssertionHoldsAt.atRun` specializes a proof to one state on the default
schedule. The [evaluation rule](../../../lean/SomeLang/Runtime/Assertion/Evaluation.lean)
checks that visit up to the first matching result. If the result is
`some value`, the remaining goal is `value = true`. The rule uses the
same MIR for literals, local reads, arithmetic and calls. An entry
theorem can prove which starts are reachable and leave an
`Accepted` premise at each start. In that case `some_auto` checks only
the expression at each state. A proof for one state alone cannot cover
all visits.

[Runtime safety](../../../lean/SomeLang/Runtime/Safety.lean) is a separate
property. An assertion theorem does not prove `Runtime.ValidStep` or
`Runtime.ValidExecution`.

The expression has the usual ownership and evaluation rules. The assertion
has type `void`. The compiler preserves the expression and its effects.
The [short-circuit example](../../../lean/Tests/assertions/effects.lang) updates a
counter in the left operand of `||`. The [second proof](../../../lean/Tests/assertions/effects.lean)
establishes that the counter is 1. The right operand never runs.

### Choose a proof method

Try `some_auto` first. The [counting example](../../../lean/Tests/assertions/loop.lang)
uses it for two concrete calls. The [independent proof](../../../lean/Tests/assertions/loop.lean)
applies an induction theorem for all signed 64-bit inputs.
The tactic reuses proved guards and integer bounds on each path.
If the local rules leave a goal open, `some_auto` can ask
[cvc5](../../../docs/cli.md#toolchain) to solve it. Lean checks the
reconstructed proof. See [automatic proof search](../../../lean/README.md#automatic-proof-search)
for solver selection and limits.

`some_auto` can [slice an assertion proof](../../../lean/SomeLang/Proof/Assertion/Slice.lean).
It follows the dependencies of the selected result backward through MIR.
For an unused calculation, the proof can quantify over every replacement
result. It retains the operand reads, destination effects, cleanup and
scheduling. An incorrect dependency estimate can make this stronger
claim fail. In that case the tactic retries the precise operations.
If a wrapper forwards a result, the analysis follows the caller's return
slot until it finds a use or a discarded value.
Use `mir_slice` to run only the built-in slice rules and a bounded scan
without case splits.

After a result, a [control-flow invariant](../../../lean/SomeLang/Runtime/Assertion/Suffix.lean)
can exclude every future visit. The same check applies when a branch
skips the assertion block. It checks the actual stack and the possible
targets of calls, callbacks and destructors. An edge back to the site
prevents this shortcut. If one branch satisfies the invariant, the tactic
can check the other branch for every guard value. The [branch rule](../../../lean/SomeLang/Runtime/Assertion/Branch.lean)
preserves the guard read and the jump. Unsupported transitions, including
task and generator transfers, use the ordinary search.

`mir_assert` searches legal schedules. The default bound is 256 steps
per path or 1,536 for a goal that quantifies over external oracles. The `AssertionHoldsAt.ofScan` rule
requires each path to stop with no pending evaluation of the selected site.
The scan accepts any stop when there is no pending evaluation. The scan
rejects every stop while an evaluation is pending.
Use `mir_assert fuel 512` to increase the bound.

If the search reaches the bound, the tactic can try a
[cycle proof](../../../lean/SomeLang/Runtime/Assertion/Cycle.lean). Each step
must have a single runnable task. Lean checks that the entire machine
state repeats with no assertion pending at the cut. The same instruction
with a different counter value cannot establish a cycle. The proposition
itself has no step bound.

For an independent entry, `some_auto` and `mir_assert` support symbolic
Boolean and integer parameters. A handwritten proof can cover independent
reference inputs. To check aliases or live task handles, construct them
inside the entry function. See [input storage and aliasing](#input-storage-and-aliasing).
Use `Runtime.Assertion.Visits.ofInvariant` for a proof by induction.
A timeout leaves the obligation open.

The [counter proofs](../../../lean/Examples/Count.lean) cover all signed
64-bit inputs without a fixed bound on the number of iterations.
For `holds`, `some_auto` can infer a monotone integer counter and a fixed
stride. A sample run proposes a loop header. Lean checks the entry,
iteration and exit on symbolic inputs. Each back edge must reach the
proposed state with no unfinished evaluation. The step bound limits the
search for a header and the exit scan. The loop can repeat any number
of times. If the proposal fails, the tactic tries the ordinary scan.

For a `Returns` contract that specifies the final counter value,
`some_auto` also proves that each iteration reduces the distance to
that value. It uses `mir_step` to check finite execution segments.
Each equation includes the complete heap and stack. In the countdown
example a negative counter never changes. The return proof needs the
premise `0 ≤ n`.

| Case | Binding |
| --- | --- |
| [Call to a function with an atomic reference](../../../lean/Tests/assertions/atomic.lean) | `exchange.program` denotes the calling program. `exchange.program.body` selects the callee. |
| [Generic call](../../../lean/Tests/assertions/generic.lean) | One instance uses `once.program`. Multiple instances use `checked.program.instance0`, `checked.program.instance1` and so on. |
| [Closures](../../../lean/Tests/assertions/closure.lean) | Use `main#incremented` to select the marker inside the closure declared in `main`. |
| [Generator](../../../lean/Tests/assertions/generator.lean) | The graph retains each suspended frame. |
| [Task](../../../lean/Tests/assertions/task.lean) | The proof includes the cases where the parent waits and where the child finishes first. |

Use the same executable entry for template generation and verification.
The graph can include a call in an unreachable branch. A program goal
for such a call still needs a theorem. If the graph has no concrete
instance of the selected body, the compiler reports `P002`. Provide a
calling program for library goals that select the executable entry.
A library with only independent goals, law applications or explicit
function contracts can use `some-lang check lib.lean` without an executable.

## 15.5 Prove a separate function contract

A proof file can specify a return value, abort reason or other property
without adding an assertion to the source. The compiler checks the file
when the selected entry includes the module in its proof scope.
Use `some_lang` in Lean to select the function. This command asks the
driver for the already compiled body.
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
[compiler tests](../../../lean/Tests/Compiler.lean) load the byte sweep and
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
| `swapTokens.layouts.Token` | Layout of the noncopyable record in [Tokens](../../../lean/Examples/Contracts/Algorithm/Tokens.lean) |
| `swapEnds.resultLayout` | Array result in [Disjoint](../../../lean/Examples/Disjoint.lean) |
| `reverseBytes.functions.reverse.loop0` | Loop in a captured callee |
| `reverseBytes.functions.reverse.locals.n` | Slot of the callee's binding `n` |
| `counter.functions.closure0.layout` | Layout of the closure environment |
| `counter.functions.closure0.tag` | Implementation tag in that layout |

The function table can contain two instances with the same source
name. For example, the [overload test](../../../lean/Tests/Names.lean) calls
`algorithm::swap` for both copyable and noncopyable elements. Each
instance has a separate body index. Use the caller as the proof entry
when a source name alone cannot select an instance.

### State a result

The [entry contracts](../../../lean/SomeLang/Proof/Result.lean) use the
default scheduler, fresh inputs and the default foreign world. Quantify
over inputs in the theorem. For example, the [arithmetic proofs](../../../lean/Examples/Arithmetic.lean)
give range assumptions for each input.

| Statement | Requirement |
| --- | --- |
| `Returns p args v updates` | The entry returns `v`. Each exclusive argument has the stated final slot, in parameter order. |
| `Aborts p args reason` | Execution stops with the specified abort reason. |
| `Total p args post` | Initialization succeeds. Execution terminates with an observable outcome that satisfies `post`. |
| `Safe p args post` | Initialization succeeds. Each finite run that stops has an observable outcome that satisfies `post`. |

`mir_vcg` checks up to 256 steps. `mir_vcg fuel 512` changes the
bound. A timeout cannot establish `Safe`. See the [loop example](../../../lean/Tests/Proof.lean)
for a safety proof by induction over the step count.

## 15.6 Precompute and reuse proofs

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
theorems. The kernel checks them before publication. Theorems that use
local native decisions take the results as explicit premises. On reuse
the host binds the current MIR, resolves the foreign specifications and
matches every proposition against the imported theorems. The host
recomputes the native decisions. The kernel checks the applications and
the host audits their dependencies. A cache hit does not suppress program
execution or any C call at run time.

The standard `some_lang assertions` template uses this cache automatically
with the bundled SDK. The file can contain comments and a `some_auto`
fuel bound. For an existing proof file, `proof list` and `proof add`
can read a matching certificate. Neither command publishes a certificate.

For a file with handwritten proofs, use `some_lang assertions cached` as
the first command after the imports. The [partition example](../../../examples/shards.lean)
uses this form. The compiler can reuse a theorem of the form
`theorem f.program.assertion_ok_proof : f.program.assertion_ok := by ...` at its original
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

## 15.7 Reuse a theorem

Mark an entry theorem with `@[some_contract]` to make it available
to `some_auto` in the current scope and in modules that import it.
The tactic checks the program, arguments, result and all premises.
A failed premise leaves the original goal available to the next
candidate. The [reuse example](../../../lean/Examples/Reuse.lean) applies
imported theorems with a zero execution budget.

A call in another program can access its caller's heap, loans,
other tasks and external history. For that case, register a
[call summary](../../../lean/SomeLang/Runtime/Assertion/Summary.lean)
with `@[some_contract "module::function"]`. The source name
selects candidates. Each summary must prove a call on the actual
runtime states. The proof must account for every legal dispatch and
return to the original caller without crossing a visit to the
selected site. The continuation keeps every unfinished evaluation.

A theorem can instead prove that the rest of a region cannot visit the
site. The [region rules](../../../lean/SomeLang/Runtime/Assertion/Region.lean)
require every legal dispatch in the region to skip the selected markers.
A stopped path has no successor. Every normal exit leaves a proof
obligation for the caller. A `TerminalSummary` has no such
exits. The tactic can use it only when no evaluation is pending.
A wait or abort during the evaluation of the assertion still requires
a proof of completion.

A [`FrameSummary`](../../../lean/SomeLang/Runtime/Assertion/Frame.lean) can
describe a family of possible successors. Its checker receives the
current body index and the full runtime state. Its theorem must cover
all visits from that state if the caller proves the continuation for
every running successor in the family. The rule requires an inhabited
result type and no pending evaluation. A library can register the
theorem under the source name of the body that contains the instruction.
See the [example with an abstract reply](../../../lean/Tests/Slice.lean).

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
[package tests](../../../tests/proof_targets.rs) for both cases.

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
    #ordered assert data[0] == 2 && data[1] == 9;
}

prove { holds main#ordered; }
```

The generated proof needs no additional import.

```lean main.lean
import SomeLang

some_lang assertions

open SomeLang SomeLang.Proof

-- main.lang:6:5
-- #ordered assert data[0] == 2 && data[1] == 9
-- fn main::main() -> void
-- Cover all legal schedules from main::main.
-- At each visit, the assertion must finish with true.
-- Prove Runtime.AssertionHoldsAt main.program main.program.body 0
theorem main.program.assertion_ordered_proof : main.program.assertion_ordered := by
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

The [sorting summaries](../../../std/algorithm/Proof/Calls.lean) check the
actual execution and read the original slice cells before and after
the call. The default key accepts only integer slices and orders the
integers by value. The checker requires an ordered permutation. For `stable_sort_by` it also checks
that each key retains its complete input subsequence. The
[stability proof](../../../std/algorithm/Proof/Stability.lean) assigns input
indices to the output in increasing order within each key. The indices
distinguish occurrences of a value. They do not track allocation identities.

For a different order, supply a `SortKey` and pass
the corresponding theorem to the tactic. For example, use
`some_auto using [checkedSort myKey 4096 true]`. The
[custom key example](../../../lean/Tests/assertions/stable_key.lean) orders
records by their first byte. The two records have equal keys and
distinct tags. The tags must stay in their original order.

Each successful summary costs one caller step. A separate budget allows
2,048 steps for `sort_by` and 4,096 steps for `stable_sort_by`. A step can
use the precomputed [depth loop](../../../std/algorithm/Proof/DepthLimit.lean)
or [midpoint loop](../../../std/algorithm/Proof/NodePower.lean). The checker
matches the MIR instructions, slots, loans and scheduler state. It can
then advance the entire loop. Other instructions, including effects of
the comparator, still use the ordinary runtime. Failure to match leaves
the original instructions available to the checker.

The [pair examples](../../../lean/Examples/Contracts/README.md#sorting)
precompute the entire call for two specific wrapper layouts. They cover
all byte keys and any continuation blocks after the call. Each wrapper
must have the same setup, comparator and storage layout as its theorem.
The public list theorems and these runtime theorems have different input
domains. The `prove` declaration selects the entry for each source goal.

## 15.8 Use the full runtime

The [concrete machine](../../../lean/SomeLang/Runtime/Step.lean) uses allocation,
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

The [scheduler](../../../lean/SomeLang/Runtime/Scheduler.lean) keeps a queue of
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
ownership analysis. The [Lean adapter](../../../lean/SomeLang/Runtime/Foreign.lean) uses
the ABI and a separate Lean specification. By default, a foreign call
can return any legal value, modify writable buffers, invoke callbacks,
wait or stop. The generated proposition quantifies over a sequence of
choices for these interactions.

For a C declaration in `device.lang`, place the shadow in
`device.ffi.lean`. The compiler loads this companion automatically.
For instance, the [descriptor declarations](../../../std/runtime/task_abi.lang)
have [adjacent shadows](../../../std/runtime/task_abi.ffi.lean) for reads,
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
selected program. See [FFI proofs](../../../docs/lean-ffi.md) for shadow implementations,
allowed effects and progress requirements.

The MIR proof uses the shadow. To execute external calls, including
standard output, use the Rust interpreter or a native build. The Lean
interpreter rejects external implementations and expansion services.

## 15.9 Verification boundary

1. The [driver](../../../src/driver.rs) expands the source, resolves declarations,
   lowers the program and checks ownership. The compiler retains each
   assertion's start, Boolean operand, site number and source span.
2. The [graph builder](../../../src/lean/capture.rs) follows calls, closure targets,
   generator frames and destructors. It supplies concrete type arguments.
   [Lean constructors](../../../lean/SomeLang/Compiler/Bridge.lean) build an
   in-memory graph. No Lean proof calls the Rust compiler.
3. The driver binds each source assertion to its body in the executable
   graph. A function binding changes the entry and captures the functions
   that it can call. The same runtime executes both graphs. A checked
   call summary must justify its result in the original calling context.
4. The [embedded frontend](../../../lean/SomeLang/Host/Frontend.lean) creates
   ordinary Lean definitions. It replays new declarations in the kernel.
   It checks each required theorem against the complete generated type.
   The [audit](../../../lean/SomeLang/Audit.lean) accepts `propext`,
   `Classical.choice` and `Quot.sound`. By default it also rechecks and
   accepts Lean native decisions. These computations depend on the Lean
   compiler and runtime. Set `SOME_PROOF_NATIVE_DECIDE=0` for
   [kernel-only checking](../../../docs/cli.md#native-proof-decisions).
   Both policies reject `sorry` and unverified solver answers.
5. A successful check records the assertions and preconditions proved
   for this executable. Both interpreters retain the runtime checks.
   With `-g`, the [native backend](../../../docs/cli.md#native-assertion-code)
   also emits runtime checks. Without `-g`, it emits `llvm.assume` for
   each proved condition and omits its failure branch. The expression
   keeps its side effects. An independent proof or a `reach` goal alone
   cannot remove a check.

The [execution comparisons](../../../src/lean/compare/tests.rs) compare Rust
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

[Previous chapter](14-services.md) · [Back to contents](../SKILL.md)
