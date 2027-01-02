# Lean in the some-lang compiler

The [Rust driver](../src/driver.rs) hosts Lean. The compiler passes concrete
MIR to [Lean constructors](SomeLang/Compiler/Bridge.lean) in memory. The
[interpreter](SomeLang/Runtime/Step.lean) executes the graph. The
[frontend](SomeLang/Host/Frontend.lean) makes that graph available to proofs.
Neither operation requires an export file.

## Quick start

Install the [compiler prerequisites](../docs/cli.md#toolchain).
Elan selects the version in [lean-toolchain](lean-toolchain).
Run these commands from the repository root.

```sh
cargo build --release --locked --no-default-features
export PATH="$PWD/target/release:$PATH"
some-lang check lean/Tests/assertions/scalar.lang
some-lang run --interpreter lean lean/Tests/assertions/effects.lang
some-lang run --interpreter rust lean/Tests/assertions/effects.lang
```

The commands succeed without program output. Both runs check the same
[proof](Tests/assertions/effects.lean). A short-circuit expression calls a
function once. The next assertion checks the resulting state.

Use trusted sources. Transformations, C dependencies and Lean commands can
execute code on the build machine.

## Write a proof

Standalone source files require proofs. In a project or a library, set
`check = true` in `[proof.entries.NAME]` for each verification entry.
Other entries still execute the assertions. See the
[entry settings](../docs/cli.md#select-proofs-for-an-entry) to check
dependencies or control automatic theorem imports.

Write `#ok assert condition;` at the check. Write `prove { holds f#ok; }`
to check each visit from the executable entry. The expression must finish
with `true` in the same invocation. The compiler binds `f.program.entry`
to the executable entry and `f.program.body` to the target body.

Use `prove f { reach #ok; holds #ok; }` to check an independent invocation.
Each input reference has its own backing storage. `requires` clauses can
restrict the initial inputs. See [proof scopes](../skills/some-lang/references/15-proofs.md#153-independent-entries)
and the [partition example](../examples/shards.lang).

The [comparison laws](../std/algorithm/README.md#comparison-laws) use
`@[some_law]` to export predicates. The [some-lang module](../std/algorithm/laws.lang)
combines them. Use `prove` to require a theorem or `given` to supply a
premise in an independent proof. For a standalone Lean file, use
`import SomeLang.Std` to load the [SDK index](../std/algorithm/Algorithm.lean).

1. Run `some-lang proof init main.lang` to create companion files for
   proof goals and external declarations in the entry package.
2. Run `some-lang proof list main.lang` to inspect theorem names, fixed
   parameters, law premises and external assumptions.
3. Run `some-lang check main.lang` to verify the proofs.

Use `some-lang proof add main.lang` after adding goals or external
declarations. The command retains existing proofs and shadows.
Both `add` and `list` flag changes to the source or proof context
recorded in the generated comments. Use `proof show` to compare a
fresh template with the current file.

Only program goals need an executable caller that instantiates the
selected body. A library can check independent goals and laws with
`some-lang check lib.lean`. See [proof templates](../docs/cli.md#proof-templates)
for project entries.

The generated `some_auto` tactic checks legal schedules. It can use
[backward slicing](../skills/some-lang/references/15-proofs.md#choose-a-proof-method) to forget
unused results and exclude paths that cannot visit the site again.
Use `mir_slice` to try the built-in rules without case splits.
Use `mir_assert` to scan the original steps. A
[cycle proof](SomeLang/Runtime/Assertion/Cycle.lean) can cover an infinite
loop when the complete state repeats with no pending check and each step
has a single runnable task. For a separate theorem over every function
input, use an [explicit function binding](../skills/some-lang/references/15-proofs.md#check-every-function-input).
Both entries use `Runtime.step`. The tactic introduces symbolic
integer and Boolean parameters for an explicit function entry.
The [counting example](Examples/Count.lean) uses automatic loop induction
to check an assertion and to prove precise return values.

Use `@[some_contract]` to register an entry theorem or a law theorem.
A [call summary](SomeLang/Runtime/Assertion/Summary.lean) also proves
how a call returns to its caller in the current program. The compiler
loads the SDK summaries for [sort_by](../std/algorithm/Proof/Auto/sort_by.lean)
and [stable_sort_by](../std/algorithm/Proof/Auto/stable_sort_by.lean)
when their functions occur in the assertion graph. `proof list` shows
the available candidates separately from external assumptions.
Libraries can also [publish reusable proofs](../skills/some-lang/references/15-proofs.md#publish-library-theorems)
without requiring clients to check the library's own CLI.

For external calls, the optional `model` block serves ownership analysis.
For a C declaration in `device.lang`, the compiler automatically loads
Lean shadows from `device.ffi.lean`. A generated shadow starts with
`.unknown`, which permits all default ABI behavior. Check the file
directly with `some-lang check device.ffi.lean`. Proof declarations in the
same source module use a separate proof file, `device.lean`.

The SDK supplies shadows for [descriptors](../std/runtime/task_abi.ffi.lean),
[clocks](../std/time/time.ffi.lean) and [process queries](../std/os/os.ffi.lean).
Use `some_lang refine` in the entry's `.ffi.lean` file to override an
imported shadow for the program. A local selection in an assertion
proof takes precedence for that file.
Run `some-lang proof list main.lang` to review the selected assumptions.
See [FFI proofs](../docs/lean-ffi.md) for the trust boundary.

[Chapter 15](../skills/some-lang/references/15-proofs.md) describes each
proposition and the limits of the proof rules. The
[`successor` example](../skills/some-lang/references/15-proofs.md#154-require-a-proof)
shows how to generate and inspect a theorem.

| Source | Proof | Property |
| --- | --- | --- |
| [Scalar](Tests/assertions/scalar.lang) | [Scalar proof](Tests/assertions/scalar.lean) | The call with 41 reaches a true check. The call with 255 returns before the site. |
| [Loop](Tests/assertions/loop.lang) | [Loop proof](Tests/assertions/loop.lean) | The index stays in bounds for every independent input. The program also checks two return values. |
| [Generic](Tests/assertions/generic.lang) | [Concrete instances](Tests/assertions/generic.lean) | Every instantiated body meets its obligation. |
| [Closure](Tests/assertions/closure.lang) | [Closure proof](Tests/assertions/closure.lean) | Calls share a mutable capture. |
| [Generator](Tests/assertions/generator.lang) | [Generator proof](Tests/assertions/generator.lean) | A second resume uses the suspended frame. |
| [Atomic](Tests/assertions/atomic.lang) | [Atomic proof](Tests/assertions/atomic.lean) | An exchange returns the old value from the caller's atomic. |
| [Equality](Tests/assertions/equivalence.lang) | [Type law](Tests/assertions/equivalence.lean) | The selected Boolean equality operation is reflexive, symmetric and transitive. |
| [Comparator](Tests/assertions/dispatch_law.lang) | [Conditional proof](Tests/assertions/dispatch_law.lean) | A live call satisfies an assertion under two explicit premises. |
| [Task](Tests/assertions/task.lang) | [Task proof](Tests/assertions/task.lean) | The join returns true for each allowed schedule. |

For standalone contracts, see [entry theorems](Examples/Manual.lean),
[loops and recursion](Examples/Count.lean), [exclusive updates](Examples/Arrays.lean),
[owner moves](Examples/Owned.lean), [nested storage](Examples/Nested.lean)
and [floating point](Examples/Floating.lean).

## Automatic proof search

For a closed scan with no symbolic inputs or external replies, `some_auto`
can execute the scan with `native_decide`. The tactic skips this step if
the program can spawn a task. The host repeats the decision during the
audit. Set `SOME_PROOF_NATIVE_DECIDE=0` to use kernel reduction for these
scans. A failed decision leaves the runtime diagnostic available.

`some_auto` records each branch decision on the current path. At a
checked integer operation, it can prove facts about the result and
reuse them until the search returns to the parent path. For example,
the [partition proof](../examples/shards.lean) uses the quotient and
remainder of a nonnegative dividend with a positive divisor. The
[arithmetic rules](SomeLang/Proof/Tactic/Arithmetic.lean) check the
premises against the current inputs and guards.

When a precise scan finds a failure, the tactic first tries to derive a
contradiction locally. It can then ask Crush to refute the path. Only a
proof of the contradiction lets the scan discard that path. A timeout,
an unknown result or a failed reconstruction leaves the runtime issue
available for diagnosis. Use `mir_assert` or `mir_vcg` for a manual proof
without automatic SMT search.

By default, `some_auto` uses cvc5 for SMT queries. If cvc5 is missing
from `PATH`, the tactic does not try another solver. You can select a
backend explicitly with `crush.backend`. This setting applies to Lean
proof search only. The [scalar checker](../docs/semantics.md#automatic-scalar-analysis)
always uses cvc5 for its solver queries.

| Lean setting | Effect on `some_auto` |
| --- | --- |
| `set_option trace.some_auto true` | Show derived facts, solver attempts and the remaining SMT budget. |
| `set_option crush.backend "none"` | Disable solver calls. The tactic can still use local proof rules. |
| `set_option crush.reconstruct "core"` | Use core-guided proof reconstruction. With cvc5, the default `"auto"` tries CPC replay, core reconstruction and then Alethe replay. |
| `set_option crush.timeout 2` | Set the solver timeout in seconds. The default for automatic search is two seconds. Crush can request a certificate in a separate call. |
| `set_option someLang.proof.smtBudgetMs 5000` | Set the budget for one `some_auto` invocation in milliseconds. Use zero to disable SMT. |

By default, `some_auto` passes `--macros-quant --macros-quant-mode=ground`
to cvc5. This lets the solver eliminate defining equations before it
instantiates quantifiers. An explicit `crush.additionalArgs` setting
replaces these arguments.

The budget counts elapsed time in solver attempts, including translation
and replay. An active attempt can finish after the budget runs out.
Backtracking does not refund time. The runtime step bound still applies
separately. See [native proof decisions](../docs/cli.md#native-proof-decisions)
for the host policy.

For an independent integer entry, `some_auto` can also prove a
[counted loop](SomeLang/Proof/Tactic/Loop.lean) without unrolling every
iteration. A sample run suggests a branch, counter slot and stride. The
proof checks the entire entry state on symbolic inputs. For every counter
in the proposed range, the proof must verify the exit or reach the next
header with no pending assertion. The check compares the whole machine
state. A failed proposal leaves the ordinary scan available. This rule
proves `holds`. It makes no termination or reachability claim.

For a `Returns` goal that gives the final counter value, the tactic
also proves termination. Every iteration must keep the counter between
its initial value and the requested result. The nonzero stride must
decrease the distance to that result. The exit must return the exact
value and updates in the contract.

To time two proofs on the same signed multiplication, install cvc5.
Run the [SMT benchmark](Bench/SMT.lean) from the compiler repository.

```sh
cd lean
lake env lean -j1 -Dtrace.crush.result=true Bench/SMT.lean
```

The first assertion uses interval bounds with SMT disabled. The second
shows that the product of two consecutive integers is nonnegative. The
final checks keep the failure at zero when the lower bound changes to one.

## Lean in VS Code

1. Open the repository root in VS Code.
2. Install the recommended **Lean 4** extension.
3. Run **Tasks: Run Task** from the Command Palette.
4. Select **some-lang: Build Lean proofs and check examples**.
5. Open [the loop proof](Tests/assertions/loop.lean).
6. Hover over `count.independent.assertion_in_range` to inspect the generated proposition.

The [root Lake project](../lakefile.lean) and the
[compiler package](lakefile.lean) use the same library. This makes
`SomeLang` available to proof files in the workspace.
If a window was open before you built the library, run **Restart Server**
from the Lean 4 commands in the Command Palette.

After a source change, run **some-lang: Check current source or proof**.
To append missing theorems, run **some-lang: Create or update Lean proofs**
with the saved `.lang` file active.
Put `some_lang assertions` after the imports and any local FFI refinements.
The compiler makes the generated propositions available to the editor
before it checks your first theorem. Restart the Lean file to reload them.
You can omit the editor command for command-line builds.

The editor reads the last compiled declarations. Ordinary source files
use `.some-build/lean/` next to the proof. Library proofs use their checked
Lean modules. Run `some-lang check` to verify the current source and proof
together. The compiler never takes a proof from the editor cache.

## Check the proof library

```sh
some-lang check --std
some-lang check --proofs
cargo test --release --locked --no-default-features --lib lean::compare
```

The first command prepares the selected SDK's Lean modules. Subsequent
checks load the required modules. The compiler can also reuse complete
assertion theorems from unchanged generated proof files. See
[proof reuse and invalidation](../skills/some-lang/references/15-proofs.md#156-precompute-and-reuse-proofs).
The second command also checks the examples, the proof audit and the
Lean tests. The Rust tests compare Rust and Lean at instruction boundaries
and at exit.

To [time assertion proofs](Bench/Assertions.lean) separately, run these
commands after the build.

```sh
cd lean
LEAN_NUM_THREADS=1 lake env lean Bench/Assertions.lean
```

The three times cover five discarded foreign replies with `mir_assert`,
the same program with `some_auto`, and twenty replies with `some_auto`.
Each call can return one of two values. The assertion checks an independent
local variable. The times exclude module loading. The trace identifies
the proofs that used slicing.

The [example contract index](Examples/Contracts/README.md) links proofs
for `/ascii`, `/bytes` and `/algorithm`. These examples build when you
request them directly or import them in Lean. An ordinary some-lang
import does not load them. To check one group, run
`some-lang check lean/Examples/Contracts/Ascii.lean`.

To check both sorting contracts, run
`some-lang check lean/Examples/Contracts/Algorithm/Sorting.lean`.
The CLI checks independent example modules in separate processes.
Each process uses the same SDK and runs the kernel replay and theorem audit.
The default limit is four jobs or the number of available processors,
whichever is smaller. Set `SOME_PROOF_JOBS=1` to use a single process.
Use a lower limit on machines with little free memory.

For a separate kernel check of a stable merge with equal keys across
two runs, run `some-lang check lean/Examples/Contracts/Algorithm/CheckStable.lean`.
To cover all pairs of byte keys, check
[CheckPair.lean](Examples/Contracts/Algorithm/CheckPair.lean) and
[CheckStablePair.lean](Examples/Contracts/Algorithm/CheckStablePair.lean).
These checks can use several GiB of memory.

For an independent kernel replay after the proof build, run these commands.

```sh
cd lean
lake env leanchecker SomeLang SomeLang.Std Examples
```

## Build files

Cargo builds the interpreter and proof frontend with Lake. Lake stores its
objects in `.lake/build`. The compiler also puts checked proof modules there.
Keep that directory and the Lean toolchain available to the compiler.
Lake inherits `LEAN_NUM_THREADS` from the build environment.

The [Lake project](lakefile.lean) fetches [lean-crush](https://github.com/AD1024/lean-crush)
at a fixed Git revision into `.lake/build/crush`. The
[Lean 4.37 patch](crush-4.37.patch) updates the bit-vector expression
type, a `grind` option and the class lookup API. Lake links Crush into the host library.
The [SMT solver](#automatic-proof-search) runs in a separate process.
