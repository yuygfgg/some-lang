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
The [counter example](Examples/Count.lean) uses `mir_step` and induction
to cover all loop lengths and all legal signed inputs.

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
type and the class lookup API. Lake links Crush into the host library.
The default SMT backend uses the `z3` executable on `PATH`.
