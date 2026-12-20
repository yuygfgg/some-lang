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

Run `some-lang proof init main.lang` to generate a companion file for
the assertions in a new module. Use `some-lang proof add main.lang`
after adding sites. Run `some-lang check main.lang` to verify the generated
`by some_auto` proofs. The same tactic accepts a loop plan or a list
of callee contracts. See [automatic proof search](../skills/some-lang/references/15-proofs.md#automatic-proof-search).
See [proof templates](../docs/cli.md#proof-templates) for project entries.

Start with [Chapter 15](../skills/some-lang/references/15-proofs.md).
Use the [proof guide](../docs/lean-mir.md) for the exact propositions and
the limits of each proof method.

| Source | Proof | Property |
| --- | --- | --- |
| [Scalar](Tests/assertions/scalar.lang) | [Scalar proof](Tests/assertions/scalar.lean) | A guarded increment increases any byte. |
| [Loop](Tests/assertions/loop.lang) | [Loop proof](Tests/assertions/loop.lean) | Each iteration starts with an index inside its bounds. |
| [Generic](Tests/assertions/generic.lang) | [Concrete instances](Tests/assertions/generic.lean) | Every instantiated body meets its obligation. |
| [Closure](Tests/assertions/closure.lang) | [Closure proof](Tests/assertions/closure.lean) | Calls share a mutable capture. |
| [Generator](Tests/assertions/generator.lang) | [Generator proof](Tests/assertions/generator.lean) | A second resume uses the suspended frame. |
| [Atomic](Tests/assertions/atomic.lang) | [Atomic proof](Tests/assertions/atomic.lean) | An exchange returns the old value from the caller's atomic. |
| [Task](Tests/assertions/task.lang) | [Task proof](Tests/assertions/task.lean) | The join returns true for each allowed schedule. |

For standalone contracts, see [manual execution](Examples/Manual.lean),
[cutpoints and recursion](Examples/Count.lean), [exclusive updates](Examples/Arrays.lean),
[owner moves](Examples/Owned.lean), [nested storage](Examples/Nested.lean)
and [floating point](Examples/Floating.lean).

## Lean in VS Code

1. Open the repository root in VS Code.
2. Install the recommended **Lean 4** extension.
3. Run **Tasks: Run Task** from the Command Palette.
4. Select **some-lang: Build Lean proofs and check examples**.
5. Open [the loop proof](Tests/assertions/loop.lean).
6. Hover over `count.assertion0` to inspect the generated proposition.

The [root Lake project](../lakefile.lean) and the
[compiler package](lakefile.lean) use the same library. This makes
`SomeLang` available to proof files under both `lean/` and `std/`.
If a window was open before you built the library, run **Restart Server**
from the Lean 4 commands in the Command Palette.

After a source change, run **some-lang: Check current source or proof**.
To append missing theorems, run **some-lang: Create or update Lean proofs**
with the saved `.lang` file active.
For an assertion file, put `some_lang assertions` after `import SomeLang`.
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

The [standard library index](SomeLang/Std/README.md) links each theorem to
its module. The compiler checks a library's proofs when the source imports
that library. The first check can take several minutes. The second command
also checks the examples, the proof audit and the Lean tests. The Rust tests
compare executions on selected inputs.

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
