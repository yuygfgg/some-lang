# Command-line reference

Run the [build commands](../README.md#run-your-first-program) first.
The commands on this page use the release compiler from the repository root.

```sh
export PATH="$PWD/target/release:$PATH"
some-lang --help
```

**Use trusted sources.** All commands that process source files can execute
[transformations](meta.md) and their C dependencies on the build machine.

## Toolchain

Cargo uses the [pinned Rust toolchain](../rust-toolchain.toml).
Install [Elan](https://github.com/leanprover/elan), Git and a C compiler.
Cargo runs Lake in [lean/](../lean/) with the [pinned Lean version](../lean/lean-toolchain).
The first build fetches a pinned revision of [lean-crush](https://github.com/AD1024/lean-crush).
Keep the Lean toolchain and `lean/.lake/build` available to the compiler.
Generated executables have no Lean dependency.

Both builds bundle the standard library. The interpreter-only build
requires no LLVM installation. The interpreter needs Clang for C bindings,
including the standard output used by `@(fmt::println)`.

Put [cvc5](https://github.com/cvc5/cvc5/releases/tag/cvc5-1.5.0) on `PATH`.
Run `cvc5 --version` to check the installation. The tested version is 1.5.0.
Both compiler builds run cvc5 as a separate process to check Boolean and
integer constraints, even in projects that disable Lean proofs. The compiler
needs no solver development libraries. Generated programs do not need cvc5.
See the [automatic scalar rules](semantics.md#automatic-scalar-analysis)
for the expressions and control flow that the checker uses.

The Lean tactic `some_auto` also uses cvc5 by default. Lean checks the
proofs that the tactic reconstructs from solver results. If cvc5 is
missing, the tactic does not switch solvers. Local proof rules still
work. An unresolved proof blocks compilation.
See [solver selection and limits](../lean/README.md#automatic-proof-search).

The native backend needs LLVM 23.1 development files, LLVM command-line
tools, and Clang 23. Put `llvm-config` and Clang on `PATH`, or set
`LLVM_SYS_231_PREFIX` to the LLVM directory that contains `bin/llvm-config`
before running Cargo.

| Host | Additional requirements | Native targets |
| --- | --- | --- |
| macOS on Apple silicon or Intel | macOS SDK and LLVM with both targets | `aarch64-apple-darwin`, `x86_64-apple-darwin` |
| x86-64 Linux with glibc | glibc development headers and a system linker | `x86_64-unknown-linux-gnu` |

Packages that use [CMake targets](../skills/some-lang/references/11-ffi.md#116-configuring-a-shim-in-a-project)
require CMake 3.20 or later and a C/C++ toolchain. This includes
[`/fs`](../std/fs/README.md), [`/math`](../std/math/README.md), [`/uuid`](../std/uuid/README.md),
[`/net`](../std/net/README.md), [`/sqlite`](../std/sqlite/README.md),
[`/http`](../std/http/README.md), [`/crypto`](../std/crypto/README.md)
and [`/tls`](../std/tls/README.md).
Keep the `.some-build/` directory beside the executable if the executable
loads shared libraries from the package build.

### Botan for crypto and TLS

Both `run` and `build` use the same C++20 bindings. CMake locates Botan
through its installed package configuration. Use one Botan installation
for both modules. [`/uuid`](../std/uuid/README.md) uses the same
installation through `/crypto`. The SDK includes [llhttp](../std/http/vendor/README.vendor.md)
for HTTP. Programs that only import `/http` or `/net` do not need Botan.

For a small static build, install Ninja and Python 3. Run these commands
from the repository root with `clang++` on your path.

```sh
python3 tools/build-botan.py
export CMAKE_PREFIX_PATH="$PWD/target/botan${CMAKE_PREFIX_PATH:+:$CMAKE_PREFIX_PATH}"
```

The [build script](../tools/build-botan.py) downloads the Botan 3.14.1
source archive and checks its SHA-256 digest before extraction. For an
offline build, pass `--archive /path/to/Botan-3.14.1.tar.xz`. The script
builds for the host CPU and installs in `target/botan`. It enables TLS 1.3,
the system certificate store, SHA-2, HMAC, HKDF and hardware acceleration.
On Linux, configure the system CA bundle before building Botan.

You can also use Botan 3.13 or later in the 3.x series with development
headers and its CMake configuration. See the required modules for
[`/crypto`](../std/crypto/README.md) and [`/tls`](../std/tls/README.md).
The bindings prefer the shared library when the package provides
both forms. Use a current, patched release. The Botan library must
match the target architecture. A shared installation
must also be available when the program runs.

## Commands

| Command | Result |
| --- | --- |
| `some-lang check examples/println.lang` | Check syntax, types, ownership and proofs. |
| `some-lang run examples/println.lang` | Check the program and execute it in the Rust interpreter. |
| `some-lang run --instruction-limit 2000000 examples/row_pipeline.lang` | Allow up to two million interpreter instructions for this run. |
| `some-lang run --interpreter lean lean/Tests/assertions/main.lang` | Check the program and execute pure MIR in the embedded Lean interpreter. |
| `some-lang check lean/Examples/Count.lean` | Check the named Lean file with the compiler's MIR bindings. |
| `some-lang check std/os/os.ffi.lean` | Check the Lean shadows against the C declarations in `std/os/os.lang`. |
| `some-lang proof show lean/Tests/assertions/loop.lang` | Preview [Lean proof templates](#proof-templates) for the selected program. |
| `some-lang check --std` | Build and check the selected SDK's Lean modules. |
| `some-lang check lean/Examples/Contracts.lean` | Check the [example contracts](../lean/Examples/Contracts/README.md) for standard library functions. |
| `some-lang check --proofs` | Check the standard library, proof examples and Lean tests. |
| `some-lang build examples/println.lang -o app` | Check the program and write a native executable. |
| `some-lang dump expanded examples/rule90.lang` | Show the entry module after expansion, before type checking the generated code. |
| `some-lang dump mir examples/println.lang` | Show the lowered intermediate representation. |
| `some-lang dump schema examples/println.lang` | Show the data structures the ownership checker uses, even if ownership analysis fails. |
| `some-lang dump analysis examples/println.lang` | Show ownership analysis results for the entry point. |

The last three dumps can span several megabytes. Redirect standard output
to a file to inspect the results. Diagnostics go to standard error.

An ownership diagnostic can show parameter values that could trigger
the error in the function being checked. These values can differ from
the arguments a caller passes at a particular call site. For example,
the compiler can check the full range of an `i64` parameter even when
the caller passes the constant `1`.
See [Checking a possible counterexample](../skills/some-lang/references/13-projects.md#checking-a-possible-counterexample).

Use `--interpreter rust` or `--interpreter lean` with `run`. The Lean interpreter
supports pure MIR, including generators and tasks. Select Rust for calls to
external functions, including standard output and access to the argument
vector. The Lean interpreter starts a parameterless `main` and uses its
own storage checks. `--no-run-checks` controls the Rust interpreter.

[Project entries](#select-proofs-for-an-entry) opt in to Lean proof
checking. A standalone `.lang` file keeps proof checking enabled.
The compiler checks each [proof file](../skills/some-lang/references/15-proofs.md) in scope, including
files with no assertions. A missing required theorem or an invalid proof
file stops compilation. Lean commands can execute
code on the host. Use trusted projects and proof providers.

### Native proof decisions

By default, the proof checker allows Lean's `native_decide` and
`decide +native`. The checker evaluates the recorded Boolean decision
again. These proofs rely on the Lean compiler, its runtime and the
executable implementations used in the decision.

Set `SOME_PROOF_NATIVE_DECIDE=0` to require proofs that use only
`propext`, `Classical.choice` and `Quot.sound` as axioms.

```sh
SOME_PROOF_NATIVE_DECIDE=0 some-lang check examples/shards.lang
```

The setting applies to the whole process, including imported proof
modules and proof workers. A change of policy invalidates cached proof
modules and selects a separate assertion certificate. Set the variable
to `1` or unset it to restore the default. Both modes reject unfinished
proofs, unverified SMT answers and `bv_decide` axioms. The setting controls
which proofs the compiler accepts. Lean commands can execute host code
in either mode.

### Checked proof modules

Use `some-lang check --std` to build the selected SDK's proof modules
in advance. A custom `--std-root` selects a separate cache for that SDK.
The example contracts for `/ascii`, `/bytes` and `/algorithm` are separate
Lean modules. An ordinary some-lang import does not load them. Import
the relevant `Examples.Contracts` module in Lean to reuse an example.
For assertions, the compiler can load matching [call summaries](../skills/some-lang/references/15-proofs.md#157-reuse-a-theorem)
from `Proof/Auto` beside an exported source module. The `candidate` lines
in `proof list` show which registered theorems match a source name.
The `deferred` status means the template command stopped before an
expensive proof search. This includes automatic templates for generic
programs. Run `some-lang check` to verify the declaration.

The compiler builds missing modules on demand. Use `SOME_PROOF_TRACE=1`
to see when the compiler saves or reuses a checked assertion theorem.
`proof list` and `proof add` can reuse a matching certificate. Only
verification can publish a new certificate. See
[proof reuse and invalidation](../skills/some-lang/references/15-proofs.md#156-precompute-and-reuse-proofs)
for the supported templates and trust boundary.

Use `--meta-checks` to enable runtime ownership checks during expansion.
The Rust interpreter checks the target program by default. With `run`,
`--no-run-checks` skips those runtime ownership checks. Proof obligations,
bounds checks, arithmetic checks, and instruction limits still apply.

Both checked interpreters test [local assumptions on array access](unsafe-assumptions.md).
The Rust interpreter skips these tests with `--no-run-checks`. Native
builds keep the original access without a dynamic assumption check.
The CLI can show a conditional replacement and an analysis preview for
C001, C007, or C008. A preview cannot establish that the claim is true.

## Select proofs for an entry

The executable entry controls proof checking for `check`, `run` and
`build`. A library can ship a verification CLI beside its exports.
For example, this `some.toml` selects a demonstration by default.
Only the `verify` entry requires proofs.

```toml
manifest_version = 1

[package]
name = "gauges"
kind = "library"

[some.exports]
gauge = "gauge.lang"

[project]
default = "demo"

[project.entries]
demo = "examples/demo.lang"
verify = "examples/verify.lang"

[proof.entries.verify]
check = true
```

Run `some-lang check --entry verify` in the library. A client that
imports `gauge` selects its own policy. The library's CLI never runs
as part of that import.

| Field in `[proof.entries.NAME]` | Default | Effect |
| --- | --- | --- |
| `check` | `false` | Require proofs for the loaded source modules of the entry package. Include sibling modules and ordinary Lean companions. |
| `check_dependencies` | `[]` | Also check loaded modules from the listed dependencies against this executable. Requires `check = true`. |
| `reuse_dependencies` | `true` | Discover matching automatic theorem modules while proving assertions. Set `false` to disable discovery in dependencies, or specify an array of dependency names. |

Use direct dependency keys in both arrays. Use `"std"` for the SDK and
its components unless a direct dependency already has that name. The
short spelling `reuse` also selects automatic imports. An explicit Lean
`import` still loads the requested module. The reuse setting does not
change [FFI shadow selection](lean-ffi.md).

For example, add this configuration to a client project that declares
an `app` entry and a `gauges` dependency.

```toml
[proof.entries.app]
check = true
reuse_dependencies = ["gauges"]
```

This entry can use the library's published theorems. Add
`check_dependencies = ["gauges"]` to require the library's own
assertions and ordinary companions as well. A proof for a library's
test CLI does not establish a theorem for a different caller.

With checking disabled, normal builds skip law imports, proof files, automatic
theorem modules and FFI shadows. The runtime still evaluates each
`#name assert expr;` and `requires(expr)` once per visit and aborts on
`false`. A bare marker has no runtime check. Static
ownership checking still applies. An explicit `some-lang check file.lean` checks that
file and its imports regardless of the target policy.

An explicit `.lang` argument without `--manifest-path` checks all loaded
modules, including dependencies. With `--manifest-path`, a matching
source uses the named entry's settings. An unlisted source has checking
disabled. If several entries use the same source, select one with
`--entry` instead of passing the source path.

### Native assertion code

With `-g`, the native backend emits ordinary runtime checks for assertions
and preconditions, including those proved by Lean. It emits no assumptions
from proofs. The entry's proof requirements still apply.

Without `-g`, the native backend emits
[`llvm.assume`](https://llvm.org/docs/LangRef.html#llvm-assume-intrinsic)
in place of the failure branch for two kinds of proved conditions.

- An assertion with a successful `holds` proof from this executable's entry.
- A precondition verified for every call in this executable.

The condition keeps its side effects and short-circuit behavior. A
`reach` goal or an independent proof alone leaves the runtime check in
place. Both interpreters retain all checks. At `-O2`, LLVM can still
remove checks it proves redundant, even with `-g`. Use `build -O0 --emit-llvm`
to inspect the checks before optimization.

The native program must satisfy the [trusted FFI specifications](lean-ffi.md)
used in these proofs. If execution reaches a false LLVM assumption, the
behavior is undefined.

## Proof templates

The `proof` commands generate two kinds of files beside the source.

| Source content in `device.lang` | Companion | Purpose |
| --- | --- | --- |
| `prove { ... }` | `device.lean` | Prove visits or reachability from the executable. |
| `prove f { ... }` | `device.lean` | Prove the selected goals for an independent function or a family of instances. |
| `prove Law(...);` | `device.lean` | Prove all members of the named law on the specified types and implementations. |
| `requires` | `device.lean` or a caller's companion | Check entry conditions and calls in each selected graph. |
| External functions | `device.ffi.lean` | Specify the behavior of each external function for Lean. |

A [law import](../skills/some-lang/references/15-proofs.md#law-bindings-and-composition) selects a Lean
module explicitly. The module can live in another package. The template
commands never create or edit it. `proof list` shows the source of each law,
the members of each composition and the premises of each goal. A `family`
entry quantifies over compatible instances. A `fixed` line lists the
selected types and functions, such as `T = u8, less = asc`.
A `given` line is a hypothesis, a `prove` line requests evidence and
an `external` line identifies an FFI assumption.

A marker alone creates no proof file. A module can have both companions.
When checking an assertion, the compiler loads shadows for the external
declarations in the program.

Program sites cover executions from the selected executable entry.
For a program site in a library, select a program that calls the function.
A program site without an executable entry or a concrete instance of
the body in the graph produces `P002`. For a library with only
[independent entries](../skills/some-lang/references/15-proofs.md#153-independent-entries), generate the
companion with `some-lang proof init lib.lang`. Run
`some-lang check lib.lean` to check the independent goals and any explicit
function contracts.

The `independent` lines in `proof list` identify additional roots. For
a marker `#ready` in `f`, look for `f.independent.assertion_ready` and
`f.independent.reach_ready`. Each input reference has
[separate backing storage](../skills/some-lang/references/15-proofs.md#input-storage-and-aliasing).
An entry's `requiresN` permits a false result
only in the initial invocation. A name such as
`f.independent.call1.requires0` checks a precondition of body 1 in that
graph. The template includes the callee's signature and source location.

| Command | Effect |
| --- | --- |
| `some-lang proof init main.lang` | Create the companions. Refuse to overwrite any existing target. |
| `some-lang proof add main.lang` | Append missing theorems and shadows. Create missing files. |
| `some-lang proof list main.lang` | List declaration status, candidate call theorems and external assumptions. |
| `some-lang proof show main.lang` | Print fresh templates. The assertion preview uses the available shadow files and ignores local overrides in existing assertion proofs. |

The generator selects loaded modules in the entry package. For example,
`proof init main.lang` creates
`helper.lean` if `main.lang` imports `./helper` and the helper contains
proof declarations. If `helper.lang` declares an external function, the same
command also creates `helper.ffi.lean`. Dependencies supply their own
proofs and shadows. The template commands leave dependency files and
imported SDK modules unchanged. Explicit `init`, `add` and `show` requests
can prepare proofs before you enable checking. For project entries,
`list` reports the policy and marks files as `required` or `skipped`.
It lists skipped preconditions and proof requests without executing their
proof files. A module that only exports laws needs no companion file.
The caller's goals list the law definitions they use.

Select the same executable entry for generation and verification.

```sh
some-lang proof list --manifest-path some.toml --entry app
some-lang proof add --manifest-path some.toml --entry app
some-lang check --manifest-path some.toml --entry app
```

Each new theorem starts with `by some_auto`. For external calls, the
template gives each theorem an elaboration budget of 1,800,000 Lean
heartbeats. The budget does not change the number of execution steps
that the proof must cover. Each generated shadow uses
`.unknown` and adds no assumptions about the result or progress of the
external call. The `list` and `add` commands elaborate existing Lean
files. If the source, location or proof context in the generated comments
changes, the commands request a review. Check the proof against the
current goal. Use `proof show` to obtain the new comments. Neither
command replaces existing proof bodies.
Run these commands only in trusted projects.

`missing` means the file lacks a declaration. `conflict` means the name has
the wrong type or declaration kind. `unfinished` marks a theorem with an
incomplete proof term. `declared` indicates a matching declaration.
Run `some-lang check` to verify proofs and audit their dependencies.
See [program proofs](../skills/some-lang/references/15-proofs.md#154-require-a-proof) for an example.

### Generate and check foreign function shadows

A module with C declarations and no assertions can generate shadows
without a `main` function. A direct check of a Lean companion uses
the nearest package manifest to resolve imports of its source module.
Run these commands in the directory of a standalone module.

```sh
some-lang proof show device.lang
some-lang proof init device.lang
some-lang check device.ffi.lean
some-lang proof list device.lang
```

If the file already exists, use `some-lang proof add device.lang` to
append new declarations. To update a local SDK binding, select its
source directly. Use `--std-root` when the checkout differs from the
bundled SDK. For example, run
`some-lang proof add --std-root std std/runtime/task_abi.lang`
from the repository root.

The ownership checker uses the external declaration's optional `model`.
For proofs, `unconstrained` permits the default ABI behavior. A
`trusted` entry names the selected Lean specification. Use
`main.ffi.lean` next to the executable entry to override a dependency's
specification throughout the program. A local
`some_lang refine` before `some_lang assertions` can override the
declaration's specification for one proof file. Run
`some-lang proof list main.lang` to review the effective assumptions
under the caller's `.lean` heading. The origin identifies the proof file,
the entry, the declaration or an imported Lean module. The declaration's
`.ffi.lean` section shows the shared specification.
See [FFI proofs](lean-ffi.md).

## Files and projects

With no source argument, the compiler searches the working directory and
its parents for `some.toml`. Use `--manifest-path FILE` to select a project
and `--entry NAME` to override its default entry.

```sh
some-lang run --manifest-path examples/some.toml --entry destructors
```

An explicit source file uses project metadata only if you also pass
`--manifest-path`. Repeat `--package-root DIR` to add local libraries.
Use `--std-root DIR` to select a standard library with its own `some.toml`.
Use `import ./model;` to read a file in the importing module's directory.
Use `import model;` for an exact package export. A missing export is an error.
See [modules, manifests, and dependencies](../skills/some-lang/references/13-projects.md).

For [C bindings](../skills/some-lang/references/11-ffi.md), all four commands
accept `--c-shim FILE`, `-I DIR`, `-L DIR`, and `-l LIB`. The compiler
resolves these paths from the working directory.

## Program arguments

For `run`, put compiler options before `--`. Put program arguments after it.
A native executable accepts the program arguments directly.

```sh
some-lang run main.lang -- input.txt "two words" --verbose
some-lang build main.lang -o app
./app input.txt "two words" --verbose
```

Both invocations give [`env::args()`](../std/env/README.md#args) the same
three arguments. The program receives the original bytes, including empty
arguments. Compiler options and source paths must be valid UTF-8.

## Native build options

| Option | Effect |
| --- | --- |
| `-o PATH` | Set the output path. A file build removes the source extension. A project build defaults to `build/<entry>` under the package root. |
| `--target TRIPLE` | Override `SOME_LANG_TARGET`. The default target is the host. All linked libraries must support the target. |
| `-O0`, `-O2` | Select the optimization level. The default is `-O0`. |
| `-g` | Emit function and line information. Keep [runtime checks for proved conditions](#native-assertion-code). Linux embeds DWARF. macOS uses `dsymutil` to write a `.dSYM` bundle. |
| `--emit-llvm` | Write LLVM IR before the backend prepares task stacks. Omit this flag to build a runnable executable. |

## Environment variables

| Variable | Purpose |
| --- | --- |
| `SOME_LANG_CLANG` | Choose Clang for the interpreter's C host, direct native linking, or CMake builds. |
| `SOME_LANG_BITCODE_CLANG` | Override Clang for native FFI bitcode compilation. |
| `CMAKE_PREFIX_PATH` | Search these installation prefixes for native packages such as Botan. Separate paths with a colon. |
| `SOME_PROOF_NATIVE_DECIDE` | Set to `0` to reject [native proof decisions](#native-proof-decisions). The default is `1`. |
| `SOME_WORKERS` | Set the size of the pool for spawned tasks from 1 to 256. The default is 2. The main thread is separate. With one worker, the root and a child can still run concurrently. |
| `SOME_SCHEDULER_STATS` | Set to `1` to print scheduler counters to standard error on normal native shutdown. `budget_yields` counts handoffs after a task spent its scheduling budget. `direct_jobs` counts children that ran without a private stack. |

See [runtime scheduling](../skills/some-lang/references/10-tasks.md#108-runtime-scheduling)
for a single-worker example.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | Success |
| 1 | The compiler rejected the source or a checked interpreter detected a false assumption (C018). |
| 2 | A command, I/O operation, resource limit, or unsupported feature prevented completion. |
| 3 | The program called `abort()` or failed a check that aborts execution, such as an index bounds check. |
| 4 | Internal compiler error |

An abort skips destructors and preserves output already written.
See [how to read a diagnostic](../skills/some-lang/references/13-projects.md#134-locating-errors-from-diagnostics)
to trace a failure to its source.

The compiler sets no time or query limit for automatic scalar analysis.
It waits for cvc5 to answer each required query. If the checker cannot
start cvc5, it reports `I002` and exits with code 2. An unknown result,
a broken connection or an invalid reply produces `I004` and exit code 4.
A failed search for a diagnostic example leaves the source error unchanged.

By default, type inference and ownership analysis run until the worklists
are empty or the facts stop changing. The compiler does not limit the
number of inference steps, visits to a fact or scalar path histories.
The compiler library accepts explicit work limits for callers that need them.

`R001` reports a preparation limit. The compiler checks structural limits
such as nesting depth and inline layout size before it builds the program.

`R002` reports an ownership analysis limit. By default, each analysis
can store up to 192 million facts, one million contexts and one million
waiters. A consecutive run of guarantees counts once in the stored history.

`R003` reports a partition limit. One program point can have up to one
million distinct ownership states by default. This includes states that
distinguish feasible branch outcomes.

`R004` reports an execution limit. Both interpreters allow 500,000
instructions per run by default. Check for an unintended loop before
raising this limit.
Use `run --instruction-limit N` to set a finite budget for one run. Pass
a positive decimal integer that fits in 64 unsigned bits. This option
preserves runtime checks and has no effect on native builds.
[Compile-time execution](meta.md#execution-and-limits) has separate limits.
