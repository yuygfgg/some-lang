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

Both compiler builds link the Z3 development library (4.13.3 or later).
Install `pkg-config` and check that `pkg-config --modversion z3` reports the
installed version. If Z3 is in a custom prefix, add the directory that
contains `z3.pc` to `PKG_CONFIG_PATH`. The compiler uses Z3 during analysis.
Generated programs have no Z3 dependency from these checks.

For the SMT step of `some_auto`, install the Z3 executable on `PATH`.
Check that `z3 --version` reports 4.15.4 or later. The compiler can
use the earlier proof strategies without the executable. An unresolved
proof still blocks compilation. See [automatic proof search](../skills/some-lang/references/15-proofs.md#automatic-proof-search).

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
| `some-lang run --interpreter lean lean/Tests/assertions/main.lang` | Check the program and execute pure MIR in the embedded Lean interpreter. |
| `some-lang check lean/Examples/Count.lean` | Check the named Lean file with the compiler's MIR bindings. |
| `some-lang proof show lean/Tests/assertions/loop.lang` | Preview a [Lean proof template](#proof-templates) for each assertion in the file. |
| `some-lang check --std` | Check the standard library contracts and build reusable Lean modules. |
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

The compiler checks each [proof file](lean-mir.md) next to a loaded source
module. A missing proof for `proof_assert` stops compilation. An invalid
proof file also stops compilation when the module contains no assertions.
The first use of a standard library module with proofs can take several
minutes. Use `some-lang check --std` to build the checked modules in advance.
The compiler reuses them on later runs. A custom `--std-root` selects a
separate cache for that SDK.
Proof files can execute Lean code on the host. Use trusted projects.

Use `--meta-checks` to enable runtime ownership checks during expansion.
The Rust interpreter checks the target program by default. With `run`,
`--no-run-checks` skips those runtime ownership checks. Proof obligations,
bounds checks, arithmetic checks, and instruction limits still apply.

## Proof templates

| Command | Effect |
| --- | --- |
| `some-lang proof init main.lang` | Create `main.lean`. Refuse to overwrite an existing file. |
| `some-lang proof add main.lang` | Append missing theorems. Create the file if it does not exist. |
| `some-lang proof list main.lang` | List source positions, declaration status and theorem names. |
| `some-lang proof show main.lang` | Print a fresh template to standard output. Ignore the current proof file. |

With a source path, these commands select one file. With a project entry,
they select the modules in the entry package that the program loads.
Dependencies keep their own proof files. Use the project entry for a
generic function that needs a concrete caller.

```sh
some-lang proof list --manifest-path some.toml --entry app
some-lang proof add --manifest-path some.toml --entry app
some-lang check --manifest-path some.toml --entry app
```

Each new theorem starts with `by some_auto`. The generator skips files
without assertion sites and preserves existing declarations. If a site
moves, review the matching theorem and its comments.
The `list` and `add` commands elaborate existing Lean files. Run these
commands only in trusted projects.

`missing` means the file lacks a declaration. `conflict` means the name has
the wrong type or declaration kind. `unfinished` marks a theorem with an
incomplete proof term. `declared` indicates a matching declaration.
Run `some-lang check` to verify proofs and audit their dependencies.
See [program proofs](lean-mir.md#require-a-proof) for an example.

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
| `-g` | Emit function and line information. Linux embeds DWARF. macOS uses `dsymutil` to write a `.dSYM` bundle. |
| `--emit-llvm` | Write LLVM IR before the backend prepares task stacks. Omit this flag to build a runnable executable. |

## Environment variables

| Variable | Purpose |
| --- | --- |
| `SOME_LANG_CLANG` | Choose Clang for the interpreter's C host, direct native linking, or CMake builds. |
| `SOME_LANG_BITCODE_CLANG` | Override Clang for native FFI bitcode compilation. |
| `CMAKE_PREFIX_PATH` | Search these installation prefixes for native packages such as Botan. Separate paths with a colon. |
| `SOME_WORKERS` | Set the number of native workers or interpreter C host lanes from 1 to 256. The default is 2. Each worker can serve many tasks. |
| `SOME_SCHEDULER_STATS` | Set to `1` to print scheduler counters to standard error on normal native shutdown. `budget_yields` counts handoffs after a task spent its scheduling budget. `direct_jobs` counts children that ran without a private stack. |

See [runtime scheduling](../skills/some-lang/references/10-tasks.md#108-runtime-scheduling)
for a single-worker example.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | Success |
| 1 | The compiler rejected the source. |
| 2 | A command, I/O operation, resource limit, or unsupported feature prevented completion. |
| 3 | The program called `abort()` or failed a runtime check. |
| 4 | Internal compiler error |

An abort skips destructors and preserves output already written.
See [how to read a diagnostic](../skills/some-lang/references/13-projects.md#134-locating-errors-from-diagnostics)
to trace a failure to its source.

`R002` reports an analysis limit. The default budgets include 16 million
stored facts and 128 million fact visits per analysis. `R004` reports an
execution limit. The interpreter allows 500,000 instructions per run.
[Compile-time execution](meta.md#execution-and-limits) has separate limits.
