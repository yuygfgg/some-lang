# 13 Modules, Projects, and Compiler Diagnostics

Both command-line tools and network services must validate meter readings. Initially only non-negative readings were accepted, and later an upper limit of 10000 was added. If the two entry points implement validation separately, changing only one place causes the two programs to make different judgments about the same reading.

Readings can be defined as a `Gauge` type, with validation placed in the function that creates a `Gauge`. As long as other modules cannot bypass that function to construct an instance themselves, any code that receives a `Gauge` can use the already-validated reading directly.

## 13.1 Modules and Visibility

Each `.lang` file forms a module. Create the following two files in an empty directory.

```text
measure/
├── gauge.lang      creates and reads meter data
└── main.lang       demonstrates how to use it
```

`gauge.lang` defines the meter type and related operations. Declarations in a module are visible only within that module by default, and `export` exposes the specified names. Here the type `Gauge` is exported, while the field `n` is declared private, so other modules can convert an integer into a `Gauge` only through `create`.

```some-lang gauge.lang
export struct Gauge { private n: i64; }

export fn create(n: i64) -> Option<Gauge> {
    if (n < 0) { Option::None } else { Option::Some(Gauge { n: n }) }
}

export fn read(g: &Gauge) -> i64 = .read { (*g).n }
```

`main.lang` in the same directory uses only the public interface.

```some-lang
import /fmt as fmt;
import ./gauge as g;

fn main() -> void {
    match (g::create(7)) {
        Option::Some(item) => { @(fmt::println) { item.g::read() }; },
        Option::None => { @(fmt::println) { "invalid" }; },
    }
}
```

```output
7
```

Run `some-lang run main.lang` to print 7. The [receiver selector](01-start.md#19-receiver-selectors-on-ordinary-functions) travels with the exported function. With `import ./gauge as g;`, write `item.g::read()` or `g::read(&item)`. With `import ./gauge;`, write `item.read()` or `read(&item)` and change `g::create` to `create`.

If two imported modules offer the same selector for overlapping receiver types, use aliases to choose one explicitly. Within a single module the declarations themselves must be unambiguous, including variants that differ only by borrowing the receiver. For an unqualified `item.read()`, a callable field named `read` takes precedence. Without parentheses, `item.read` accesses a field.

Fields of an exported struct are public by default. Only the module that defines the struct can directly use the `private` field name, so external code cannot construct or fully destructure the struct directly.

The following two modifications illustrate the roles of run-time validation and compile-time visibility checking, respectively.

Change `g::create(7)` to `g::create(-1)`; the program still compiles. `-1` is a valid integer argument, but it does not satisfy `create`'s validation condition, so the program outputs `invalid` at run time.

If `let bad = g::Gauge { n: -1 };` is written directly in `main`, the compiler reports an error. The result is the same even if -1 is changed to 7. The compiler checks whether the current module can initialize private fields, while the reading's valid range is determined by `create`.

To add an upper limit, change the condition in `create` to `n < 0 || n > 10000`. Pass 10000 and 10001 separately to verify the boundary; the former should pass validation and the latter should return `Option::None`.

### Import Paths and Name Resolution

The import prefix selects the module source. Use `./` for a file next to the importing file. Use `../` for its parent directory. A leading `/` selects the standard library. A bare name must match a package export, even if a local file has the same name. These rules also apply to paths with several components and to re-exports.

| Import form | Resolution rule |
| --- | --- |
| `import /fmt as fmt;` | Imports a [standard library module](../SKILL.md#standard-library). Use `@(fmt::println)` to write a line. The prelude supplies `clone` without an import |
| `import ./gauge;`, `import ../gauge;` | Resolved relative to the current file's directory, omitting the `.lang` suffix. Without an alias, exported names are used directly |
| `import gauge as g;` | Requires a package export named `gauge`. Use `g::create(7)` to call the imported function. |
| `export import ./gauge as g;` | Re-exports the module as a namespace. Omitting the alias re-exports public names directly |

Modules cannot import each other cyclically. When different modules export declarations with the same name, aliases can distinguish them. The compiler type-checks every imported declaration, while ownership analysis starts from the program entry point. Therefore, when verifying a function's ownership behavior, make sure the function is reachable from the entry point.

## 13.2 Project Manifests

The earlier programs had only one entry, so specifying `main.lang` at run time was sufficient. If one project provides a demonstration program, a batch-processing tool, and a network service at the same time, each entry's source file and the libraries the project depends on must be recorded separately. `some.toml` stores this configuration.

The following manifest registers `main.lang` as an entry named `report` and makes it the default entry. Then `some-lang run` and `some-lang run --entry report` start the same program.

Save `some.toml` in the directory containing the two source files.

```toml
manifest_version = 1

[package]
name = "measure"
kind = "project"

[project]
default = "report"

[project.entries]
report = "main.lang"
```

```sh
some-lang check
some-lang run --entry report
some-lang build --manifest-path some.toml --entry report
./build/report
```

When no source file is specified, the compiler searches upward from the working directory for a manifest. When a source file is specified explicitly, project metadata is used only if `--manifest-path` is also provided. A single-entry project may omit `default`; a multi-entry project must specify `default` or select `--entry` on the command line.

Project paths are resolved relative to `package.root`, which defaults to the manifest's directory. Project builds are written to `build/<entry-name>` by default. When compiling a file directly, the default output is named after the source file without its extension. Both forms accept `-o` to specify the output location.

Each entry starts with Lean proof checking disabled. To enable it for
`report`, add the following table to `some.toml`.

```toml
[proof.entries.report]
check = true
```

Run `some-lang proof list --entry report` to see the selected policy.
For an explicit `.lang` argument without `--manifest-path`, the compiler
checks proof obligations in all loaded modules. Runtime assertions execute with either policy. See
[entry proof settings](../../../docs/cli.md#select-proofs-for-an-entry).

## 13.3 Sharing a Local Library Across Projects

If multiple projects need `Gauge`, `gauge.lang` can be packaged separately as a local library. The following example places the library in a `gauges` directory and the program that uses it in a `measure` directory.

```text
work/
├── gauges/
│   ├── some.toml       describes the library and exports a module named gauge
│   └── gauge.lang
└── measure/
    ├── some.toml       describes the program and depends on a package named gauges
    └── main.lang
```

From the `measure` directory, copy `gauge.lang` into the sibling `../gauges/` directory, then create the library's `some.toml` in the `gauges` directory.

```toml
manifest_version = 1

[package]
name = "gauges"
kind = "library"

[some.exports]
"gauge" = "gauge.lang"
```

Append the following dependency declaration to the end of `measure/some.toml`, and change the import in `main.lang` to `import gauge as g;`.

```toml
[dependencies.gauges]
path = "../gauges"
```

Three names at different levels are used here. The dependency key `gauges` must match the library's package name. A package may export multiple modules; `gauge` is the module name specified in `[some.exports]`. `g` is the local alias chosen by `main.lang`, and changing it does not affect the package or module name.

The library can also define `[project.entries]` for its own programs.
The client selects its own proof policy. To check the library in the
client's program, add `check_dependencies = ["gauges"]` to
`[proof.entries.report]` in the client. To use the library's published
theorems, leave automatic imports enabled. See
[publishing library theorems](15-proofs.md#publish-library-theorems).

To check which module the program uses, keep both copies of `gauge.lang`.

1. Change the upper limit in the library's `create` function to 6.
2. Run `some-lang run` in `measure`. Expect `invalid`.
3. Change the import to `import ./gauge as g;`.
4. Run the program again. Expect 7 from the local copy.
5. Restore the library limit.
6. Restore `import gauge as g;`.

Use `--package-root DIR` once for each additional library. For an import path that starts with `/`, the compiler requires an exact entry in `[some.exports]` of the SDK or one of its `stdlib` components. The command `some-lang --std-root DIR run main.lang` selects the SDK described by `DIR/some.toml`.

Configure native targets in `[[native.cmake]]`, as described in [Chapter 11](11-ffi.md). The condition `when = { os = ["linux", "macos"], arch = ["x86_64"] }` requires a match for both the operating system and the architecture.

## 13.4 Locating Errors from Diagnostics

Save the following program as `main.lang` in another empty directory. This example is expected to fail checking.

```some-lang error=C005
fn main() -> void {
    let a = [7];
    let b = move a;
    let _ = a[0];
}
```

Run `some-lang check main.lang` to see the following message. Some paths and marker lines are omitted here.

```text
error[C005]: cannot read this value because it has already been moved
  --> main.lang:4:13
4 |     let _ = a[0];
  = related: main.lang:3:13: value moved here
3 |     let b = move a;
```

The two locations in the diagnostic correspond to the invalid read and the earlier move. Line 2 binds the array to `a`, and line 3 transfers ownership to `b` with `move a`. The move itself is valid, but from that point on `a` no longer holds the original array. Line 4 still has to read `a[0]` before it can discard the value.

To fix the error, first inspect the failing expression, then trace the ownership changes using the location marked `related`. If the array only needs to be read, change `a[0]` to `b[0]`. If both variables must hold independently modifiable data, clone the array on line 3.

For a longer program, keep the failing call and the values it depends on, replace file reads with literals, and reduce a loop count from one hundred to two. After each change, confirm that the original diagnostic still appears. If deleting a statement makes the error disappear, restore that statement and check which value's ownership or borrow state it changed.

### Checking a possible counterexample

The compiler can suggest an input that leaves a variable uninitialized.
The two conditions below miss one integer.

```some-lang error=C004
fn classify(n: i64) -> i64 {
    let @code: i64;
    if (n < 0) { code = 1; }
    if (n > 0) { code = 2; }
    code
}

fn main() -> void { let _ = classify(0); }
```

The note gives `n = 0`. Neither assignment runs for that input. The read
of `code` then fails the initialization check.

Change only `classify(0)` to `classify(1)`. Now `main` passes 1, so the
second assignment would run. The compiler still reports C004 because
it checks `classify` for the full range of `i64` in this example. The
suggested input `n = 0` shows the gap in `classify`.

To cover every integer, change the second condition to `n >= 0`.

Some arguments do affect the check inside a function. For example, the
compiler can track a known Boolean argument across a call.

```some-lang
import /fmt as fmt;

fn report(ready: bool) -> i64 {
    let @value: i64;
    if (ready) { value = 1; }
    value
}

fn main() -> void {
    let result = report(true);
    @(fmt::println) { result };
}
```

```output
1
```

Here the compiler knows that the assignment runs. Change `report(true)`
to `report(false)` to see C004 with `ready = false`.

### Common Diagnostics

| Diagnostic | Check first |
| --- | --- |
| S, T | Fix the first syntax or type error. Check condition parentheses, tail expressions, introduced names, enum qualifiers, generic parameters, and literal types |
| C001, C002 | Whether a write goes through a shared reference, the reference target cannot be determined, or a borrow escapes its storage |
| C003 to C007 | Whether a value can be copied, whether it is definitely initialized, and which branch moved, dropped, or left a field vacant |
| C008, C009 | Trace surviving references through calls, copies, and replacements. For a move, check which addresses would change. For assignment, check whether the right-hand side invalidates the left-hand address |
| C010, C011 | Whether a vacancy contract is restored, and whether a closure's previous call consumed a capture |
| C012 | Release the yielded item, including an `Option` or pair that holds it, before resuming. A [self-borrow](05-iteration.md#55-lending-storage-from-a-generator) can still block moving or unboxing the frame |
| C013 | Verify the source, disjointness, and complete coverage of matrix groups |
| C014 to C017 | Whether every path joins or publishes, whether cross-thread guarantees hold, and whether fields of a destructor-bearing object were moved out |
| C018 | Check the [local assumption](03a-selections.md) at the indicated access. |
| P001 | Run `some-lang proof init main.lang` to [create the missing proof file](15-proofs.md#154-require-a-proof). |
| P002, P003 | Check the [generated proposition](15-proofs.md#151-what-the-tactic-proves), theorem type, proof dependencies and source paths. |
| R, I | Check resource limits, commands, files, toolchains, unsupported features, or internal errors. Keep a minimal reproduction and the full diagnostic |

C001, C007 and C008 can include a conditional edit. See
[how to read the preview](03a-selections.md#3a4-reading-a-preview).

`run` checks ownership and local assumptions at run time by default.
`some-lang run --no-run-checks main.lang` skips those dynamic checks
in the Rust interpreter. Proofs, static ownership
checks, bounds checks, arithmetic errors and the instruction limit still
apply. The default budget is 500,000 instructions. If you see `R004`,
reduce the input size and look for an infinite loop. Use
`some-lang run --instruction-limit 2000000 main.lang` to allow two million
instructions without disabling any checks.
[Compile-time transformations](12-meta.md#124-debugging-transformation-functions)
have a separate budget and a separate `--meta-checks` switch.

| Exit code | Meaning |
| --- | --- |
| 0 | The command succeeded. |
| 1 | The compiler rejected the source or a checked interpreter detected a false assumption (C018). |
| 2 | A command, I/O operation, resource limit, or unsupported feature prevented completion. |
| 3 | The program aborted. Check indices, overflow, type conversions, and explicit `abort` calls. |
| 4 | The compiler reported an internal error. |

An abort preserves output that the program already wrote.

## 13.5 Inspecting Intermediate Results During Compilation

The transformation functions in Chapter 12 generate code at compile time. If the generated code is missing a `move`, the diagnostic may point to the entire transformation call. In that case, first inspect the expanded source, find the expression missing `move`, and then return to the transformation function to modify the corresponding generation logic.

The compiler lowers nested `match` expressions, function calls, and cleanup at scope exit into smaller steps, forming an intermediate representation (MIR). Most errors can be located from the source and diagnostics. To confirm whether a specific early-return path performs a particular cleanup operation, inspect the control flow in the MIR.

| Command | Output |
| --- | --- |
| `some-lang dump expanded main.lang` | Expanded source, visible before type checking the target program |
| `some-lang dump mir main.lang` | Intermediate instructions representing calls, branches, scopes, and cleanup |
| `some-lang dump schema main.lang` | Data structures used by ownership analysis, viewable even when analysis fails |
| `some-lang dump analysis main.lang` | Ownership analysis results starting from `main`; error messages are written to standard error |
| `some-lang build main.lang -O2 -g -o app` | Generate an optimized native program with function and line debug information. The default optimization level is `-O0` |
| `some-lang build main.lang --emit-llvm` | Export LLVM IR. Use a normal build when tasks must actually run |

When selecting a target platform, `--target` takes precedence over `SOME_LANG_TARGET`. Supported targets are `x86_64-unknown-linux-gnu`, `aarch64-apple-darwin`, and `x86_64-apple-darwin`, as supplied by the host toolchain. To change Clang, use `SOME_LANG_CLANG` for direct linking or package builds, and `SOME_LANG_BITCODE_CLANG` for FFI and bitcode compilation. All dependencies must also support the target architecture.

**Exercise** Add an entry `negative = "negative.lang"` to the project and have it call `g::create(-1)`. Run that entry separately and verify that the output is `invalid`. Then try to construct `g::Gauge` directly in the entry and inspect the compiler's diagnostic for the private field.

[Previous chapter](12-meta.md) · [Next chapter · Networking and Databases](14-services.md) · [Contents](../SKILL.md)
