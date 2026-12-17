# some-lang: A Practical Guide

> **Archived.** Use the [current tutorial](../../skills/some-lang/SKILL.md) and [command-line reference](../cli.md).

some-lang is a systems language for programs that own data explicitly. You decide when a value moves, when it is borrowed, and when it is cleaned up. There is no garbage collector and no lifetime-parameter syntax: cleanup happens deterministically at scope exit (or on an explicit `drop`), and the compiler verifies ownership and borrowing across the entire program.

This guide walks through the language from your first compiled program to generators, interfaces, matrices, structured concurrency, I/O, and C FFI. The [tutorial checks](../tutorial-validation.md) run the examples in the companion tutorial.

[Documentation index](../README.md) · [Tutorial and agent skill](../../skills/some-lang/SKILL.md) · [Source transformations](../meta.md)

## Contents

1. [Getting Started](#1-getting-started)
2. [Values and Types](#2-values-and-types)
3. [Bindings, Scopes, and Cleanup](#3-bindings-scopes-and-cleanup)
4. [Ownership, Moves, and Borrows](#4-ownership-moves-and-borrows)
5. [Functions, Generics, and Recursion](#5-functions-generics-and-recursion)
6. [Structs, Enums, and Pattern Matching](#6-structs-enums-and-pattern-matching)
7. [Control Flow and Error Handling](#7-control-flow-and-error-handling)
8. [Closures](#8-closures)
9. [Generators and Iterators](#9-generators-and-iterators)
10. [Arrays, Slices, Text, and Box](#10-arrays-slices-text-and-box)
11. [For Loops](#11-for-loops)
12. [Interfaces and Receiver Calls](#12-interfaces-and-receiver-calls)
13. [Matrices and Row Views](#13-matrices-and-row-views)
14. [Concurrency](#14-concurrency)
15. [Standard Library: Prelude, Formatting, and I/O](#15-standard-library-prelude-formatting-and-io)
16. [C FFI, Unsafe Calls, and Shadow Functions](#16-c-ffi-unsafe-calls-and-shadow-functions)
17. [CLI, Environment Variables, and Diagnostics](#17-cli-environment-variables-and-diagnostics)
18. [Current Limitations](#18-current-limitations)

---

## 1. Getting Started

### Building the Compiler

The default build includes the native LLVM backend. Install the development headers, libraries, and command-line tools for the host toolchain.

| Host | Native toolchain | Optional LLVM installation prefix |
| --- | --- | --- |
| x86-64 Linux (glibc) | LLVM 23.1, Clang 23, glibc development headers and system linker | `LLVM_SYS_231_PREFIX` |
| macOS arm64 or x86-64 | LLVM 23.1, Clang 23 and the macOS SDK | `LLVM_SYS_231_PREFIX` |

Put `llvm-config` and the matching Clang on `PATH`, or set the prefix for your host. Native packages such as `/net` and SQLite also require CMake 3.20 or later and a C/C++ toolchain.

```sh
cargo build --release
```

For an interpreter-only build (no LLVM required), disable default features:

```sh
cargo build --release --no-default-features
```

Interpreted programs that reach C bindings, including `print`, still need Clang.

The CLI executable is `target/release/some-lang`. Its main commands are:

```sh
some-lang check [file]
some-lang run [file] [--no-run-checks]
some-lang build [file] [--target triple] [-o output] [--emit-llvm] [-g] [-O0|-O2] [--c-shim file.c] [-I dir] [-L dir] [-l lib]
some-lang dump expanded|mir|schema|analysis [file]
```

Omit the file to select an entry from a project manifest. Use `--std-root DIR` to select a standard library root. See [Section 17](#17-cli-environment-variables-and-diagnostics) for the complete CLI reference.

### Hello, World

Every executable program begins at a non-generic entry point in the entry module with the exact signature `fn main() -> void`:

```text
fn main() -> void {
    print("hello\n");
}
```

Save this as `hello.lang`, build a native executable, and run it:

```sh
some-lang build hello.lang -o hello
./hello
```

Output:

```text
hello
```

`print` writes the exact bytes of a byte slice and adds no newline; `print_i64` prints a signed 64-bit integer. String literals have type `&[u8]`. For owned UTF-8 text, import [`/string`](../../std/string/README.md).

**Native `build` vs. interpreter `run`:**
- `check` parses, type-checks, and runs whole-program ownership analysis, exiting `0` silently on success.
- `build` runs the same checks and compiles to a native executable that supports full I/O, tasks, and C FFI.
- `run` interprets checked MIR with runtime ownership validation enabled by default and runs the same standard-library `print` and `print_i64` bodies as `build`. Their C bindings write to stdout. The CLI inherits the process streams, and the library execution API captures stdout bytes, including output written before an abort.

```sh
some-lang run hello.lang
```

### Build a Native Executable

See [native targets and build requirements](../implementation-decisions.md#native-targets) for toolchain internals.

`build` defaults to the host architecture (`x86_64-unknown-linux-gnu` on x86-64 Linux, `aarch64-apple-darwin` on Apple silicon, `x86_64-apple-darwin` on Intel Macs). Select a target supplied by the host toolchain for a single build with `--target`, or set `SOME_LANG_TARGET` as a default (`--target` takes precedence):

```sh
# On x86-64 Linux
some-lang build hello.lang --target x86_64-unknown-linux-gnu -O2 -o hello-linux

# On macOS
some-lang build hello.lang --target x86_64-apple-darwin -O2 -o hello-intel
```

You can run `./hello-intel` on an Intel Mac or on Apple silicon with Rosetta installed. During `build`, LLVM links reachable language functions with the target's runtime bitcode, strips unused code, and emits native objects. Clang compiles command-line shims for the same target. A build with package CMake targets uses CMake for the final link. Libraries passed with `-l` must support the selected target architecture.

Useful `build` flags:
- `-o <path>` — Output executable path. A direct file build uses the source path without its extension. A project build uses `build/<entry-name>` under the package root.
- `-O0` / `-O2` — Optimization level (default: `-O0`).
- `-g` — Emit debug information for a debugger. Linux embeds DWARF in the ELF executable. macOS uses `dsymutil` to write a matching `.dSYM` bundle next to the executable. Every native executable includes source locations for abort reports.
- `--emit-llvm` — Write the verified LLVM IR module (including reachable runtime bitcode) to a `.ll` file. Note that this precedes machine-frame measurement and stack-gate assembly; use a normal build to run task programs.
- `--c-shim`, `-I`, `-L`, `-l` — C FFI compilation and linking options (see [Section 16](#16-c-ffi-unsafe-calls-and-shadow-functions)).

### Modules

Each `.lang` file is a module. Declarations are private by default; prefix a declaration with `export` to expose it to importers.

`math.lang`:

```text
fn twice(n: i64) -> i64 { n + n }
export fn answer() -> i64 { twice(21) }
```

`main.lang`:

```text
import ./math as math;

fn main() -> void { print_i64(math::answer()); }
```

Build and run with `some-lang build main.lang -o example && ./example`.

Import paths omit `.lang`. The prefix selects the module source.

- `import /fmt;` loads a standard library module. Each path that starts with `/` must match an exact key in `[some.exports]` of the SDK or one of its `stdlib` components. For example, exporting `/fmt` does not expose `/fmt/digits`. The compiler uses the bundled SDK by default. Use `--std-root DIR` to select an SDK with a `DIR/some.toml` manifest.
- `import math;` requires a package export named `math`. Use `import ./math;` for a local file.
- `import ./math;` always loads `math.lang` next to the importing file. Use `../` to start in the parent directory.
- **Aliased imports**: `import ./math as math;` exposes exports only under the qualifier `math::`.
- **Re-exports**: `export import ./math;` forwards all exports of `math`. `export import ./math as m;` forwards the namespace `m`.
- **Ambiguity and shadowing**: Two distinct visible declarations with the same bare name are ambiguous at the point of use (disambiguate with an alias). Multiple paths to the same declaration are valid. Local bindings can shadow imported names. A qualifier like `E::F` must name a single type or module alias.
- **Whole-program checking**: Import cycles are rejected. The compiler type-checks every declaration in the import graph and checks ownership and loans starting from the entry file's `main`. Every module shares the same built-in prelude.

### Source transformations

A transformation runs an ordinary function in the MIR interpreter after
static checking. Pass `--meta-checks` to enable additional runtime ownership
checks while debugging transformations.
The following example expands the right operand to `1 + 2` and prints `6`.

```text
import /meta as m;

fn main() -> void {
    let x = 2 * @(|input| m::replace(m::text("1 + 2"))) {};
    print_i64(x);
}
```

For reusable functions, import the generator module and write
`@(generator::derive)` before a declaration. The header can use exposed
imports. Target locals, generic parameters and declarations in the module
being expanded become available when the compiler checks the generated code.
See [the transformation guide](../meta.md) for the protocol and examples.

**Use trusted input.** All compiler commands that load source can execute
transformations, including their C bindings. An expansion failure can leave
external effects such as file writes in place.

---

## 2. Values and Types

### Primitive Types

| Category | Types | Notes |
| --- | --- | --- |
| Signed integers | `i8`, `i16`, `i32`, `i64` | Integer literals default to `i64` |
| Unsigned integers | `u8`, `u16`, `u32`, `u64`, `usize` | `usize` is the 64-bit index type |
| Floating point | `f32`, `f64` | Float literals default to `f64` |
| Boolean | `bool` | `true`, `false` |
| Unit | `void` | Single value `()` |
| Bottom | `never` | Type of diverging expressions such as `abort()` |

Context can infer a narrower or unsigned type for numeric literals as long as the literal fits. There are **no implicit numeric conversions**: write `value as TargetType` explicitly (or `bit_cast` for same-width bitwise reinterpretation).

Arithmetic is checked at runtime: integer overflow, division by zero, and unrepresentable float-to-integer conversions abort the program rather than wrapping silently. Float-to-integer `as` conversions truncate toward zero.

`void` is an ordinary value — blocks without a tail expression, calls like `print("a")`, and `void`-typed `if` expressions can initialize a `void` binding (which stores no runtime payload).

`never` is the bottom type at value sinks: a diverging expression (such as `abort()` or `{ let z = move x; abort(); }`) can initialize any binding or fill any argument, field, branch, `return`, closure body, or `yield`, ending the current control-flow path without forcing sibling branches to match its type.

### Compound and Built-in Types

- **Tuples**: `(A, B)`, with single-element tuples written `(A,)`. Fields are accessed by index (`.0`, `.1`, ...).
- **Arrays**: `Array<T>` is an owned, growable heap array; `[T; N]` is a fixed-length inline array.
- **References and slices**: `&T` (shared reference), `&mut T` (exclusive reference), `&[T]` (shared slice), `&mut [T]` (exclusive slice).
- **Heap allocation**: `Box<T>` owns a separate, address-stable allocation.
- **Callables**: `fn(A, B) -> R` is the type of function items and closures.
- **Prelude types**: `Option<T>`, `Result<T, E>`, `Matrix<T>`, `RowView<T>`, `Frame<G>`, `Atomic<T>`, `Task<T>`, `Shared<T>`, `Claim<T>`.
- **Owned text** comes from `import /string;`. Its `String` struct owns validated UTF-8 bytes.

```text
fn main() -> void {
    let a = 1;
    let b = 2.5;
    let c: i8 = -128;
    let d: u8 = 255;
    let one: (i64,) = (7,);
    let empty: Array<i64> = [];
    let inline: [i64; 0] = [];
    print_i64(a);
    print(" ");
    print_i64(b as i64);
    print(" ");
    print_i64(c as i64);
    print(" ");
    print_i64(d as i64);
    print(" ");
    print_i64(one.0);
    print(" ");
    print_i64(len(&empty[..]) as i64);
    print(" ");
    print_i64(len(&inline[..]) as i64);
    print("\n");
}
```

Output:

```text
1 2 -128 255 7 0 0
```

---

## 3. Bindings, Scopes, and Cleanup

### Mutable and Vacant Bindings

`let name = value;` declares an immutable binding. `let @name = value;` declares a mutable binding.

The `@` marker belongs to the **binding**, not the type. You need `@` to:
- Reassign the binding;
- Write through an owned place (a struct field, tuple slot, array element, or `*box` payload);
- Take an exclusive borrow (`&mut`) of the binding;
- Push into an owned `Array<T>`;
- Call a closure that mutates its captured state.

(An immutable binding *can* hold an `&mut T` and write through `*r` — that mutates the referent, not the binding itself. See [Section 4](#4-ownership-moves-and-borrows).)

Type annotations are optional when an initializer is present. To declare a binding before assigning it, make it mutable and annotate its type:

```text
let @answer: i64;
```

Unassigned bindings start **vacant**. Reading a vacant binding is a compile-time error; every control-flow path reaching a read must initialize it. Structs and tuples can also be initialized field by field:

```text
struct Pair { left: i64; right: i64; }
let @pair: Pair;
pair.left = 1;
pair.right = 2;
```

Components are tracked individually: leaving scope destroys only initialized components, and reading a vacant or moved component is rejected.

### Scopes, Shadowing, and Explicit `drop`

Braces introduce a block scope. Inner scopes may shadow outer names; the initializer of a new binding is evaluated before the new name enters scope, so `let x = x + 10;` reads the outer `x`.

Owned values are cleaned up automatically at scope exit. Unlike Rust's non-lexical lifetimes, some-lang does not guess that a reference's last use has passed: a borrow stays live until its reference leaves scope or is ended explicitly with `drop`:

```text
fn main() -> void {
    let @x: i64;
    x = 1;
    print_i64(x);
    print(" ");

    let @y: i64;
    if (true) { y = 2; } else { y = 3; }
    print_i64(y);
    print(" ");

    {
        let x = x + 10;
        print_i64(x);
        print(" ");
    }

    let @z: i64 = 1;
    {
        let r = &mut z;
        *r += 1;
    }
    z += 1;
    print_i64(z);
    print(" ");

    let r = &z;
    let snapshot = *r;
    drop r;
    z += 1;
    print_i64(z);
    print(" ");
    print_i64(snapshot);
    print("\n");
}
```

Output:

```text
1 2 11 3 4 3
```

Without `drop r;`, the compiler would reject `z += 1` because the shared borrow `r` is still live.

### User-Defined Destructors

A top-level `drop` declaration defines custom cleanup for a struct or enum in the same module. Any module that imports the type automatically runs its destructor.

```text
struct Guard {
    count: &mut i64;
}

drop(g: &mut Guard) {
    *(*g).count += 1;
}

fn main() -> void {
    let @count: i64 = 0;
    let first = Guard { count: &mut count };
    let owner = move first;
    drop owner;
    print_i64(count);
    print(" ");
    {
        let second = Guard { count: &mut count };
    }
    print_i64(count);
    print("\n");
}
```

Output:

```text
1 2
```

See [examples/destructors/main.lang](../../examples/destructors/main.lang) for a two-module version (`some-lang build examples/destructors/main.lang -o guards && ./guards`).

Destructor rules:
- Each type may have at most one destructor, taking one `&mut T` receiver and implicitly returning `void`. Generic destructors such as `drop<T>(b: &mut Buffer<T>) { ... }` cover all instantiations of `Buffer`.
- The receiver must stay in place while the destructor runs. After the body returns, ordinary field cleanup runs automatically (destroying owned fields and releasing reference fields).
- Types with a destructor are always noncopyable (require explicit `move`) and cannot have individual fields moved out of a complete instance. If initialization aborts or stops before an instance is complete, only the initialized fields are cleaned up.
- `abort()` terminates immediately without running destructors.

---

## 4. Ownership, Moves, and Borrows

### Copy vs. Explicit `move`

Numbers, booleans, `void`, shared references (`&T`), function items, and aggregates composed purely of copyable parts (with no user destructor) are **copyable** — ordinary uses copy them.

Owned types — `Array<T>`, `Box<T>`, `&mut T`, generator frames, types with a destructor, and any aggregate containing a noncopyable part — **do not copy implicitly**. You must write `move place` explicitly whenever transferring ownership: into a binding, function argument, struct/array/tuple element, enum payload, by-value `match`/`let` pattern, or `?` operand.

A move leaves its source vacant (whether a local, struct field, or array element). Reading a vacant place before reinitializing it is a compile-time error.

A `Copy` bound makes the same rule available in a generic function. Each read
of `*x` in this example produces a separate value. The caller keeps the original.

```text
fn twice<T: Copy>(x: &T) -> (T, T) { (*x, *x) }
```

Use `impl !Copy for Permit;` in the package that defines `Permit` to require
explicit moves even when all fields are copyable. Shared references to a
`Permit` still copy. An explicit positive `Copy` implementation must satisfy
the same field and destructor rules as an inferred implementation.

Use `clone(&x)` or `x.clone()` to request a second value explicitly. Every
`Copy` type has a standard `Clone` implementation. Cloning a `Box<T>`
allocates a new box and clones its payload. Cloning an `Array<T>` allocates a
separate array and clones each element. Cloning a `Shared<T>` retains the same
shared storage. A package can implement `clone` for its own type. To keep a
type unique, restrict its construction, exclude `Copy`, and omit `clone`.
If a local declaration uses the name `clone`, use `import /clone as copying;`
and call `copying::clone(&x)` to select the standard operation.

A stored `fn(...)` can carry a closure. Its signature alone supplies no
`Copy`, `Send`, or `Sync` guarantee. An ordinary read or a task capture can
still use the properties of the actual closure environment.

### Shared and Exclusive Borrows

Borrowing is explicit:
- `&place` creates a shared reference (`&T`). Multiple shared references may coexist, and shared references are copyable.
- `&mut place` creates an exclusive reference (`&mut T`). While it is live, no other read, write, borrow, or move of the lender is permitted. Exclusive references are noncopyable.

Key borrowing details:
- **Writing through an immutable binding**: An immutable `let r = &mut x;` can still write `*r = 5` (and likewise `*q.r = 2`, `*(*c) = 8`, or `l[1] = 9` on an exclusive slice half) because the mutation targets the referent, not the binding. A shared reference to an exclusive reference (`&&mut T`) does *not* grant write authority.
- **Automatic parameter reborrowing**: Passing an `&mut T` *parameter* directly to another `&mut T` parameter (including prelude functions) reborrows it automatically. A *local* holding `&mut T` still requires `move r` or an explicit child borrow `&mut *r`.
- **Child borrows**: `&*r` and `&mut *r` borrow from an existing reference. The parent reference remains suspended until the child borrow leaves scope or is ended with `drop`.
- **No lifetime annotations**: The compiler tracks all active loans interprocedurally and rejects conflicts automatically.

```text
fn read(r: &i64) -> i64 { *r }

fn set(p: &mut i64, v: i64) -> void { *p = v; }

fn main() -> void {
    let @x: i64 = 1;
    let shared = &x;
    let copy = shared;
    print_i64(read(shared));
    print(" ");
    print_i64(read(copy));
    print(" ");
    drop copy;
    drop shared;

    let exclusive = &mut x;
    set(move exclusive, 5);
    print_i64(x);
    print(" ");

    let outer = &mut x;
    {
        let inner = &mut *outer;
        *inner += 1;
    }
    *outer += 1;
    print_i64(*outer);
    print("\n");
}
```

Output:

```text
1 1 5 7
```

---

## 5. Functions, Generics, and Recursion

Functions declare explicit parameter types and a return type. Parameters marked with `@` may be mutated inside the body. A block's final expression is its return value unless `return` exits early.

```text
fn add(a: i64, b: i64) -> i64 { a + b }

fn apply(f: fn(i64, i64) -> i64, a: i64, b: i64) -> i64 {
    f(a, b)
}

fn identity<T>(value: T) -> T { move value }

fn factorial(n: i64) -> i64 {
    if (n <= 1) { 1 } else { n * factorial(n - 1) }
}

fn main() -> void {
    let f: fn(i64, i64) -> i64 = add;
    print_i64(apply(f, 2, 3));
    print(" ");
    print_i64(identity::<i64>(7));
    print(" ");
    print_i64(identity(8));
    print(" ");
    print_i64(factorial(5));
    print("\n");
}
```

Output:

```text
5 7 8 120
```

- **Generics**: Type arguments are inferred from arguments and expected result types, or written explicitly with turbofish syntax `identity::<i64>(7)` (expressions do not parse `f<T>(x)` as a generic call).
- **Interface bounds**: Constrain generic parameters with bounds such as `fn show<T: fmt::Format>(x: &T) -> void` (see [Section 12](#12-interfaces-and-receiver-calls)).
- **Recursion**: Both direct and mutual recursion are supported.
- **Callable variance**: Function types are contravariant in parameters and covariant in results, with `never` as bottom. A function returning `never` (such as `abort`) satisfies any expected return type; a function accepting any `T` satisfies a callable whose parameter is `never`.

---

## 6. Structs, Enums, and Pattern Matching

### Structs and Field Visibility

Struct fields are separated by semicolons. Fields of an exported struct are public by default; prefix a field with `private` to restrict access to its declaring module:

```text
export struct Ticket {
    id: i64;
    private serial: i64;
}

export fn issue(id: i64, serial: i64) -> Ticket {
    Ticket { id: id, serial: serial }
}
```

Importers can call `issue`, read `ticket.id`, and pass `Ticket` values around, while only the declaring module can access `ticket.serial`, construct struct literals, or match record patterns (both forms must name every field).

### Enums and `match`

Enum variants are always qualified (`Shape::Dot`, `Option::Some(x)`). Payloads use tuple-style syntax.

`match` evaluates its scrutinee once, selects one arm with no fallthrough, and produces a value:
- **Exhaustiveness**: Checked recursively across enums, booleans, tuples, and payloads. Add a `_` wildcard for open domains like integers or literal subpatterns. Unreachable arms are rejected.
- **Ownership in patterns**: Matching a moved value (`match (move shape)`) binds owned payloads; matching a reference (`match (&result)`) binds references (`*value` to read). `let` patterns follow the same rules.
- **Literal patterns**: Supported for `bool`, integers, and floats (floats compare by numeric value, so `0.0` and `-0.0` match identically). String literals (`&[u8]`) cannot be used as patterns.

```text
struct Pair {
    left: i64;
    right: bool;
}

enum Shape {
    Dot,
    Bar(i64),
    Boxed(i64, i64),
}

fn area(shape: Shape) -> i64 {
    match (move shape) {
        Shape::Dot => 0,
        Shape::Bar(width) => width,
        Shape::Boxed(width, height) => width * height,
    }
}

enum Direction { North, East, South, West }

fn turn(direction: Direction) -> Direction {
    match (direction) {
        Direction::North => Direction::East,
        Direction::East => Direction::South,
        Direction::South => Direction::West,
        Direction::West => Direction::North,
    }
}

fn main() -> void {
    let pair = Pair { left: 40, right: true };
    let Pair { left: a, right: _ } = move pair;
    print_i64(a + 2);
    print(" ");

    let tuple = (3, true);
    let (x, flag) = tuple;
    if (flag) { print_i64(x); }
    print(" ");

    print_i64(area(Shape::Boxed(2, 5)));
    print(" ");

    match (turn(Direction::North)) {
        Direction::East => { print("east"); },
        _ => { print("other"); },
    }
    print(" ");

    let result: Result<i64, void> = Result::Ok(9);
    match (&result) {
        Result::Ok(value) => { print_i64(*value); },
        Result::Err(_) => { print_i64(0); },
    }
    print(" ");

    let number = 2;
    let label = match (number) {
        0 => 10,
        1 => 11,
        _ => 12,
    };
    print_i64(label);
    print("\n");
}
```

Output:

```text
42 3 10 east 9 12
```

---

## 7. Control Flow and Error Handling

### Expressions and Loops

Conditions in `if`, `while`, and `for` are parenthesized: `if (cond)`, `while (cond)`, `for (item in src)`.

- `if`/`else` and `{ ... }` blocks are expressions; all continuing branches of an `if` must share a type.
- `&&` and `||` short-circuit.
- `break` and `continue` target the nearest enclosing loop.
- An expression statement must produce `void` or diverge. Write `let _ = expression;` to discard a value and run its cleanup at the end of the statement.
- A final expression without a semicolon supplies the block's value.

### `Option`, `Result`, and `?`

`Option<T>` (`Option::Some(v)`, `Option::None`) and `Result<T, E>` (`Result::Ok(v)`, `Result::Err(e)`) are ordinary prelude enums.

Inside a function returning `Result<_, E>`, the postfix `?` operator unwraps `Result::Ok(v)` or returns `Result::Err(e)` early after running normal local cleanup. Error types must match exactly (no implicit conversion), `?` does not apply to `Option`, and generator bodies cannot use `?`.

Import [`/unwrap`](../../std/unwrap/README.md) to extract a value from an `Option` or a `Result`. The method `unwrap()` aborts on `None` or `Err`. The method `unwrap_or(default)` always evaluates the default. Use `unwrap_or_else(callback)` to compute it only on failure. For a `Result`, the callback receives the error. For an `Option`, it takes no arguments. Use `unwrap_err()` to extract an error and abort on `Ok`.

```text
import /unwrap;

enum MyError {
    Bad,
}

fn get(ok: bool) -> Result<i64, MyError> {
    if (ok) { Result::Ok(5) } else { Result::Err(MyError::Bad) }
}

fn add_one(ok: bool) -> Result<i64, MyError> {
    let value = get(ok)?;
    Result::Ok(value + 1)
}

fn main() -> void {
    print_i64(add_one(true).unwrap_or(-1));
    print(" ");
    print_i64(add_one(false).unwrap_or(-1));
    print("\n");
}
```

Output:

```text
6 -1
```

### Vacancy

Normally, a function receiving `&mut T` must leave a valid value in the slot on every return path. When a fallible function needs to take a value out and might fail before producing a replacement, mark the parameter `vacant`:

- On `Result::Ok`, the slot **must** contain a value.
- On `Result::Err`, the callee *may* leave the slot vacant. Callers opt in with `vacant &mut place`.
- If the compiler can prove every `Err` path still leaves the slot populated, the caller can read it immediately; otherwise the caller must reinitialize the slot before reading it.

```text
enum Problem {
    Failed,
}

fn bump(vacant slot: &mut i64, ok: bool) -> Result<void, Problem> {
    if (ok) {
        *slot += 1;
        Result::Ok(())
    } else {
        Result::Err(Problem::Failed)
    }
}

fn main() -> void {
    let @value: i64 = 10;
    match (bump(vacant &mut value, false)) {
        Result::Ok(()) => { },
        Result::Err(error) => {
            value = 0;
            drop error;
        },
    }
    print_i64(value);
    print("\n");
}
```

Output:

```text
0
```

---

## 8. Closures

Closures use pipe syntax with an optional `with (...)` capture list:

```text
|parameters| with (name = expression, ...) body
```

Capture rules:
- **Explicit captures** (`with (...)`): Evaluated once, left to right, when the closure is created. Required to capture noncopyable values (`move x`), borrows (`p = &mut x`), or fresh local state (`count = 0`).
- **Implicit captures**: Any free local variable not listed in `with (...)` is captured in first-use order as a **value snapshot** (equivalent to `name = name`). Copyable values are copied at creation — subsequent mutations to the outer variable do not affect the closure. Owned values cannot be captured implicitly.
- **Mutable state**: Captured variables live inside the closure value. Calling a closure that mutates its captures requires a mutable binding (`@`). Use `move` to transfer an existing closure. A closure with copyable captures can also copy when the checker knows its environment.

```text
fn apply(@f: fn(i64) -> i64, x: i64) -> i64 { f(x) }

fn main() -> void {
    let offset = 10;
    let add = |value: i64| value + offset;
    print_i64(apply(move add, 2));
    print(" ");

    let @next = || with (count = 0) {
        count += 1;
        count
    };
    print_i64(next());
    print_i64(next());
    print("\n");
}
```

Output:

```text
12 12
```

Here `apply` returns `12`, and the two calls to `next()` print `1` and `2` adjacent to each other.

---

## 9. Generators and Iterators

### Declaring and Resuming Generators

Declare a generator with `gen` instead of `fn`. Calling a generator does not run its body; it constructs an independent generator frame (`Frame<G>`). Resuming the frame with `next(&mut frame)` or `frame.next()` runs until the next `yield` (returning `Option::Some(value)`) or completion (returning `Option::None`). Resuming an already-completed frame returns `Option::None` again without repeating cleanup or creating new borrows.

```text
import /unwrap;

gen counter(n: i64) -> i64 {
    let @i: i64 = 0;
    while (i < n) {
        yield i;
        i += 1;
    }
}

fn main() -> void {
    let @g = counter(2);
    for (value in &mut g) {
        print_i64(value);
        print(" ");
    }
    print_i64(g.next().unwrap_or(-1));
    print(" ");
    print_i64(next(&mut g).unwrap_or(-1));
    print("\n");
}
```

Output:

```text
0 1 -1 -1
```

If a generator yields a reference into its frame, end that borrow before the next resume or before dropping the frame.

### Iterators and Adapters

The prelude defines `Frame<G>`, `next` (with receiver selector `.next`), and `Iterator<Item>`:
- `Frame<counter>` (or `Frame<once<i64>>` for a generic generator) names a generator's concrete frame type. Two generators have distinct frame types even if they yield the same item type.
- Use `I: Iterator<Item = _>` to accept any iterator generically, or `&mut dyn Iterator<i64>` for dynamic dispatch.
- Any struct can become an iterator by implementing `next`. Import `/iter` for lazy `.map` and `.take` adapters and the consuming `.fold` operation.

```text
import /iter;

struct Countdown { remaining: i64; }

impl next<i64>(it: &mut Countdown) {
    let n = (*it).remaining;
    if (n <= 0) { return Option::None; }
    (*it).remaining -= 1;
    Option::Some(n)
}

fn main() -> void {
    let seq = Countdown { remaining: 4 };
    let total = (move seq).map(|n| n * 2).take(2).fold(0, |acc, n| acc + n);
    if (total != 14) { abort(); }
}
```

`map` and `take` each own their source and advance lazily on demand (`take(0)` never advances its source). To keep using a cursor after a loop (including after `break`), iterate over `&mut cursor`.

### Self-Borrowing Generators and `Box` Pinning

A generator can hold storage inside its own frame and yield mutable references into it. The compiler tracks mobility **per suspension state**:

- When a suspended frame holds an internal borrow into its own storage, moving the inline frame (or growing an array that would relocate it) is rejected — moving it would invalidate the internal pointer.
- A generator that only borrows caller storage has no self-borrow and stays movable between resumes.
- Putting a self-borrowing frame in a `Box<T>` keeps the frame's address stable: moving the `Box` handle moves only the handle, not the payload. Once the generator completes (`Option::None`), its internal borrow ends and `unbox` is allowed again.

```text
gen counter(start: i64, count: usize) -> &mut i64 {
    let @scratch: [i64; 1] = [start];
    let saved = &mut scratch;
    let @index: usize = 0;
    while (index < count) {
        yield &mut (*saved)[0];
        index += 1;
        if (index < count) { (*saved)[0] += 1; }
    }
}

fn make_input(count: usize) -> Array<i64> {
    let @values = array::<i64>();
    let @source = boxed(counter(1, count));
    match (next(&mut *source)) {
        Option::Some(item) => { push(&mut values, *item); },
        Option::None => { return move values; },
    }
    // Safe: moving the Box handle does not relocate the suspended frame.
    let @relocated = move source;
    while (true) {
        match (next(&mut *relocated)) {
            Option::Some(item) => { push(&mut values, *item); },
            Option::None => { break; },
        }
    }
    // Safe: the generator has completed, so no self-borrow remains.
    let completed = unbox(move relocated);
    drop completed;
    move values
}

fn main() -> void {
    let @values = make_input(4);
    let @first = true;
    for (value in &values[..]) {
        if (!first) { print(" "); }
        first = false;
        print_i64(*value);
    }
    print("\n");
}
```

Output:

```text
1 2 3 4
```

---

## 10. Arrays, Slices, Text, and Box

### Owned and Inline Arrays

- **`Array<T>`**: Owned, growable heap array. Array literals like `[1, 2, 3]` default to `Array<i64>`. Create an empty one with `array::<T>()` or an annotated `[]`. Mutate with `push(&mut a, item)`, `remove(&mut a, index)` (returns the removed element and shifts later elements down, aborting on out-of-bounds), and `clear(&mut a)`. Read length via a slice: `len(&a[..])`.
- **`[T; N]`**: Fixed-length inline array selected by type context. Its literal must contain exactly `N` elements.
- **Bounds checking**: Indexing and slicing are bounds-checked at runtime; invalid indices abort.
- **Element holes**: Moving an element out of an array leaves a tracked **hole** in that slot (even across `&mut` helper calls or returned arrays). You can repair the hole by assigning to it, `push`, `remove` a different element, or check `len(&a[..])`, but reading or removing a vacant slot is rejected at compile time.

### Slices

A slice borrows a contiguous range of an array: `&a[..]`, `&a[1..3]`, or `&mut a[..]`.

- **Auto-deref indexing**: Indexing or slicing a slice reference dereferences one level automatically, so `view[i]` and `&view[1..3]` work directly (`(*view)[i]` is also valid). Struct field access still requires an explicit dereference (`(*view).field`).
- **Temporary slice literals**: `&[a, b]` evaluates each element once into a temporary inline array and passes `&[T]`. A call argument lives until the call returns. When bound locally, the temporary lives in the enclosing scope. A reference to that temporary cannot escape its storage.
- **Splitting and recombining**:
  - `split_at(move whole, index)` consumes an `&mut [T]` and returns two disjoint exclusive halves `(&mut [T], &mut [T])`. Each half can be mutated or reborrowed independently.
  - `recombine_slices(move a, move b)` rejoins two adjacent halves from the same source when no child borrows are live, returning `Result::Ok(joined)` or `Result::Err((a, b))` with both original views intact.

### Byte Slices and Text

String literals have type `&[u8]`.
- `print` accepts `&[u8]` (as well as `Array<u8>`, `[u8; N]`, or subslices) and writes raw bytes with no trailing newline.
- `parse_i64` parses an entire byte slice as an optional `+`/`-` followed by ASCII decimal digits (no whitespace, separators, or radix prefixes). Invalid syntax or out-of-range values return `Result::Err(ParseError::Invalid)` rather than aborting.

### Box

`boxed(value)` allocates a value on the heap and returns `Box<T>`. `unbox(move owner)` moves the payload back out. You can read or write in place via `*owner` or borrow via `&mut *owner`.

Moving a payload out of `*owner` leaves the slot vacant while keeping the allocation usable through the handle; assigning through `*owner` restores it. Reading a vacated box payload is rejected.

### Examples

**Arrays, slices, and `split_at`:**

```text
fn main() -> void {
    let @owned: Array<i64> = array::<i64>();
    push(&mut owned, 10);
    push(&mut owned, 20);
    push(&mut owned, 30);
    print_i64(owned[0]);
    print(" ");
    print_i64(remove(&mut owned, 1));
    print(" ");
    print_i64(len(&owned[..]) as i64);
    print(" ");

    let @inline: [i64; 3] = [1, 2, 3];
    inline[1] = 9;
    let view = &inline[1..3];
    print_i64(view[0]);
    print(" ");
    print_i64(view[1]);
    print(" ");
    drop view;

    {
        let whole = &mut inline[..];
        let (head, tail) = split_at(move whole, 2);
        print_i64(head[0]);
        print_i64(tail[0]);
    }
    clear(&mut owned);
    print(" ");
    print_i64(len(&owned[..]) as i64);
    print("\n");
}
```

Output:

```text
10 20 2 9 3 13 0
```

**Splitting and recombining slices:**

```text
import /unwrap;

fn main() -> void {
    let @values: [i64; 4] = [1, 2, 3, 4];
    let whole = &mut values[..];
    let (left, right) = split_at(move whole, 2);
    print_i64(left[0]);
    print(" ");
    print_i64(right[0]);
    let joined = recombine_slices(move left, move right).unwrap();
    print(" ");
    print_i64(joined[3]);
    print("\n");
}
```

Output:

```text
1 3 4
```

**Parsing text and boxing values:**

```text
import /unwrap;

fn main() -> void {
    print_i64(parse_i64("42").unwrap_or(-1));
    print(" ");
    print_i64(parse_i64("not a number").unwrap_or(-1));
    print(" ");

    let boxed_value = boxed(41);
    let payload = unbox(move boxed_value);
    print_i64(payload + 1);
    print(" ");

    let @owner = boxed(10);
    *owner += 5;
    print_i64(*owner);
    print("\n");
}
```

Output:

```text
42 -1 42 15
```

---

## 11. For Loops

```text
for (pattern in source) {
    ...
}
```

The item pattern must be irrefutable. Each iteration introduces its own scope, so item borrows and temporaries are cleaned up before the next iteration (and on `break` or `continue`).

Supported loop sources:

| Source | Yielded item type | Behavior |
| --- | --- | --- |
| `start..end` | Integer type of bounds | Half-open range, step 1; empty when `start >= end` |
| `&[T]` or `&Array<T>` | `&T` | Borrows each element in order |
| `&mut [T]` | `&mut T` | Mutably borrows each element in order |
| `Array<T>` or `[T; N]` | `T` | Consumes the array, moving each element once |
| `&mut I` (`I: Iterator`) | `Item` | Repeatedly calls `next(&mut src)` until `Option::None` |

```text
fn main() -> void {
    let @sum: i64 = 0;
    for (i in 0..4) {
        if (i == 2) { continue; }
        sum += i;
    }
    print_i64(sum);
    print(" ");

    let @values: [i64; 3] = [10, 20, 30];
    for (value in &values[..]) {
        sum += *value;
    }
    print_i64(sum);
    print(" ");

    for (value in &mut values[..]) {
        *value += 1;
    }
    for (value in &values[..]) {
        sum += *value;
    }
    print_i64(sum);
    print(" ");

    let @owned: Array<i64> = [4, 5, 6];
    let @moved_sum: i64 = 0;
    for (value in move owned) {
        moved_sum += value;
    }
    print_i64(moved_sum);
    print("\n");
}
```

Output:

```text
4 64 127 15
```

---

## 12. Interfaces and Receiver Calls

### Declaring and Implementing Interfaces

An interface separates **operations** from **constraint aliases**. For example, `std/fmt/fmt.lang` declares:

```text
export interface<T> fn format(value: &T, out: &mut Formatter) -> void;
export interface Format = format;
```

- `interface<T> fn format(...)` declares an operation parameterized by a receiver type `T`.
- `interface Format = format;` names a constraint satisfied by any type with a matching `impl format`. (Single-operation bounds can also name the operation directly.)

Save the following as `distances.lang` and build with `some-lang --std-root std build distances.lang -o distances && ./distances`:

```text
import /fmt as fmt;

struct Distance { metres: i64; }

impl fmt::format(distance: &Distance, out: &mut fmt::Formatter) -> void {
    fmt::format(&(*distance).metres, out);
    fmt::write_bytes(out, " m");
}

fn main() -> void {
    let walk = Distance { metres: 12 };
    let ready = true;
    @(fmt::println) { walk };
    @(fmt::println) { "walk={} ready={}", walk, ready };
}
```

Output:

```text
12 m
walk=12 m ready=true
```

The first expression borrows `walk` and calls the `fmt::format` implementation for `Distance`. The second expression can use `walk` again. Only an `impl` satisfies an interface bound.

### Dynamic Dispatch with `&dyn`

The previous example passes each value directly. To store values of different types in the same array, use `&dyn fmt::Format`. Each reference carries the dispatch information for its value. The compiler still checks the number of arguments at expansion time.

```text
let args: [&dyn fmt::Format; 2] = [&walk, &ready];
@(fmt::println) { "walk={} ready={}", args[0], args[1] };
```

Dynamic views retain the borrow of the underlying value:

```text
fn as_format<T: fmt::Format>(x: &T) -> &dyn fmt::Format { x }
```

While a view returned by `as_format(&walk)` is live (or stored in a collection), `walk` stays borrowed and cannot be mutated until the view leaves scope or is dropped.

Use a **generic parameter** (`<T: Format>`) when the signature needs to preserve the concrete type `T` (e.g., returning `T` or requiring two arguments to share the same `T`). Use **`&dyn`** when a collection, branch, or return value selects among multiple receiver types at runtime.

### Generic Implementations

Place implementation type parameters right after `impl`. Returning type annotations can be omitted to inherit the operation's return type:

```text
struct Pair<T> { first: T; second: T; }

impl<T: fmt::Format> fmt::format(pair: &Pair<T>, out: &mut fmt::Formatter) {
    fmt::format(&(*pair).first, out);
    fmt::write_bytes(out, " / ");
    fmt::format(&(*pair).second, out);
}
```

The compiler collects all `impl` blocks across every module in the import graph. A call must match exactly one applicable `impl`; overlapping implementations are ambiguous regardless of import order.

The qualifier `owned` on an interface operation restricts its implementations
to the package that defines the operation or the package that defines the
receiver type. The standard `clone` operation uses this rule.

A marker interface has no methods. Declare one with `interface Tag;`.
A marker can appear in a generic bound or a constraint alias. A package can
declare `impl Tag for Record;` or `impl !Tag for Record;` for its own record.
A declaration such as `impl<T> !Copy for Permit<T>;` applies to all
instantiations. A negative implementation is a decision by the type owner.
A negative bound such as `T: !Copy` asks the compiler to prove that decision
or establish the negative property from the type's structure.

### Functional Dependencies

An interface can declare output types determined by its inputs using `->`. In `<C -> Item>`, each receiver type `C` uniquely determines `Item`:

```text
struct Count { value: i64; }

interface<C -> Item> fn read(c: &C) -> Item = .read;
interface Reader<A> = read<A>;

impl read<i64>(c: &Count) { (*c).value }

fn read_one<C: Reader<Item = _>>(c: &C) -> Item { c.read() }
fn read_integer(c: &dyn Reader<i64>) -> i64 { read(c) }

fn main() -> void {
    let c = Count { value: 7 };
    print_i64(read_one(&c));
    print(" ");
    print_i64(read_integer(&c));
    print("\n");
}
```

Output:

```text
7 7
```

- In `Reader<Item = _>`, `_` tells the compiler to infer the output type from the implementation and bind it to the local name `Item` (usable in functions, generic generators, and struct fields such as `struct Cached<C: Reader<Item = _>> { source: C; value: Item; }`).
- Multi-input dependencies such as `<F, In -> Out>` are also supported.
- **Object safety for `&dyn`**: Supply every non-receiver interface argument (e.g., `&dyn Reader<i64>`). Every operation in the view must take `&T` or `&mut T` as its first parameter, and the erased type `T` cannot appear elsewhere in its signature.

### Combining Constraints and Mutable Views

Constraint aliases support set-like combinations:

| Constraint alias | Qualifying types |
| --- | --- |
| `interface Counter = get + add;` | Implements both `get` and `add` |
| `interface ReadOnly = Counter - add;` | Implements `get` (whether or not it implements `add`) |
| `interface Fixed = get + !add;` | Implements `get` and has **no** applicable `add` implementation |

An interface containing any `&mut T` operation requires `&mut dyn`:

```text
interface<T> fn get(n: &T) -> i64;
interface<T> fn add(n: &mut T, delta: i64) -> void;
interface Counter = get + add;

impl get(n: &i64) { *n }
impl add(n: &mut i64, delta: i64) { *n += delta; }

fn advance(n: &mut dyn Counter) -> i64 {
    add(n, 2);
    get(n)
}

fn main() -> void {
    let @n: i64 = 5;
    print_i64(advance(&mut n));
    print(" ");
    print_i64(n);
    print("\n");
}
```

Output:

```text
7 7
```

- **Narrowing**: A shared view can drop operations (e.g., `&dyn Inspect` to `&dyn get` where `Inspect = get + is_zero`), preserving the original borrow. Narrowed operations cannot be recovered, and `&dyn ReadOnly` cannot be converted to `&dyn Fixed`. Returning an `&mut dyn Counter` parameter directly as `&dyn ReadOnly` is currently rejected — end the exclusive borrow and reborrow the original value instead.
- **`unsafe interface`**: Marks an interface whose implementers must uphold an unchecked invariant; implementations must be written `unsafe impl`, while calling the operation stays safe.

### Receiver Calls and Callbacks

Appending `= .name` to an interface operation (or `= param.name` to an ordinary function) registers a **receiver selector** for method-call syntax:

```text
fn add(delta: i64, n: &mut i64) -> void = n.add { *n += delta; }
```

With that declaration in scope, `count.add(3)` desugars to `add(3, &mut count)` (evaluating arguments in the underlying function's parameter order). Rules:
- Only selectors in scope participate; qualify imported aliases with `count.m::add(3)`.
- Selection is based on the receiver type only (other arguments and expected return types do not disambiguate).
- Unqualified calls to a callable struct field take precedence over selectors; `value.field` without parentheses always accesses a field.
- Interface operations can be passed as function values — the expected `fn` type picks static or dynamic dispatch:

```text
let concrete: fn(&Count) -> i64 = read;
let dynamic: fn(&dyn Reader<i64>) -> i64 = read;
```

---

## 13. Matrices and Row Views

`Matrix<T>` is a dense row-major owner in the prelude, and `RowView<T>` holds an exclusive borrow over a set of rows from one matrix. `RowLayout { first: usize; count: usize; step: usize; }` describes a strided row sequence (`first + i * step`).

Core operations:
- `matrix_from_values(rows, cols, values)` — Consumes `rows * cols` elements from an `Array<T>`.
- `matrix_rows(&mut matrix)` — Borrows all rows as a `RowView<T>`.
- `row_count(&view)` / `column_count(&view)` — Inspect dimensions without borrowing elements.
- `split_rows(move view, at)` — Consumes a view into disjoint prefix and suffix views.
- `take_row(&mut remaining)` / `append_rows(&mut target, move row)` — Route individual rows between groups from the same matrix.
- `try_row_layout(move view, layout)` — Dynamically checks whether `layout` matches the view's exact rows in order with no duplicates. Returns `Result::Ok(compact)` or `Result::Err((original, error))` without losing row permissions.
- `element_mut(&mut view, row, col)` — Exclusively borrows one element (relative to the view); drop the borrow before recombining or accessing conflicting cells.
- `recombine_rows(move a, move b)` — Consumes complementary views from the same matrix to restore a complete view.

Row groups cannot be mixed across distinct `Matrix<T>` instances. Preserve the `split_rows` / `take_row` / `append_rows` / `recombine_rows` structure so the analyzer can prove source identity and complete coverage.

**Checked row layout:**

```text
import /unwrap;

fn main() -> void {
    let @matrix = matrix_from_values(2, 2, [1, 2, 3, 4]);
    let view = matrix_rows(&mut matrix);
    let rows = row_count(&view);
    let layout = RowLayout { first: 0, count: rows, step: 1 };
    let @compact = try_row_layout(move view, layout).unwrap();
    let cell = element_mut(&mut compact, 1, 0);
    print_i64(*cell);
    print("\n");
}
```

Output:

```text
3
```

**Routing and recombining rows:**

```text
import /unwrap;

fn main() -> void {
    let @matrix = matrix_from_values(3, 2, [1, 2, 3, 4, 5, 6]);
    let @view = matrix_rows(&mut matrix);
    let (@empty, @tail) = split_rows(move view, 0);

    append_rows(&mut empty, take_row(&mut tail).unwrap());

    let cell = element_mut(&mut empty, 0, 1);
    *cell += 10;
    drop cell;

    let @whole = recombine_rows(move empty, move tail);
    print_i64(row_count(&whole) as i64);
    print(" ");
    print_i64(column_count(&whole) as i64);
    print(" ");
    let changed = element_mut(&mut whole, 1, 1);
    print_i64(*changed);
    drop changed;
    print("\n");
}
```

Output:

```text
3 2 4
```

For a full end-to-end example combining matrices, row partitioning, checked stride layouts, lending generators, and closures, see [examples/row_pipeline.lang](../../examples/row_pipeline.lang).

---

## 14. Concurrency

### Tasks and Shared State

`spawn(work)` runs a zero-argument callable in a child task and returns `Task<R>`. `join(move task)` waits for completion and returns `R`.

- **Structured join obligation**: Every normal exit path from the spawning scope must join the task (or pass the `Task<R>` to a helper that joins it). Loans captured by the child remain active until `join`.
- **Cooperative cancellation**: Call `request_cancel(&task)` to set the child's cancellation flag; workers poll `cancel_requested()` and return normally.
- **Scheduling**:
  - The MIR interpreter interleaves runnable tasks at instruction boundaries.
  - The native runtime runs tasks on a multi-threaded worker pool using growable segmented stacks (starting at 1 KiB). Each worker executes its ready queue in FIFO order; blocking on `join`, `/wait`, or `/io` parks the task so its worker can run another task. Busy loops do not yield, so a spinning task can delay other tasks on the same worker. Purely scalar programs can run directly on the process stack without starting the scheduler.
  - Configure the native worker pool with `SOME_WORKERS` (`1`–`256`, default `2`) and print shutdown metrics with `SOME_SCHEDULER_STATS=1`.

### Transferring and Sharing Values

`T: Send` guarantees that a task can transfer ownership of a value of type
`T` across a thread boundary. This includes running its destructor on the
destination thread. `T: Sync` guarantees that tasks on different threads can
use shared references to the same `T`. Sending `&T` requires shared access
to its target. Sending `&mut T` transfers exclusive access. The caller must
keep the target alive in both cases.

`Shared<T>` provides both guarantees when `T: Send`. Each task must obtain
an exclusive claim before it can access the payload. Publishing the claim
makes the updated payload available to the next claimant.

The compiler derives these properties from stored fields. A library can
exclude either marker independently. A library that knows an external resource
supports transfer can declare `unsafe impl Send for Decoder;`. If the
resource permits access from only one thread at a time, the library can also
declare `impl !Sync for Decoder;`. The author of an unsafe implementation
must verify the native operations, ownership protocol, and destruction rules.

A generic bound describes all values of its type. At a task boundary, the
checker also tracks the actual captures, active variants, and returned loans.
An empty `Option` can cross the boundary even when its payload type contains
a thread-bound handle. A joined result that carries a borrow keeps the lender
borrowed until the result releases it.

### Scalar Atomics

`Atomic<T>` supports `bool` and integer scalars with **sequential consistency** across shared references (`&Atomic<T>`):

- `atomic(init)`, `atomic_load(&a)`, `atomic_store(&a, v)`, `atomic_exchange(&a, v)`
- `atomic_compare_exchange(&a, expected, desired)` — Strong CAS returning `Result::Ok(previous)` or `Result::Err(observed)`
- `atomic_fetch_add(&a, delta)`, `atomic_fetch_sub(&a, delta)` — Integer-only; return the previous value and abort on overflow

```text
fn main() -> void {
    let count: Atomic<i64> = atomic(0);
    let t = spawn(|| with (p = &count) atomic_fetch_add(p, 1));
    let _ = atomic_fetch_add(&count, 1);
    let _ = join(move t);
    print_i64(atomic_load(&count));
}
```

Output:

```text
2
```

### Shared Storage

For mutable non-scalar data shared across tasks, use `Shared<T>` and `Claim<T>`:

1. `shared(move value)` moves a value into stable shared storage and returns a `Shared<T>` lifetime handle.
2. `retain(&group)` clones a lifetime handle to pass to another task.
3. `try_claim(&group)` acquires exclusive access, returning `Option::Some(claim)` or `Option::None` if another claimant currently holds it.
4. `claim_mut(&mut claim)` borrows the payload as `&mut T`.
5. End the borrow and call `publish(move claim)` to release exclusive access and make updates visible.
6. `release(move group)` (or scope-exit cleanup) drops a lifetime handle.

### Completion Events and Selectors

Import `/wait` to synchronize on one-shot completion events, selectors, and timers:

```text
import /wait as w;

fn main() -> void {
    let done = w::event();
    let sender = w::retain_event(&done);
    let child = spawn(|| with (e = move sender) { w::signal(&e); });
    w::wait(&done);
    join(move child);
}
```

- **`Event`**: Created with `event()`, retained for sharing with `retain_event(&e)`. Starts pending and stays permanently ready once `signal(&e)` is called (publishing preceding writes). Any number of tasks can `wait(&e)`.
- **`Selector`**: Created with `selector()`, shared with `retain_selector(&s)`. `add(&s, &e)` registers an event and returns `Option::Some(index)`. `select(&s)` waits until any registered member is ready and returns its zero-based index (breaking ties by registration order, without clearing ready flags). `cancel(&s)` wakes all waiting selectors and causes `select` (and future `add` calls) to return `Option::None`.
- **Timers**: `after_ms(delay: u32)` returns an `Event` that signals after `delay` milliseconds (add it to a `Selector` for deadlines; `0` is immediately ready). `sleep_ms(delay)` waits directly.
- **Native C integration**: `with_event_handle(&e, callback)` lends an opaque handle compatible with `some_event.h`. An async C producer must call `some_event_retain` before the callback returns, write its result, call `some_event_signal`, and finally call `some_event_release`. Keep any shared result buffers alive until signaling completes.

---

## 15. Standard Library: Prelude, Formatting, and I/O

### The Prelude

Every module has access to the built-in types and operations. The compiler embeds the [built-in declarations](../../std/prelude/builtins/). The prelude also supplies ordinary library bodies for cloning and output.

| Area | Operations |
| --- | --- |
| Arrays | `array<T>()`, `len`, `push`, `remove`, `clear` |
| Slices | `split_at`, `recombine_slices` |
| Boxes | `boxed`, `unbox` |
| Iterators | `next` (`.next`), `Iterator<Item>`, `Frame<G>` |
| Text & process | `print`, `print_i64`, `parse_i64`, `bit_cast`, `abort` |
| Matrices | `matrix_from_values`, `matrix_rows`, `row_count`, `column_count`, `split_rows`, `take_row`, `append_rows`, `try_row_layout`, `element_mut`, `recombine_rows` |
| Atomics | `atomic`, `atomic_load`, `atomic_store`, `atomic_exchange`, `atomic_compare_exchange`, `atomic_fetch_add`, `atomic_fetch_sub` |
| Tasks & shared | `spawn`, `join`, `request_cancel`, `cancel_requested`, `shared`, `retain`, `try_claim`, `claim_mut`, `publish`, `release` |
| C FFI helpers | `ffi_is_null`, `model_unknown` |

Projects and standalone source files can import modules from the bundled SDK. The [standard library index](../../std/README.md) links to the module guides. The [SDK manifest](../../std/some.toml) and its [network component](../../std/net/some.toml) list all public import paths.

### Owned strings and JSON

Use `import /string;` to work with `String`. The call `data.to_string()?` validates and copies a byte slice. `from_utf8(move bytes)?` reuses an owned buffer. Append with `s.push_str(suffix)?` and borrow the contents with `s.as_bytes()`. Validation errors carry the byte offset of the invalid sequence. See the [string API](../../std/string/README.md).

Use `import /json as json;` and place `@(json::derive)` before a struct or enum. In a function returning `Result<_, json::Error>`, decode a document with `let user = json::parse::<User>(data)?;` and encode it with `json::to_vec(&user)?` or `user.json::to_json()?`. The [JSON guide](../../std/json/README.md) covers field names, optional values, enum payloads, and hand-written implementations.

### Regular expressions and Unicode

Import [`/regex`](../../std/regex/README.md) with `import /regex as re;`. The expression `@(re::literal) r#"(?P<name>\w+)"#` uses a standard source transformation to compile a CPython-style pattern. For a dynamic pattern, use `let p = re::compile(data)?;` in a function returning `Result<_, re::Error>`. Both produce an owned `re::Pattern`. Search with `re::search(&p, text)?` or iterate with `let @it = re::finditer(&p, text)?;` followed by `for (m in &mut it) { print(m.re::whole()); }`.

Text matches count Unicode code points. Use `m.re::byte_span(0)` for byte offsets, or `re::compile_bytes` to match arbitrary bytes. The [UTF-8](../../std/utf8/README.md) and [Unicode](../../std/unicode/README.md) modules also expose scalar decoding, character properties and case comparisons.

### Formatting (`/fmt`)

Import [`/fmt`](../../std/fmt/README.md) with `import /fmt as fmt;`. Use `@(fmt::println) { "n={}", n }` for standard output or `@(fmt::eprintln) { "n={}", n }` for standard error. Both append a newline. Use `@(fmt::write_fmt) { &mut out, "n={}", n }` to write to a `fmt::Formatter` without a newline.

- Pass a single value directly, as in `@(fmt::println) { n }`. A leading string literal selects formatted output.
- Each `{}` consumes one expression. Write `{{` and `}}` for literal braces. Use `@(fmt::println) { "ready" }` for fixed text.
- The [transformation](../meta.md) rejects invalid braces and mismatched argument counts at compile time. It generates direct calls to `fmt::write_bytes` and `fmt::format`. Arguments evaluate once in source order before output begins.
- Built-in implementations exist for all integer types (decimal), `bool` (`true`/`false`), `void` (`()`), `&[u8]` (raw bytes), `String` from `/string`, and `f32`/`f64`.
- **Float formatting**: Prints the fewest significant decimal digits that round-trip to the original precision (e.g., `0.1` prints as `0.1`). Exponents in `-5..=15` use fixed notation (keeping `.0` on integral values); exponents outside that range use scientific notation (`1e-6`, `1e16`). Special values print as `0.0`, `-0.0`, `inf`, `-inf`, and `NaN`.
- `println` and `eprintln` return `void` and abort on a write failure. To handle the error, use `@(fmt::try_println) { n }` or `@(fmt::try_eprintln) { n }`. These two macros and `write_fmt` return `Result<void, io::IoError>`.
- A `Formatter` records its first write error and skips subsequent writes. Nested formatting operations share this state.

See [examples/println.lang](../../examples/println.lang) (`some-lang --std-root std build examples/println.lang -o points && ./points`).

### Files and Standard Streams (`/io`)

`import /io as io;` provides non-blocking file and stream I/O for native builds:

```text
import /io as io;
import /fmt as fmt;

fn report(path: &[u8], n: i64) -> Result<void, io::IoError> {
    let file = io::create(path)?;
    {
        let @out = fmt::formatter(io::descriptor(&file));
        @(fmt::write_fmt) { &mut out, "count={}\n", n }?;
    }
    io::close(move file)
}
```

- **Opening and closing**: `stdin()`, `stdout()`, and `stderr()` return `Fd`. `open_read(path)`, `create(path)` (create/truncate), and `append(path)` take `&[u8]` paths (embedded NUL bytes fail) and return `Result<File, IoError>`. `descriptor(&file)` returns a borrowed `Fd` tied to `file`; drop all copies before calling `close(move file)`. Scope exit closes owned `File` values automatically; use `close` when you want to inspect close errors.
- **Core transfers**: `read(fd, dst)` and `write(fd, src)` return `Result<usize, IoError>`. Waiting operations suspend the current task so its worker can run other tasks while keeping the buffer borrowed until completion. A `0` return on a nonempty read from a regular file, pipe, or stream socket signals EOF. `write_all(fd, src)` loops until every byte is written (or returns `IoError::WriteZero`). `IoError::Os(code)` carries a positive POSIX `errno`.
- **Convenience helpers**:

| Helper | Behavior |
| --- | --- |
| `read_exact(fd, dst)` | Fills the entire slice, or returns `IoError::UnexpectedEof` on early EOF |
| `copy(src, dst, buf)` | Streams from `src` to `dst` using caller scratch buffer `buf`; returns total bytes |
| `read_to_end(fd, buf)` | Reads until EOF into a new `Array<u8>` using scratch buffer `buf` |
| `read_file(path, buf)` | Opens, reads all bytes using `buf`, closes, and returns `Array<u8>` |
| `write_file(path, data)` | Creates/truncates, writes all bytes, and checks `close` |

`copy`, `read_to_end`, and `read_file` return `IoError::EmptyBuffer` if `buf` is empty. Failed writes may leave partial output. Task cancellation is cooperative and does not interrupt an in-flight transfer.

Pipe and socket waits suspend the calling task. Linux monitors readiness with `epoll` and macOS uses dispatch sources. Writes to a readerless pipe return `IoError::Os(EPIPE)` and preserve the host’s `SIGPIPE` policy. Nonblocking descriptors return `EAGAIN` when they would block.

---

## 16. C FFI, Unsafe Calls, and Shadow Functions

Both `run` and `build` execute checked C bindings. For example, `some-lang run main.lang --c-shim helper.c` compiles the shim and its typed C adapter for the host. Both commands accept `-I`, `-L`, `-l` and package CMake targets. An interpreter built with `--no-default-features` needs Clang for reachable foreign bindings and CMake for package targets. Pure MIR execution can run without either tool.

During interpretation one C host process owns the package state, file descriptors, pointers and worker threads. `SOME_WORKERS` controls the number of ordinary workers. Each task keeps its worker across foreign calls, including calls nested inside a synchronous callback. Waiting on a standard-library event or pending I/O releases that worker. A blocking third-party call occupies it until the call returns. Language abort terminates all in-flight calls in the execution.

A native package can give a newly opened POSIX descriptor to `/io`. Call `io::acquire(init)`. The callback receives an opaque `io::FdSlot`. During that callback, call `unsafe { io::some_fd_store(slot, raw); }` once with an owned descriptor or a negative errno. A successful acquisition returns an `io::File` that closes the descriptor. The slot expires when the callback returns.

Use `io::raw_fd(&file)` to borrow the descriptor number for a system call. Keep the file alive during that call. After a nonblocking operation reports that it would block, use `io::wait_readable(fd)` or `io::wait_writable(fd)` on the borrowed `io::Fd`. Retry the operation after the wait.

### Declarations and C Shims

Declare opaque C handles with `extern "C" type` and C functions with a `model` block:

```text
extern "C" type Database;

extern "C" fn dbshim_open() -> Database model {
    model_unknown::<Database>()
}

extern "C" fn dbshim_close(db: Database) -> void model {}
```

By default, the compiler assumes an external call might park the calling task. Add `no_park` when the C implementation cannot park (the compiler trusts this promise for the C body while still checking callbacks and cleanup):

```text
extern "C" fn byte_count(bytes: &[u8]) -> usize no_park model { len(bytes) }
```

Note that a blocking C call still occupies its worker thread; for asynchronous C I/O, signal a `/wait` event on completion (see [Section 14](#completion-events-and-selectors)).

**Opaque handle rules**:
- An opaque handle is a nullable, typed, copyable C pointer (`void *`). Test for null with `ffi_is_null(handle)`.
- Wrap raw handles as `private` fields inside an owning struct with a `drop` destructor.
- Raw handles have thread affinity by default. A local `Shared<T>` retains that affinity. Transferring the handle across tasks requires the applicable `Send` or `Sync` guarantee.

**C ABI mapping** (the compiler generates a C prototype header and includes it when compiling `--c-shim` files so Clang catches signature mismatches):

| some-lang type | C signature |
| --- | --- |
| `i8`..`i64`, `u8`..`u64` | `intN_t` / `uintN_t` |
| `usize`, `bool`, `f32`, `f64` | `size_t`, `_Bool`, `float`, `double` |
| Opaque handle | `void *` |
| `void` return | `void` |
| `&[u8]` parameter | `const uint8_t *ptr, size_t len` |
| `&mut [u8]` parameter | `uint8_t *ptr, size_t len` |
| `fn(A, B) -> R` parameter | Function pointer + separate `void *ctx` |

Use a thin C shim to interact with C structs or platform-specific types. A native build passes the contiguous bytes of a slice directly to C. The interpreter sends a copy to its C host process and copies writable bytes back on return. In both cases, C code must respect the slice bounds and must not retain slice or callback pointers after returning. Callback arguments and results must be scalars or opaque handles, and callbacks may also return `void`.

The SQLite example inserts two notes with a prepared statement and reads them in order. The SDK builds its bundled SQLite engine and C shim. See the [SQLite guide](../../std/sqlite/README.md) for open modes, parameter binding, row access, and transactions. Run the example from the repository root.

```sh
some-lang build --manifest-path examples/some.toml --entry sqlite-demo
examples/build/sqlite-demo
```

The `tcp-notes` entry uses the standard library network module and the SQLite package. It starts a TCP listener on a temporary loopback port, receives a length-prefixed note, and returns the row that SQLite inserted. Both tasks finish after one request. See the [network module guide](../../std/net/README.md).

```sh
some-lang build --manifest-path examples/some.toml --entry tcp-notes
examples/build/tcp-notes
```

For a direct source build, pass a shim with `--c-shim file.c`, header directories with `-I`, library directories with `-L`, and libraries with `-l`. CLI paths start at the working directory.

### Unsafe Calls

Direct calls to `extern "C"` functions must appear inside an `unsafe` block:

```text
fn main() -> void {
    let database = unsafe { dbshim_open() };
    if (!ffi_is_null(database)) {
        unsafe { dbshim_close(database); }
    }
}
```

Foreign functions cannot be used directly as `fn(...)` values; wrap them in an ordinary some-lang function when a checked callable is needed. `unsafe` permits the call — the binding author is responsible for ensuring the C implementation matches its declaration, thread affinity, and `model`.

### Shadow Functions (`model` Blocks)

A `model` block is an **analysis-only** body describing the C function's externally visible effects. The checker analyzes the `model` at every call site; the native binary calls the C symbol and never executes the model.

A sound model must capture:
1. Every possible return value (and the conditions for each);
2. Every byte range written through `&mut [u8]` parameters;
3. Every callback invocation (how many times and in what order).

A model may over-approximate (conservative, though overly coarse models can cause false rejections), but must never omit a behavior the C function can exhibit.

**Example — matching writes and return values:**

```c
int32_t write_first(uint8_t *dst, size_t len) {
    if (len == 0) return -1;
    dst[0] = 42;
    return 1;
}
```

```text
extern "C" fn write_first(dst: &mut [u8]) -> i32 model {
    if (len(&*dst) == 0) { return -1; }
    dst[0] = 42;
    1
}
```

**Modeling nondeterminism with `model_unknown::<T>()`:**

`model_unknown::<T>()` represents an arbitrary value of scalar or handle type `T` chosen by C (each evaluation is independent). Models can also call other `extern "C"` bindings inside `unsafe` blocks to compose their models:

```text
extern "C" fn c_side_condition() -> bool model {
    model_unknown::<bool>()
}

extern "C" fn choose(left: i32, right: i32) -> i32 model {
    if (unsafe { c_side_condition() }) { left } else { right }
}
```

**Modeling callback counts** uses ordinary control flow:
- Direct call: invoked exactly once.
- `if (model_unknown::<bool>())`: invoked 0 or 1 times.
- `while (model_unknown::<bool>())`: invoked 0 or more times (ensuring the checker rejects callbacks that consume a capture on their first call).

```text
extern "C" fn visit(@callback: fn(i64) -> void) -> void model {
    while (model_unknown::<bool>()) {
        callback(model_unknown::<i64>());
    }
}
```

An empty `model {}` promises the C function writes no modeled buffers and invokes no callbacks (appropriate for pure release functions like `dbshim_close`).

### Callback Rules

The generated adapter passes the C function pointer and a `void *` context pointer to the shim, which must pass that context as the callback's first argument. Callbacks must:
- Run synchronously on the calling thread before the C function returns;
- Run serially (no concurrent calls or re-entrancy into the same callback);
- Never retain the callback or context pointer after the C call returns;
- Never unwind across the adapter (no C++ exceptions or `longjmp`);
- Be statically provable by the native compiler to complete (including cleanup) without parking.

---

## 17. CLI, Environment Variables, and Diagnostics

### Commands

```sh
some-lang [--std-root DIR] check [file] [--c-shim file.c] [-I dir] [-L dir] [-l lib]
some-lang [--std-root DIR] run [file] [--no-run-checks] [--c-shim file.c] [-I dir] [-L dir] [-l lib]
some-lang [--std-root DIR] build [file] [--target triple] [-o output] [--emit-llvm] [-g] [-O0|-O2] [--c-shim file.c] [-I dir] [-L dir] [-l lib]
some-lang [--std-root DIR] dump expanded|mir|schema|analysis [file] [--c-shim file.c] [-I dir] [-L dir] [-l lib]
some-lang --help
```

All four commands accept `--meta-checks` to enable runtime ownership checks
for [source transformations](../meta.md#execution-and-limits). The target
program has its own setting. Run `some-lang run --no-run-checks main.lang`
to skip its runtime ownership checks, including on interpreter-only builds.
Both options preserve static checking, runtime bounds and arithmetic checks,
and the separate instruction budgets for expansion and `run`.

### Local projects and packages

Each project has a `some.toml` manifest. With no source argument, the driver searches the working directory and its parents for the nearest manifest. Pass `--manifest-path FILE` to select one explicitly. An explicit source file uses project metadata only when you also pass `--manifest-path`. The same entry selection applies to `check`, `run`, `build`, and `dump`.

```toml
manifest_version = 1

[package]
name = "tools"
kind = "project"

[project]
default = "server"

[project.entries]
server = "src/server.lang"
client = "src/client.lang"

[dependencies.sqlite]
path = "../sqlite"
```

Use `some-lang build --entry client` to select a named entry. A project with one entry can omit `project.default`. A project with multiple entries needs either a default or an explicit selection. Entry paths, exported source files, native build files, and local dependency paths start at `package.root`. The root defaults to the manifest directory. A dependency path names a directory containing the library's `some.toml`. Its package name must match the dependency key. Use repeated `--package-root DIR` options to supply additional library packages from the command line.

A library maps public import names to source files. Only the selected SDK and its `stdlib` components can export names that start with `/`. A library can use relative imports for its private modules and declare local dependencies in its manifest. The following example shows a separate package for a system SQLite installation. The standard library provides [`/sqlite`](../../std/sqlite/README.md) without this dependency.

```toml
manifest_version = 1

[package]
name = "sqlite"
kind = "library"

[some.exports]
"sqlite" = "sqlite.lang"

[[native.cmake]]
path = "CMakeLists.txt"
target = "sqlite_binding"
```

A project can also declare native targets. A build selects the project's targets and the targets of libraries reached by imports. An optional `when = { os = ["linux", "macos"], arch = ["x86_64"] }` filters a table by the output platform. Each specified dimension must match. Use multiple tables to select multiple targets.

Install CMake 3.20 or later and a C/C++ toolchain for builds that select a native target. Each build file defines a linkable target. Use ordinary CMake commands to select platform sources, locate dependencies, or link C++ libraries. Use the driver's helper to compile C sources that implement some-lang FFI declarations. For example, a package that uses a system SQLite installation can define its target as follows.

```cmake
find_package(SQLite3 REQUIRED)
some_add_c_shim(sqlite_binding shim.c)
target_link_libraries(sqlite_binding PRIVATE SQLite::SQLite3)
```

The helper compiles the shim with the generated C prototypes and exposes `some_event.h`. LLVM emits the program objects and task-stack objects. CMake links these objects with the package targets and their transitive dependencies. On macOS the driver passes the target architecture and honors `SDKROOT` and `MACOSX_DEPLOYMENT_TARGET`. Package build products live in `.some-build/` beside the output executable. Keep this directory with executables that load shared libraries from the package build tree. Static packages only need the final executable. When a checked interpreter entry reaches C bindings, the compiler builds a C host for the local platform. This can configure and build package CMake projects during source expansion under any command, as well as during `run`. All four commands accept `--c-shim`, `-I`, `-L` and `-l` for this purpose. A native target build selects package targets separately for its output architecture.

### Environment Variables

| Variable | Purpose |
| --- | --- |
| `LLVM_SYS_231_PREFIX` | LLVM 23.1 installation prefix for Linux and macOS |
| `SOME_LANG_TARGET` | Default target triple for `build` (`x86_64-unknown-linux-gnu`, `aarch64-apple-darwin`, or `x86_64-apple-darwin`), overridden by `--target` |
| `SOME_LANG_CLANG` | Clang driver for a direct native link, or the C compiler for a package CMake build |
| `SOME_LANG_BITCODE_CLANG` | Override the Clang driver used for FFI/bitcode compilation if it moved since compiler build |
| `SOME_WORKERS` | Native task scheduler worker thread count (`1`–`256`, default `2`) |
| `SOME_SCHEDULER_STATS` | Set to `1` to print a one-line scheduler summary to stderr on normal native shutdown |

### Exit Codes and Diagnostics

| Code | Meaning |
| --- | --- |
| `0` | Success |
| `1` | Source rejected (syntax, type, or ownership error) |
| `2` | Usage error, I/O failure, resource limit reached, or unsupported feature |
| `3` | Explicit `abort()` or checked runtime failure (overflow, out-of-bounds, etc.) |
| `4` | Internal compiler defect |

Diagnostics are written to stderr with stable prefixes:
- `S` — Syntax errors
- `T` — Type and name-resolution errors
- `C` — Ownership, move, and borrow violations
- `R` — Resource limits (analysis or execution budgets)
- `I` — CLI usage, I/O, unsupported features, and internal checks

The default ownership analysis allows 16 million stored facts and 128 million
fact visits per analysis. If either budget runs out, `R002` reports the
observed count and the limit, and the command exits with status 2.
The interpreter and [source transformations](../meta.md#execution-and-limits)
have separate execution budgets.

### Ownership and Borrowing Diagnostics

The code identifies the failed rule. For example, accessing an exclusively
borrowed variable produces `C008`. Destroying its storage while a reference
still needs it produces `C002`.

| Code | What went wrong |
| --- | --- |
| `C001` | The access lacks permission, such as writing through a shared reference. |
| `C002` | A reference or other dependency would outlive the storage it needs. |
| `C003` | An ownership transfer is invalid, such as copying a noncopyable closure. |
| `C004` | The value may be uninitialized. |
| `C005` | A value is used after a move, possibly on another path or loop iteration. |
| `C006` | A value is used or dropped again after an earlier `drop`. |
| `C007` | A required field or array element may be missing. |
| `C008` | An access conflicts with a live borrow. |
| `C009` | Evaluating the right-hand side may invalidate the assignment destination. |
| `C010` | An argument violates a `vacant` contract or a borrowed target was not restored. |
| `C011` | A closure call needs a capture consumed by a previous call. |
| `C012` | A live borrow prevents resuming, moving or destroying a generator or its yielded value. |
| `C013` | A row view operation cannot establish matrix identity, disjointness or coverage. |
| `C014` | A task must be joined before its handle is destroyed or its spawning function returns. |
| `C015` | A shared claim is missing, left unpublished or retains a disallowed reference. |
| `C016` | A cross-thread operation requires `Send` or `Sync`. |
| `C017` | An operation would invalidate a destructor receiver or one of its protected fields. |

The following example uses a value after moving it.

```text
fn main() -> void {
    let @x: i64 = 1;
    let y: i64 = move x;
    let z: i64 = x;
    let _ = (y, z);
}
```

Running `some-lang check ownership.lang` on this file exits with status `1`.
The first marker points to the failed read. The related marker shows where
ownership changed.

```text
error[C005]: cannot read this value because it has already been moved
  --> ownership.lang:4:18
  |
4 |     let z: i64 = x;
  |                  ^
  = related: ownership.lang:3:18: value moved here
  |
3 |     let y: i64 = move x;
  |                  ^^^^^^
  = note: use the value before it is consumed or reinitialize it before this use
```

Here `i64` is copyable. Writing `let y: i64 = x;` keeps `x` available for
the next line. For a noncopyable value, read it before moving it or use the
new owner. When the cause depends on a branch, a loop, or a dynamic index,
the checker may report a possible move. Each path reaching the use must
leave the value initialized.

### Runtime Aborts and Limits

Explicit `abort()` calls and checked runtime failures (out-of-bounds index, integer overflow, division by zero, invalid numeric conversion) stop immediately with exit code `3`, preserving previously written output and skipping language destructors.

An explicit `abort()` reports its source file, line, and column. The interpreter
also lists the active call sites of the task that aborted.

A native executable prints the failure reason and the active source calls to
stderr. Each frame shows the function name and source location, starting at
the failure. The trace crosses task stack segments and calls that borrow the
worker stack. Optimized builds include inline calls recorded by LLVM. If the
task has no source frames, the report shows native symbols and image offsets.

```text
program aborted: division by zero
backtrace:
  0: math.lang::divide
     at /project/math.lang:2:8
  1: main.lang::main
     at /project/main.lang:3:15
```

The `run` interpreter enforces a default budget of **500,000 MIR instructions** so infinite loops terminate cleanly:

```text
fn main() -> void {
    print("start\n");
    let @i: i64 = 0;
    while (true) {
        i += 1;
    }
}
```

Running with `some-lang run` prints `start`, exits `2`, and reports:

```text
start
error[R004]: instruction limit reached
```

### Inspection Dumps

```sh
some-lang dump expanded [file]  # Entry module source after expansion
some-lang dump mir [file]       # Lowered MIR program
some-lang dump schema [file]    # Prepared body shapes (does not require passing analysis)
some-lang dump analysis [file]  # Full ownership analysis of main
```

`dump expanded` writes plain source before target name and type checking. The other dumps start with a stable header identifying the mode, source, and format. If `dump analysis` fails, stdout prints only `analysis rejected` or `analysis incomplete` while diagnostics go to stderr.

---

## 18. Current Limitations

Features not yet implemented in some-lang:

- **Native target support**: Native LLVM compilation targets x86-64 GNU/Linux and macOS on arm64 or x86-64. Use `--no-default-features` on other platforms for the frontend, analyzer, and MIR interpreter.
- **Standard library collections & strings**: Available collections are `Array<T>`, `[T; N]`, `Matrix<T>`, and `RowView<T>` (plus `/iter` adapters `map`, `take`, `fold`). Use `&[u8]` for byte views and `String` from `/string` for owned UTF-8 text. The library has no standard hash maps or sets.
- **Language ergonomics**: No automatic interface derivation, operator overloading, token splicing, default arguments, variadic functions, or struct-like enum variants (enum payloads use tuple-style syntax).
- **Control flow & low-level features**: No `async`/`await` syntax (concurrency uses `spawn`/`join` and `/wait`), no source-level raw pointers outside `extern "C"` opaque handles, and no exceptions or stack unwinding.
- **Debug info**: `-g` emits files, function names, and line tables, but not local-variable or suspended-generator-frame debugger descriptions.
