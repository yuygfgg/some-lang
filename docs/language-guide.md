# some-lang: A Practical Guide

some-lang is a small language for programs that own data explicitly. You decide
when a value moves, when you lend it out, and when it is cleaned up. There is no
garbage collector; cleanup happens at scope exit or when you ask for it. The
language has a fixed prelude. A program consists of an entry file and the files
it imports, directly or indirectly.

This guide is written for someone who wants to use the language. It starts with
a program you can run, then introduces values, bindings, moves, functions, data
types, errors, closures, generators, collections, and the matrix API. Every
complete program in the guide was checked and run with the current compiler, and
the output shown is what it prints.

## 1. First steps

The default build needs LLVM 23.1, its development libraries, and Clang 23. Put
`llvm-config` on `PATH`, or set `LLVM_SYS_231_PREFIX` to the LLVM installation
directory. Build the compiler with this command.

```sh
cargo build --release
```

Use `cargo build --release --no-default-features` for an interpreter-only
compiler. The command-line tool is `target/release/some-lang`. Its commands are

```sh
some-lang check <file>
some-lang run [--test-output] <file>
some-lang build <file> [--target triple] [-o output] [--emit-llvm] [-g] [-O0|-O2] [--c-shim file.c] [-I dir] [-L dir] [-l lib]
some-lang dump mir|schema|analysis <file>
```

`--c-shim`, `-I`, `-L`, and `-l` are for C bindings. See Section 14.
`some-lang --help` prints the same summary. `check` parses, type-checks, and
analyzes a program. On success it prints
nothing and exits with status `0`. `run` does the same work and then executes
`main`. The entry point must be exactly:

```text
fn main() -> void
```

It takes no parameters, is not generic, and returns `void`.

Here is the smallest useful program:

```text
fn main() -> void {
    print("hello\n");
}
```

Save it as `hello.lang`, then run it:

```sh
some-lang build hello.lang -o hello
./hello
```

Output:

```text
hello
```

`print` writes the exact bytes of a byte string and adds no newline of its own.
The `\n` is part of the string. Use `print_i64` to print a signed 64-bit integer.
String literals have type `&[u8]`; text in this language is bytes, not a
heap-allocated UTF-8 string object.

`run` uses the diagnostic MIR interpreter. It checks runtime ownership
and stops at an external C call, including a file or standard-stream operation.
Use `run --test-output fixture.lang` to collect test observations. In that
mode, `test_emit(bytes)` appends bytes to the interpreter output buffer and
`test_emit_i64(n)` appends a signed integer. Existing fixtures can use
`print` and `print_i64` as aliases. The flag does not simulate files.

### Build a native executable

See [native targets and build requirements](implementation-decisions.md#native-targets).

`build` applies the same whole-program checks as `run`. By default, it targets
the architecture of the compiler executable. Use `aarch64-apple-darwin` for
Apple silicon or `x86_64-apple-darwin` for Intel Macs. To select a target for
one build, pass `--target`. To set a default for several builds, set
`SOME_LANG_TARGET` to either triple. The command-line option takes precedence.

```sh
some-lang build hello.lang --target x86_64-apple-darwin -O2 -o hello-intel
```

Run `./hello-intel` on an Intel Mac or on Apple silicon with Rosetta installed.
LLVM links the reachable language functions with the runtime bitcode for the
selected target, removes unused code, and emits an object file. Clang compiles
C shims for the same target and links the executable with the system libraries.
Each library you pass with `-l` must support that architecture. Put `clang`
on `PATH`, or set `SOME_LANG_CLANG` to the driver for the final link.

The default output is next to the entry file, with the source extension removed
on Unix. The default optimization level is `-O0`. Use `--emit-llvm` to write
the verified LLVM module, including the reachable runtime, to a `.ll` file.
This file precedes machine-frame measurement and assembly
of the stack gates. Use a normal native build to run a task program.

Use `-g` for source file names, function names, and line tables. On macOS,
`dsymutil` must be on `PATH`. Keep the generated `.dSYM` bundle next to the
executable. Source local variables and suspended generator frame variables
do not have debugger descriptions yet.

### Modules

Each `.lang` file is a module. In `math.lang`, use `export` to make a
declaration available to other files. Other declarations are private.

```text
fn twice(n: i64) -> i64 { n + n }
export fn answer() -> i64 { twice(21) }
```

In `main.lang`, give the module an alias to call the function by a qualified name.
Build it with `some-lang build main.lang -o example`, then run `./example`.

```text
import ./math as math;

fn main() -> void { print_i64(math::answer()); }
```

- `import math;` and `import ./math;` both load `math.lang` next to the importing
  file. Both forms expose `answer()` directly. An alias exposes only qualified names.
- `export import math;` forwards the module's exports. `export import math as m;`
  forwards the namespace `m`. A caller can import this facade and use `m::answer()`.
- A bare name with two distinct visible declarations in the same namespace is
  ambiguous at its point of use. Use an alias to select one. Multiple routes to
  the same declaration are valid. Local bindings can shadow imported values.
- A qualifier in a path such as `E::F` must identify a single type or module.
  If both a type and a module alias are named `E`, choose another module alias.
- Import paths omit the `.lang` suffix. A leading slash starts at the entry
  file's directory by default. For example, `some-lang --std-root sdk run main.lang`
  resolves `import /std/io;` to `sdk/std/io.lang`.

The compiler rejects import cycles. It type-checks all declarations in the
import graph and checks ownership and loans across calls from the entry file's
`main`. Every module has access to the same fixed prelude.

## 2. Values and types

The numeric types are `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`, and
`usize`. `usize` is the language's unsigned index type and is 64 bits wide on
the target. Floating-point types are `f32` and `f64`. There is also `bool`,
`void`, and `never`. `void` is the no-result type and its value is `()`;
`never` is the type of an expression that does not return, such as `abort()`.
A `never` expression is bottom at value sinks: it can initialize any binding,
fill any aggregate field, argument, or result, including a `return` operand, a
closure body, or a generator yield, and it ends the current control flow path.
A `never` branch does not force the other branches to share its type.

`void` is an ordinary value too. A block that produces no value, a call such as
`print("a")`, and an `if` whose continuing branches are `void` can initialize a
`void` binding. Binding the value has no runtime payload effect; the block or
call still runs normally.

Integer literals default to `i64`, and floating literals default to `f64`.
Context can choose another type, but the literal must fit. There are no implicit
numeric conversions; write `value as TargetType` when you mean to convert.

Tuples are written `(A, B)`, and a one-element tuple is `(A,)`. Arrays come in
two forms. `Array<T>` is an owned, growable array handle. `[T; N]` is an inline
array with a fixed length written in the type. A shared reference is `&T`, an
exclusive reference is `&mut T`, and the corresponding slice views are `&[T]`
and `&mut [T]`. `Box<T>` owns a separate allocation. `Option<T>`,
`Result<T, E>`, `Matrix<T>`, and `RowView<T>` are ordinary prelude types, and
`fn(A, B) -> R` is the type of a callable value.

`String` is a recognized type name, but the current prelude does not provide a
`String` API. Use byte slices for text.

Here is a program that shows a few of these values:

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

The conversion from `f64` to `i64` truncates toward zero, so `2.5` becomes `2`.
The empty array literals need a type from context: one is an owned `Array<i64>`,
the other a zero-length inline array. The `.0` syntax reads a tuple field.

Numeric arithmetic is checked at run time. Integer overflow, division by zero,
and a float-to-integer conversion that cannot be represented stop the program
with a runtime abort rather than wrapping silently.

## 3. Bindings, scopes, and cleanup

`let name = value;` creates an immutable binding. `let @name = value;` creates a
mutable binding. The `@` belongs to the binding, not to the type. You need a
mutable binding to reassign it, to write through any owned place such as a field,
tuple slot, index, or box payload, to take an exclusive borrow of it, to `push`
into an owned array, or to call a closure that changes its captured environment.
An immutable binding may still own an exclusive reference and write through that
reference because the write changes the referent, not the descriptor. This also
works when the reference is reached through an immutable field or box, as in
`*q.r = 2` or `*(*c) = 8`, and for an exclusive slice half bound by a pattern, as
in `l[1] = 9` after `let (l, r) = split_at(...)`. Changing the reference
descriptor itself, taking `&mut` of an owned value, writing through an owned
field, index, or box payload, or pushing into an owned array still requires `@`.
While the reference is live, its lender is unavailable: you cannot read, write,
or move the lender until the loan ends or you drop the reference. A shared
reference to an exclusive descriptor does not grant or duplicate the descriptor's
authority.

A type annotation is optional when there is an initializer. If you want to
create a binding before you have a value, it must be mutable and annotated:

```text
let @answer: i64;
```

Such a binding starts vacant. You may assign it later, but reading it before it
has a value is a compile-time error. The compiler also checks that both branches
of an `if` initialize it when you use it afterward. A mutable binding may also be
filled in component by component:

```text
struct Pair { left: i64; right: i64; }
let @pair: Pair;
pair.left = 1;
pair.right = 2;
```

Present components are tracked separately. Dropping the value or leaving its
scope cleans only the components that were initialized; reading an uninitialized
or moved component is rejected.

`void` values can be bound like any other value. This program binds the results
of a block, a call, and an `if`, then prints once:

```text
fn main() -> void {
    let from_block: void = { };
    let from_call: void = print("a");
    let from_if: void = if (true) { } else { };
    print("b\n");
}
```

Output:

```text
ab
```

The `a` comes from the call while the second binding is initialized; the other
two bindings store no payload.

Braces introduce a scope. A binding is visible after its declaration until the
end of the enclosing block. An inner block may shadow an outer name. The
initializer of a new binding is resolved before the new name enters scope, so
this prints the outer value plus ten, not an uninitialized reference to itself:

```text
let x = 1;
{
    let x = x + 10;
    print_i64(x);
}
```

At the end of a scope, owned values are cleaned up automatically. You rarely
need to write `drop`. You use it when you want to end a borrow early or destroy
a value at a precise point. The compiler does not guess that a reference's last
use has passed; if a later operation conflicts with a reference that is still in
scope, an explicit `drop` is the clear way to say you are finished with it.

This program puts those pieces together:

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

The first two bindings start vacant and are initialized before use. The inner
block shadows `x` and prints `11`. The exclusive reference to `z` ends at the
end of its block, so `z` can be updated afterward. In the last part, `r` is a
shared reference to `z`. Its value is copied into `snapshot`, and then `drop r`
ends the borrow so that `z` can be changed again. If `drop r` were missing, the
later `z += 1` would be rejected while `r` was still alive.

### User-defined destructors

A top-level `drop` declaration tells the compiler how to destroy an instance
of a struct or enum. Put the declaration in the module that defines the type.
The type carries its destructor when another module imports it.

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

This program prints `1 2`. Moving `first` transfers responsibility for
destruction to `owner`. The explicit `drop owner;` runs the destructor and
ends its borrow of `count`. The closing brace destroys `second` before the
second read of `count`. Run the two-module example with
`cargo run -- build examples/destructors/main.lang -o guards`, followed by `./guards`.

A destructor receives one exclusive reference to the complete value and
returns `void`. It can read and update fields. The receiver must stay in
place while the destructor runs, including during calls to helpers.
Returning from the destructor starts ordinary cleanup of the owned fields.
Each complete field runs its own destructor. A reference field releases its
borrow. An abort terminates the program immediately.

Each type has at most one destructor. A declaration such as
`drop<T>(buffer: &mut Buffer<T>) { ... }` covers all instances of `Buffer`.
A type with a destructor requires an explicit move to transfer ownership.
Moving a field out of a complete instance would leave its destructor without
a complete receiver. Move the whole instance instead. If construction stops
before the instance becomes complete, cleanup destroys only the fields that
were initialized.

## 4. Ownership, moves, and borrows

Some values copy implicitly. Numbers, booleans, shared references, function
items, and aggregates with copyable parts and no user destructor can be copied by using them.
Owned values do not copy: `Array<T>`, `Box<T>`, exclusive references, and
generator frames must be transferred with `move`. The same rule applies when an
owned value becomes an aggregate field or element, a variant payload, the
subject of a by-value pattern, or the operand of `?`: write `move place`
explicitly.

A move transfers the value and leaves the source vacant. Using the source again
before giving it a new value is an error. This is the same rule whether you move
a local, a field, or an array element.

Borrowing is explicit. `&value` takes a shared reference and `&mut value` takes
an exclusive reference. Shared references may coexist; an exclusive reference
must be the only live access to its target. Shared references copy, but an
exclusive reference is itself an owned value: passing an existing local one to
a function requires `move`.

An exclusive-reference parameter is reborrowed automatically when you pass it
directly to another exclusive-reference parameter, including a reference
parameter of a prelude operation. A local that holds an exclusive reference
still needs `move` or an explicit child borrow such as `&mut *local`.

You can take a child borrow with `&*reference` or `&mut *reference`. The child
borrow keeps the parent borrowed until the child ends. A scope ends it
automatically, or you can use `drop` to end it earlier. There are no lifetime
parameters to write; the compiler tracks which borrows are live and rejects
conflicts.

Here is how moves and borrows look in practice:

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

The shared reference is copied, so `shared` and `copy` both read the same value.
They are dropped before the exclusive borrow begins. `exclusive` is moved into
`set`. The inner borrow of `outer` ends with its block, which makes `outer`
usable again.

A move from a reference or field is still a move. When a value is noncopyable,
the compiler will ask for `move`; when a value is copyable, an ordinary use
copies it. The distinction is visible in the source, so you can tell what a
function call is doing.

## 5. Functions, generics, and recursion

Functions declare their parameter types and result type. Parameters marked with
`@` may be mutated inside the function. Pass an existing noncopyable value with
`move`; pass a borrow with `&` or `&mut`. The body is a block, and its final
expression is the result unless you use an explicit `return`.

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

A named function can be used as a callable value with a `fn` type. Generic
arguments can be inferred from the arguments and expected result, or written
explicitly with `::<...>`. Expressions do not treat `f<T>(x)` as a generic call;
use the `::<>` form when you need to be explicit. Direct and mutual recursion
between functions are supported.

Use a bound such as `T: fmt::Format` when a generic function needs an
interface operation. Section 15 shows how to implement the operation for
a new type and how to call it through a borrowed interface.
[Interfaces and receiver calls](#15-interfaces-and-receiver-calls)

If a function never returns, its result type can be `never`. `abort()` has that
type. Callable types follow variance: parameters are contravariant and results
are covariant, with `never` as bottom. A function returning `never` can be used
where a callable returning any type is expected, and a function accepting an
ordinary value can satisfy a callable whose parameter is `never`. The reverse
directions do not type-check.

## 6. Structs, enums, and matching

Struct fields are separated by semicolons. You construct a struct by naming its
fields, and you can destructure it with a pattern. Moving a noncopyable struct
into a pattern requires `move`.

Fields of an exported struct are visible to other modules by default. Prefix
a field name with `private` to restrict access to the file that declares it.

```text
export struct Ticket {
    id: i64;
    private serial: i64;
}

export fn issue(id: i64, serial: i64) -> Ticket {
    Ticket { id: id, serial: serial }
}
```

Another module can call `issue`, read `ticket.id`, and pass the whole ticket
to another function. Only the declaring module can access `ticket.serial`.
Struct literals and record patterns must name every field, so only the
declaring module can use either form for `Ticket`.

Enum variants are written with qualified names. A variant may have no payload or
a tuple-style payload. `Option` and `Result` are ordinary prelude enums, not
special syntax.

`match` evaluates its operand once, chooses exactly one arm, and has no
fallthrough. The set of arms must be exhaustive. For enums and booleans, the
variants themselves can establish exhaustiveness; for integers, add a `_` arm.
Exhaustiveness is checked recursively through tuple components and variant
payloads. A literal subpattern such as `Option::Some(5)` covers only `5`, so
list the finite cases or add a wildcard. Unreachable arms are rejected. Arms are
expressions, and a match can therefore produce a value.

When you match on a borrowed value, the bindings are references, so dereference
them to read the data. When you match a moved value, the bindings can own the
payload. A `let` pattern follows the same rules.

Literal patterns accept Boolean, integer, and floating-point values. String
literals have type `&[u8]`, which has no pattern equality operation.
Floating-point literal patterns compare by numeric value. The patterns
`0.0` and `-0.0` match the same values. A second arm with the other spelling
is unreachable.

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
        Result::Err(error) => { print_i64(0); },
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

The struct has no use afterward, so it is moved into its pattern. The
`Shape::Boxed` value is moved into `area`, and the match consumes it. The match
on `&result` binds `value` as a shared reference, so the arm writes `*value`.
The integer match needs the `_` arm; the enum match uses a wildcard only because
it does not list every direction.

## 7. Control flow and errors

`if` and `else` are expressions. The condition must be `bool`, and all
continuing branches must produce the same result type. `&&` and `||`
short-circuit. `while (condition) { ... }` repeats while the condition is true.
`break` and `continue` target the nearest loop. Blocks are expressions too, so a
block can stand in for a value in a `let`, a match arm, or a function body. A
block that diverges, such as `{ ...; abort(); }`, has type `never`. It can
initialize any binding, for example `let y = { let z = move x; abort(); };`, and
execution stops at the abort. The binding is never observed, so no placeholder
value is invented.

`for` is covered in the iteration chapter. Control-flow conditions are
parenthesized: you write `if (flag)` and `while (ready)`.

`Option<T>` is either `Option::Some(value)` or `Option::None`. `Result<T, E>` is
either `Result::Ok(value)` or `Result::Err(error)`. You normally consume them
with `match`, but `Result` also supports the `?` operator inside a function that
returns a `Result` with the same error type:

```text
fn get(ok: bool) -> Result<i64, MyError> {
    if (ok) { Result::Ok(5) } else { Result::Err(MyError::Bad) }
}

fn add_one(ok: bool) -> Result<i64, MyError> {
    let value = get(ok)?;
    Result::Ok(value + 1)
}
```

`?` evaluates the result once. On `Ok`, it produces the contained value. On
`Err`, it returns the error from the current callable after the usual cleanup of
local values. There is no implicit conversion between error types, and `?` does
not work on `Option`. A generator body cannot use `?`, because a generator has
no error-return variant.

Here is a complete error-handling example:

```text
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
    match (add_one(true)) {
        Result::Ok(v) => { print_i64(v); },
        Result::Err(e) => { drop e; print_i64(-1); },
    }
    print(" ");
    match (add_one(false)) {
        Result::Ok(v) => { print_i64(v); },
        Result::Err(e) => { drop e; print_i64(-1); },
    }
    print("\n");
}
```

Output:

```text
6 -1
```

### Vacancy

Sometimes a function needs to take a value, try to produce a replacement, and
fail before it has one. You can mark such a parameter `vacant`. The `Ok` path
must leave a value in the slot. The caller uses `vacant &mut value` to allow
the callee to leave the slot empty on `Err`. If every `Err` path leaves a value
in the slot, the caller can read it immediately. Otherwise the caller must
write a value before reading the slot.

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

Here `bump` keeps the original value on error, so the error arm can read
`value` before it writes zero. If a function forwards a vacant component
through an ordinary exclusive reference, the component must contain a value
when the ordinary loan ends.

## 8. Closures

A closure is written with pipes and an optional capture list:

```text
|parameters| with (name = expression, ...) body
```

The `with (...)` part names values that the closure should capture explicitly.
Each explicit capture is evaluated once, from left to right, when the closure is
created. Free local variables that are not listed are captured implicitly in
first-use order using the same ordinary value rules as `name = name`: a copyable
value is copied at creation, and an owned value needs an explicit capture with
`move` or a borrow. An implicit capture is a value snapshot, not a hidden shared
reference, so later changes to the original local do not change the captured
value.

If the closure's parameter types are not clear from context, write them. A
closure can be stored and passed wherever a `fn` type is expected. Captured
state is part of the closure value: mutable state persists across calls, and the
binding you call through must be mutable when the call can change that state.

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

`add` implicitly captures `offset` by value. Because `i64` is copyable, the
closure stores a copy when it is created; changing `offset` afterward would not
change that capture. `next` explicitly captures `count` and initializes it to
zero once. Its two calls return `1` and `2`, which print back-to-back as `12`;
the earlier `12` comes from `apply`. The closure itself is moved into `apply`
because a callable value is passed on by value.

## 9. Generators

A generator is declared with `gen` instead of `fn`:

```text
gen counter(n: i64) -> i64 {
    let @i: i64 = 0;
    while (i < n) {
        yield i;
        i += 1;
    }
}
```

Calling `counter(2)` does not run the body. It creates a generator frame. Calling
`next(&mut frame)` starts or continues the body until it reaches a `yield` or
finishes. A yield produces `Option::Some(value)`. Completion produces
`Option::None`. Resuming an already completed frame returns `None` again without
repeating cleanup or creating a new borrow.

Each constructor call creates an independent frame, so two frames from the same
generator never share state. Resume and movement are decided separately for each
suspension state: a frame that is safe to move in one yielded state may be
pinned in another. Frames stored in arrays keep per-element state; resuming one
element does not advance a sibling. Pushing a sibling is fine while it does not
relocate a suspended frame that borrows its own storage, but growing an array
that would relocate such a frame is rejected.

Use `g.next()` or borrow the frame in a `for` loop.

```text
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
    match (g.next()) {
        Option::Some(v) => { print_i64(v); },
        Option::None => { print_i64(-1); },
    }
    print(" ");
    match (next(&mut g)) {
        Option::Some(v) => { print_i64(v); },
        Option::None => { print_i64(-1); },
    }
    print("\n");
}
```

Output:

```text
0 1 -1 -1
```

The loop consumes both integers. Both subsequent calls to `next` return
`None`. If a generator lends a reference into its frame, end the loan before
the next call or before dropping the frame.

### Iterators and adapters

The prelude declares `Frame<G>`, `next`, and `Iterator<Item>`. Use
`Frame<counter>` to name the type returned by `counter`. For a generic
generator such as `once<T>`, write `Frame<once<i64>>`. Two generator
declarations have distinct frame types even when both yield `i64`.
Use `I: Iterator<Item = _>` to accept any iterator and infer its item type.
Use `&mut dyn Iterator<i64>` to borrow an iterator selected at run time.

A struct can supply its own cursor state. Implement the prelude operation
once to enable direct calls, receiver calls, and borrowed iteration.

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

`map` and `take` each construct a frame that owns its source. The first
call to `next` starts work. `take(0)` leaves its source unadvanced.
`fold` consumes items and returns the final accumulator. To keep using a
named cursor after a loop, write `for (item in &mut cursor)`. A `break`
leaves the cursor just past the last item it returned.

### A generator that lends from its own storage

Most generators yield values they computed. A more interesting generator yields
mutable references into scratch storage that lives inside the generator itself.
The `counter` below keeps a one-element array, saves an exclusive reference to
it, and lends that reference out on every resume. `make_input` collects the
yielded values into an ordinary owned array.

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
    let @relocated = move source;
    while (true) {
        match (next(&mut *relocated)) {
            Option::Some(item) => { push(&mut values, *item); },
            Option::None => { break; },
        }
    }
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

The key detail is that `scratch` lives in the generator frame, and `saved`
points into it. While the generator is suspended at a `yield`, the frame must
not be moved to a new address, because `saved` would still point at the old
storage.

This restriction applies to references into the frame's own storage. A
generator that only lends caller storage, such as `&mut values[..]`, has no
self-borrow, so its inline frame may move between resumes even while a yielded
item is live. A yielded reference into frame storage pins the frame only while
that item survives. A `Box` handle move relocates only the handle; unboxing
relocates the payload.

`make_input` handles this by putting the frame in a `Box`. A `Box` owns a
separate allocation, so moving the `Box` handle with `let @relocated = move
source;` moves only the handle; the frame payload stays where it is, and `saved`
remains valid. The first yielded item is consumed before this move.

After the loop sees `None`, the generator has completed and its internal borrow
is gone. Only then does `make_input` call `unbox`, which moves the payload out of
the box, and `drop` cleans up the finished frame. The `values` array is a
separate allocation, so returning it does not move anything the generator
borrowed.

If you tried to move the inline frame while it was suspended on a borrow into
its own storage, or to unbox it before completion, the compiler would reject the
move: the saved reference would be left pointing at the old cells. The `Box` is
the explicit way to keep a movable owner while the payload stays put. When
`count` is zero, the first resume returns `None` immediately and `make_input`
returns an empty array.

## 10. Arrays, slices, text, and Box

### Owned and inline arrays

An array literal such as `[1, 2, 3]` defaults to `Array<i64>`. `Array<T>` is an
owned handle to growable storage. You can create an empty one with
`array::<i64>()`, append with `push`, remove with `remove`, and empty it with
`clear`. `len` takes a slice view, so write `len(&values[..])`.

An expected inline array type such as `[i64; 3]` selects the fixed-length form.
Its length is part of the type, it does not grow, and the literal must contain
exactly that many elements. An empty literal needs context to know both its
element type and whether it is owned or inline.

Indexing works on owned arrays, inline arrays, and slice references. Indices and
slice bounds are checked at run time; an invalid index or bound aborts the run.
`remove` also aborts on an invalid index, because its result is the removed
element rather than a result value.

Moving an element out leaves a hole in that slot. The hole is tracked across
`&mut` helpers and returned arrays: a helper can move an element and leave the
array holed for its caller, and a returned array can expose a conditional hole.
The caller may repair the hole, `push`, remove a different element, or call
`len(&a[..])`, which reads only the length. Reading or removing the still-vacant
element is rejected. A conditional repair is accepted only on the path that
actually restored the element.

### Slices

A slice view borrows part of an array. `&values[..]` borrows all of it,
`&values[1..3]` borrows a half-open range, and `&mut values[..]` borrows it
exclusively. Index or slice a sequence view directly, as in `view[i]` or
`&view[1..3]`; the base dereferences one reference level automatically, and
`(*view)[i]` is still valid. The same rule applies when the reference comes from
a pattern binding, a record or tuple field, or a function return, so `pair.0[1]`,
`s.r[0]`, and an indexed result from `split_at` work. Field access still needs an
explicit dereference, as in `(*view).field`.

To pass a short list of values to a function that takes `&[T]`, use
`&[first, second]`. The compiler evaluates each element once, in order,
and borrows an inline array. A direct argument such as `print(&[65, 66])`
keeps its array until the call returns. A function cannot return a live
reference into that temporary. To keep a slice longer, give its storage a
name, for example `let bytes: [u8; 2] = [65, 66]; let view = &bytes[..];`.

`split_at` consumes an exclusive slice and returns an ordered prefix and suffix.
`recombine_slices` attempts to join two adjacent views that come from the same
source, cover a complete range, and have no live child borrows. It returns
`Result::Ok(joined)` on success. On failure it returns `Result::Err((a, b))`
with both original views, so no elements are lost.

After `split_at`, the two exclusive halves have disjoint targets. A shared
reborrow of each half, such as `&*l` or `&*r`, is independent and ends with its
use or scope, so both halves can be printed or read in turn without keeping a
loan on the other. The exclusive halves themselves are still consumed or dropped
as usual.

### Text

String literals are shared byte slices. `print` writes the exact bytes of the
byte view you give it, including a shared `&[u8]`, an `Array<u8>` or inline
`[u8; N]` view, and a bounded subslice, and adds no newline. `parse_i64` reads
exactly the supplied byte view as an `i64`: an optional `+` or `-`, followed by
one or more ASCII decimal digits. Surrounding whitespace, separators, radix
prefixes, and an empty digit sequence are invalid. An out-of-range value is
`Err(ParseError::Invalid)` rather than an abort. Neither operation retains a
hidden input borrow after it returns.

### Box

`boxed(value)` places a value in a separate allocation and returns a `Box<T>`.
`unbox(owner)` moves the payload back out. You can access a boxed value in place
with `*owner` or borrow it with `&mut *owner`. Moving the box handle does not
move the payload; unboxing does relocate the payload, so it is subject to the
same borrow rules as any other move.

Moving a payload out through `*owner` vacates that slot but leaves the
allocation usable through the surviving handle. You can restore the payload by
assigning through the same handle, including through an exclusive reference or a
field or element that holds the box, and then use it again. Reading or moving the
same vacant payload twice is rejected. Once the handle is moved or dropped, the
vacated slot is no longer reachable.

### A tour through the collection operations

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
    print_i64((*view)[0]);
    print(" ");
    print_i64((*view)[1]);
    print(" ");
    drop view;
    {
        let whole = &mut inline[..];
        let (head, tail) = split_at(move whole, 2);
        print_i64((*head)[0]);
        print_i64((*tail)[0]);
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

The owned array starts empty and grows to three items. Removing index `1`
returns `20` and closes the gap. The inline array is modified in place, and its
last two elements are read through a shared subslice. `split_at` then divides an
exclusive view into a prefix and suffix. The explicit `drop view` ends the shared
borrow before the exclusive borrow of the same array begins. After `clear`, the
array is empty but still usable.

Splitting and recombining exclusive views looks like this:

```text
fn main() -> void {
    let @values: [i64; 4] = [1, 2, 3, 4];
    let whole = &mut values[..];
    let (left, right) = split_at(move whole, 2);
    print_i64((*left)[0]);
    print(" ");
    print_i64((*right)[0]);
    match (recombine_slices(move left, move right)) {
        Result::Ok(@joined) => {
            print(" ");
            print_i64((*joined)[3]);
            drop joined;
        },
        Result::Err((a, b)) => {
            drop a;
            drop b;
            abort();
        },
    }
    print("\n");
}
```

Output:

```text
1 3 4
```

`split_at` consumes the full view and returns the two halves. They are
immediately adjacent, so `recombine_slices` succeeds and the joined view can be
indexed again.

Text parsing and byte slices:

```text
fn main() -> void {
    let good = parse_i64("42");
    match (good) {
        Result::Ok(value) => { print_i64(value); },
        Result::Err(error) => { drop error; print_i64(-1); },
    }
    print(" ");
    let bad = parse_i64("not a number");
    match (bad) {
        Result::Ok(value) => { print_i64(value); },
        Result::Err(error) => { drop error; print_i64(-1); },
    }
    print(" ");
    let text: &[u8] = "left";
    let copy = text;
    print(text);
    print(copy);
    print("\n");
}
```

Output:

```text
42 -1 leftleft
```

The failed parse is an ordinary error value, not an abort. The byte-slice binding
copies because shared references are copyable.

Boxing a value and taking it out again:

```text
fn main() -> void {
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
42 15
```

`unbox` transfers the payload out of an owned box. A box that stays boxed can be
accessed in place with `*owner`; the example uses a mutable binding because it
changes the payload.

## 11. Iteration over ranges, slices, arrays, and generators

The `for` loop is the usual way to walk over data:

```text
for (item in source) {
    ...
}
```

The item pattern must be irrefutable. `break` leaves the nearest loop and
`continue` starts the next iteration. Each iteration is a scope, so item borrows
end before the next iteration. Compiler-created temporaries in the body are also
scoped to the iteration and are cleaned on every exit, including `break` and
`continue`.

The current sources are:

- integer ranges, written `start..end`;
- shared and exclusive slice views;
- `&Array<T>`;
- owned arrays and inline arrays;
- exclusive generator references.

A range is half-open and has step one. Both bounds are evaluated once, and they
must have the same integer type. A reversed range such as `3..1` executes zero
times. A shared slice or shared array source yields references; an exclusive
slice source yields exclusive references; an owned array source moves each
element once. A `for` over `&mut frame` resumes the generator until it returns
`None`.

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

The range loop skips `2` and adds `0 + 1 + 3 = 4`. The shared slice loop adds
`10 + 20 + 30 = 60`, giving `64`. The exclusive slice loop increments every
element, and the following read adds `11 + 21 + 31 = 63`, for `127`. Finally, the
owned `Array<i64>` is moved into the loop, so each element is transferred once
and the sum is `15`.

## 12. The prelude and a matrix tour

Every module can use the prelude without an import. The compiler embeds its
interface when it is built. The interface lists the public types, function
signatures, and the ownership rules for each operation. See
[std/prelude.lang](../std/prelude.lang).

| Area | Operations |
| --- | --- |
| Arrays | `array<T>()`, `len`, `push`, `remove`, `clear` |
| Slices | `split_at`, `recombine_slices` |
| Text and output | `print`, `print_i64`, `parse_i64` |
| Process | `abort` |
| Boxes | `boxed`, `unbox` |
| Matrix and rows | `matrix_from_values`, `matrix_rows`, `row_count`, `column_count`, `split_rows`, `take_row`, `append_rows`, `try_row_layout`, `element_mut`, `recombine_rows` |
| Atomic cells | `atomic`, `atomic_load`, `atomic_store`, `atomic_exchange`, `atomic_compare_exchange`, `atomic_fetch_add`, `atomic_fetch_sub` |
| Tasks and shared storage | `spawn`, `join`, `request_cancel`, `cancel_requested`, `shared`, `retain`, `try_claim`, `claim_mut`, `publish`, `release` |

`Matrix<T>` is a dense row-major owner. `RowView<T>` is a view over some rows of
a matrix. The prelude also defines `RowLayout { first: usize; count: usize;
step: usize; }` for describing a row stride.

You start a tour by taking a row view with `matrix_rows`. `row_count` and
`column_count` read the dimensions without handing out element access.
`element_mut` borrows one element exclusively; that child borrow must end before
you recombine or otherwise access a conflicting part of the same view.

`try_row_layout` checks whether a candidate layout selects exactly the rows that
the view owns, in order and without duplicates. On success it returns a compact
view. On failure it returns the original view together with a `LayoutError`; it
does not consume the permissions. Bounds, source identity, and exact membership
are checked at run time, so the reliable style is to handle both the `Ok` and
`Err` branches explicitly.

Different matrix values are different sources, even when they come from the same
construction expression. Row groups cannot be appended or recombined across
two sources. Group permission state also tracks coverage: a joined view must
cover its groups completely, so keep the split/take/append/recombine shape
rather than constructing unrelated views and expecting them to merge.

Here is a small matrix with a checked layout:

```text
fn main() -> void {
    let @matrix = matrix_from_values(2, 2, [1, 2, 3, 4]);
    let @view = matrix_rows(&mut matrix);
    let @rows = row_count(&view);
    match (try_row_layout(move view, RowLayout { first: 0, count: rows, step: 1 })) {
        Result::Ok(@compact) => {
            let cell = element_mut(&mut compact, 1, 0);
            print_i64(*cell);
            drop cell;
            drop compact;
        },
        Result::Err((original, error)) => {
            drop error;
            drop original;
            abort();
        },
    }
    print("\n");
}
```

Output:

```text
3
```

`matrix_from_values` consumes the four values and forms a 2-by-2 matrix in row
order. The layout selects both rows with step one, so it succeeds. Element
`(1, 0)` is the first cell of the second row, which is `3`.

Splitting rows, taking one, appending it to another group, and recombining shows
the intended row workflow:

```text
fn main() -> void {
    let @matrix = matrix_from_values(3, 2, [1, 2, 3, 4, 5, 6]);
    let @view = matrix_rows(&mut matrix);
    let (@empty, @tail) = split_rows(move view, 0);

    match (take_row(&mut tail)) {
        Option::Some(row) => { append_rows(&mut empty, move row); },
        Option::None => { abort(); },
    }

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

`split_rows` consumes the full view and produces an empty prefix and the whole
remaining view. `take_row` moves the first row out of `tail` and
`append_rows` puts it into `empty`. The element borrow ends with `drop cell`
before `recombine_rows` restores the full ordered view. The restored view has
three rows and two columns, and element `(1, 1)` is still `4`; the cell changed
in the first row is now `12`.

A larger program can route rows into groups with `take_row` and `append_rows`,
apply a layout with `try_row_layout`, process elements, and then recombine the
ordered groups. Keep that split/take/append/recombine shape when you use the row
API; it gives the compiler the information it needs about each group's origin
and coverage.

### Tasks and shared state

`spawn(work)` runs a zero-argument callable in a new task. The parent can
continue immediately. `join(move task)` waits for completion and returns the
worker's result. Every normal path out of the spawning activation must join
the task. A helper can consume the handle and join on the caller's behalf.
The interpreter interleaves runnable tasks at MIR instruction boundaries.

The native runtime assigns each task to one worker thread. Tasks on different
workers can compute in parallel.
Each worker runs its ready tasks in FIFO order. A join on an unfinished child
suspends the caller and lets its worker run another task. The child publishes
its result and wakes the caller on the caller's worker. A running task keeps
its worker until it waits or returns. A busy loop can therefore delay other
tasks assigned to that worker.

Set `SOME_WORKERS` to an integer from 1 to 256 to select the native worker
count. The default is 2. Set `SOME_SCHEDULER_STATS=1` to write one line to
standard error on normal scheduler shutdown. The line includes the number of
workers, tasks created and completed, parks, wakeups, the largest ready queue
on any worker, stacklet growths, calls that borrowed a worker stack, and the
largest individual stacklet in bytes.
The task counts include the root task. A scalar-only entry can run directly
on the process stack and skip scheduler startup.

```text
fn main() -> void {
    let count: Atomic<i64> = atomic(0);
    let t = spawn(|| with (p = &count) atomic_fetch_add(p, 1));
    atomic_fetch_add(&count, 1);
    join(move t);
    print_i64(atomic_load(&count));
}
```

This program prints `2` under either task order. Atomic operations use
sequential consistency. Strong compare-exchange returns `Ok(previous)` on
success and `Err(observed)` on mismatch. Integer fetch operations abort on
overflow. Use `request_cancel(&task)` to request cancellation. Workers poll
`cancel_requested()` and return an ordinary result.

`shared(value)` parks a value in stable storage. `retain(&group)` creates
another lifetime handle. `try_claim(&group)` returns `Some(claim)` to one
claimant or `None` when another claimant holds the package. Borrow the payload
with `claim_mut(&mut claim)`. End the borrow and call `publish(move claim)`
to make the updated package available. `release(move group)` or ordinary
handle cleanup releases a lifetime claim.

### Completion events

Import `/wait` to wait for a completion from another task or an external
producer. An `Event` starts pending and stays ready after its first signal.
Any number of tasks can wait on it. A signal publishes the producer's
preceding writes. A later wait returns immediately.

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

Create a group with `selector()`. Each successful `add(&group, &event)`
returns `Some(index)` and retains the event. `select(&group)` waits for
one of the members present when the call starts and returns its zero-based
index. If several members are already ready, it chooses the first in
registration order. Selection leaves each event's ready state intact and
removes that waiter's subscriptions before resuming it.

Use `retain_selector(&group)` to pass another owner to a task.
`cancel(&group)` wakes all tasks selecting on that group. A canceled
group rejects new members. An empty or canceled group returns `None` from
`select`. Cancellation affects only the group. Producers remain responsible
for their I/O, and callers still join every task they spawn.

A native extension can take the borrowed opaque handle supplied by
`with_event_handle(&event, callback)`. C shims can include `some_event.h`.
An asynchronous producer calls `some_event_retain` before the callback
returns. It writes the result, calls `some_event_signal`, then releases its
reference with `some_event_release`. The consumer can read the result
after `wait` or `select` returns. Keep buffers and result storage alive
until the producer has finished accessing them.

`after_ms(delay: u32)` creates an event that becomes ready after the
specified number of milliseconds. Add it to a selector to set a deadline.
A zero delay creates an already-ready event. `sleep_ms(delay)` waits for a
timer directly. A timer keeps its own reference until it fires, even if the
caller cancels its selector.

## 13. The command line, diagnostics, and dumps

The regular workflow is `check` while you develop and `run` when you want
output. `check` is silent on success. `run` checks first and then executes
`main`.

Exit codes are stable:

| Code | Meaning |
| --- | --- |
| `0` | Success. |
| `1` | Source rejected by syntax, type, or ownership checks. |
| `2` | Usage, I/O, resource limit, or unsupported feature. |
| `3` | Source abort or a checked runtime abort. |
| `4` | Internal defect. |

Diagnostics go to stderr and have stable family prefixes: `S` for syntax, `T`
for types and names, `C` for ownership and borrow violations, `R` for resource
limits, and `I` for usage, I/O, unsupported features, and internal checks. They
name source types and constructors, not compiler-internal identifiers. An
unknown constructor or record type is an ordinary source error, not an internal
defect. A rejected program looks like this:

```text
fn main() -> void {
    let @x: i64 = 1;
    let y: i64 = move x;
    let z: i64 = x;
    let _ = (y, z);
}
```

Running `check` reports an ownership error. The important part is:

```text
error[C001]: copy requires a readable value
```

The process exits `1`, and no program runs. The later use of `x` is rejected
because `move x` left it vacant.

A runtime abort is different. A source `abort()` stops immediately, exits `3`,
preserves output already written, and does not run language cleanup. Checked
runtime failures such as an out-of-bounds index, integer overflow, division by
zero, or an invalid numeric conversion also exit `3`. For example:

```text
fn main() -> void {
    print("start\n");
    let @i: i64 = 0;
    while (true) {
        i += 1;
    }
}
```

The default `run` budget is 500,000 instructions. This program prints `start`
and then stops with an `R004` instruction-limit diagnostic and exit code `2`:

```text
start
error[R004]: instruction limit reached
```

The output already written is kept. Resource exhaustion is reported as an
incomplete run rather than a normal result.

The `dump` commands are for inspection:

```sh
some-lang dump mir <file>
some-lang dump schema <file>
some-lang dump analysis <file>
```

A dump begins with a stable header naming the mode, source, and format.
`dump schema` shows the prepared body shapes and does not require a successful
analysis. `dump mir` shows the lowered program. `dump analysis` requires a
successful analysis of `main`; if analysis fails, its standard output contains
only `analysis rejected` or `analysis incomplete`, while the diagnostics still
go to stderr. A failed schema dump similarly prints `schema dump incomplete`,
and an unknown dump mode is a usage error. These dumps are useful when you want
to see what the compiler prepared, but you do not need them for ordinary
development.

## 14. C FFI, unsafe calls, and shadow functions

The C FFI lets a some-lang program call C functions. A native build links those
calls to C symbols. The interpreter can check and analyze the program, but it
reports an unsupported operation if execution reaches a C call.

### Declarations and C shims

Declare an opaque C handle with `extern "C" type`. Declare each C function
with its C symbol name and a `model` block:

```text
extern "C" type Database;

extern "C" fn dbshim_open() -> Database model {
    model_unknown::<Database>()
}

extern "C" fn dbshim_close(db: Database) -> void model {}
```

The compiler assumes that an external call can park the current task, even
with an empty model. Use `no_park` when the C implementation cannot park
the task.

```text
extern "C" fn byte_count(bytes: &[u8]) -> usize no_park model { len(bytes) }
```

The compiler trusts this promise about the C implementation. It still checks
callbacks and cleanup. Ordinary some-lang functions inherit the effects of
the operations they call. A blocking C call still occupies its worker thread.
For asynchronous I/O, a shim can start the operation and signal a `/wait`
event on completion. The some-lang caller can wait on that event.
[Completion events](#completion-events)

The handle is a nullable, typed C pointer. Use `ffi_is_null(handle)` to test
it. A handle is copyable and names the same C object after each copy. Keep
handles private inside an owning some-lang type, and use that type's destructor
to release the C resource. Handles belong to the thread where the C function
returns them. The checker rejects moving a handle between tasks or publishing it
through shared storage.

The FFI supports scalar values, opaque handles, byte slices, and
synchronous callbacks. It does not expose C struct layout in some-lang. Use a C
shim to read or write C structs, adapt platform-specific C types, or manage a C
object that must keep its address. The some-lang wrapper can then provide the
public API and own the returned handle.

The compiler generates a C prototype header from the declarations. It includes
that header when it compiles each `--c-shim` source file. Clang reports a
signature mismatch during the build.

| some-lang type | C parameters and results |
| --- | --- |
| `i8` through `i64`, `u8` through `u64` | Corresponding `intN_t` or `uintN_t` |
| `usize`, `bool`, `f32`, `f64` | `size_t`, `_Bool`, `float`, `double` |
| Opaque handle | `void *` |
| `void` result | `void` |
| `&[u8]` parameter | `const uint8_t *` and `size_t` length |
| `&mut [u8]` parameter | `uint8_t *` and `size_t` length |
| `fn(A, B) -> R` parameter | Callback pointer and a separate `void *` context |

Callback arguments and results must be scalars or opaque handles. A callback
may also return `void`.

The adapter copies a byte slice into contiguous storage before the C call.
It copies a mutable slice back after a normal return. The C function and any
callback must stop using those addresses before the call returns.

Pass C sources with `--c-shim`. Use `-I` for C header directories, `-L` for
library directories, and `-l` for libraries. These paths are relative to the
working directory. FFI compilation uses the Clang selected when building
some-lang. Set `SOME_LANG_BITCODE_CLANG` if that Clang moves. The final link
uses `SOME_LANG_CLANG` or `clang` from `PATH`.

With the SQLite development headers and library installed, run this command
from the repository root:

```sh
some-lang build examples/sqlite/main.lang --c-shim examples/sqlite/shim.c -lsqlite3 -O2 -o sqlite-demo
./sqlite-demo
```

The [some-lang wrapper](../examples/sqlite/sqlite.lang), [C shim](../examples/sqlite/shim.c),
and [integration tests](../tests/ffi_sqlite.rs) show its error and buffer cases.

### Unsafe calls

Inside a function, call an imported C function directly inside an `unsafe`
block:

```text
fn main() -> void {
    let database = unsafe { dbshim_open() };
    if (!ffi_is_null(database)) {
        unsafe { dbshim_close(database); }
    }
}
```

An imported function cannot be stored as a callable value. Write a some-lang
wrapper when callers need a checked callable API. An `unsafe` block permits
the C call; it does not check whether the C function obeys its declaration.
The binding author must verify the symbol, C signature, ownership, thread use,
and pointer lifetime.

### Shadow functions

The `model` block is an analysis-only body for one C function. The checker
uses it as the function body when it checks a call. A native executable calls
the C symbol and does not execute the model. The interpreter stops at the C
call.

Write a model by translating the C function's externally visible behavior into
some-lang statements. The model must show every possible result, every write
through a mutable byte slice, and every callback call. It does not need to
describe C operations that cannot affect some-lang ownership, borrowing,
cleanup, callbacks, or mutable byte slices. It cannot express that C retains a
slice pointer or callback context. Those addresses expire when the C call
returns. If C needs data later, copy it into C-owned storage and return an
opaque handle.

#### Match a C function

This C function writes one byte when the destination is non-empty. It returns
`-1` for an empty destination and `1` after writing:

```c
#include <stddef.h>
#include <stdint.h>

int32_t write_first(uint8_t *dst, size_t len) {
    if (len == 0) return -1;
    dst[0] = 42;
    return 1;
}
```

Declare the same ABI in some-lang and put the behavior in `model`:

```text
extern "C" fn write_first(dst: &mut [u8]) -> i32 model {
    if (len(&*dst) == 0) { return -1; }
    dst[0] = 42;
    1
}
```

The empty-slice branch returns before writing. The other path writes exactly
`dst[0]` and returns `1`. If the model only returned `model_unknown::<i32>()`,
it would omit the write. The native C call could then change a byte that the
checker believes C leaves unchanged.

Use this procedure for each declaration:

1. List each possible C return value and the condition for that result.
2. List each byte range C can write on that path.
3. List each callback call, including how many times it can occur and in what
   order.
4. Write branches and effects in the same order as the C function.
5. Compare every model path with the C implementation.

The model may allow behavior that the C function cannot produce. That is
conservative, but it can make callers fail analysis. The model must not omit a
behavior that C can produce. The checker validates the some-lang model. It
cannot prove that the C implementation follows it.

#### Represent a C-side choice

`model_unknown::<T>()` means that the model can receive any value of type `T`
at that point. It is a nondeterministic value written by the model author. It
does not read a value from C, call C, or run in the native executable. Use it
when C's choice is not determined by the model's parameters or earlier model
state. It supports scalar types and opaque C handles. Each evaluation can
produce a different value.

For example, C calls a helper that makes a choice from C-owned state:

```c
#include <stdlib.h>
#include <stdint.h>

_Bool c_side_condition(void) {
    return (rand() & 1) != 0;
}

int32_t choose(int32_t left, int32_t right) {
    return c_side_condition() ? left : right;
}
```

Give the helper its own binding. Its `model_unknown` represents the `_Bool`
returned by that C function. The `choose` model calls the helper model and
uses the returned value to select a branch:

```text
extern "C" fn c_side_condition() -> bool model {
    model_unknown::<bool>()
}

extern "C" fn choose(left: i32, right: i32) -> i32 model {
    if (unsafe { c_side_condition() }) { left } else { right }
}
```

The unknown `bool` stands for the result of the C helper call. The true branch
represents C returning `left`. The false branch represents C returning
`right`. The model author chooses this correspondence after reading the C
implementation. `model_unknown` does not discover or verify it. If the helper
has no some-lang binding, put `model_unknown::<bool>()` directly in the
`choose` model instead.

Use the same parameter or expression when the C result depends on modeled
inputs. Use a literal when the C contract fixes a constant result. Use
`model_unknown::<T>()` only when C can return a value that the model cannot
derive from its inputs or state. An unknown handle can be null or non-null. A
model that returns a fixed success code promises that C cannot return an error
on that path.

#### Compose another binding

A model can call another declared C function. The call must use `unsafe`, and
the checker applies the called function's model. The `choose` model above
reuses the `c_side_condition` binding at the point where its C implementation
calls that helper. At runtime, the executable calls the C `choose` symbol, and
the C implementation calls its C helper. The model call only affects analysis.

#### Model callback counts

Model callback calls with ordinary control flow. A direct call means exactly
one call. An `if` means zero or one call. A `while` means zero or more calls:

```text
extern "C" fn visit(@callback: fn(i64) -> void) -> void model {
    while (model_unknown::<bool>()) {
        callback(model_unknown::<i64>());
    }
}
```

Each loop condition is a fresh C-side choice. It may stop the loop before the
first callback or after any later callback. Each callback argument is also
unknown. Use a direct call if C calls exactly once. Use `if` if C calls zero or
one time. The checker analyzes every possible callback path. If C can call
more than once, the model must preserve that possibility so the checker can
reject callbacks that consume a capture on the first call and cannot run again.

An empty model promises that C preserves the modeled resource state and
calls no callbacks. A function that only releases a C resource can have an
empty model because the checker does not track the C-side state of the handle.

### Callback rules

A callback parameter has a fixed C ABI. The generated adapter passes a C
function pointer and a context pointer to the shim. The shim passes that context
as the callback's first argument. The callback runs on the calling thread,
before the C function returns. The shim can call it zero or more times when
the model permits those calls. Calls must run one at a time. The native
compiler must prove that the callback and its cleanup can finish without
parking. For example, a callback that can reach `join` fails this check.

The shim must serialize callback calls. It must not re-enter the same callback
before the active invocation returns, retain the callback or its context after
the C call, or unwind through the adapter with an exception or nonlocal jump.
The model and the C shim must describe the same callback count and ordering.

## 15. Interfaces and receiver calls

### Require an operation with `T: Format`

Suppose a function prints a distance in metres. The caller owns the distance.
The function needs to borrow it and call its formatting operation. The
standard library supplies two names for this purpose.

```text
export interface<T> fn format(value: &T, out: &mut Formatter) -> void;
export interface Format = format;
```

The first declaration gives the operation its name and signature. An
implementation supplies the body for a particular receiver type `T`.
The second declaration names a constraint. A type satisfies `Format` when
it has a matching implementation of `format`. Write `Format` in a bound,
call `format(value, out)` in an expression, and write `impl format` when
you supply the body. A single-operation bound can also use the operation
name directly.

Save this program as `main.lang`. With `import /fmt as fmt;`, the exported
names have the prefix `fmt::`. From the repository root, run
`target/release/some-lang --std-root std build main.lang -o distances`, then `./distances`.

```text
import /fmt as fmt;

struct Distance { metres: i64; }

impl fmt::format(distance: &Distance, out: &mut fmt::Formatter) -> void {
    fmt::format(&(*distance).metres, out);
    fmt::write_bytes(out, " m");
}

fn print_one<T: fmt::Format>(value: &T) -> void {
    fmt::println("{}", &[value]);
}

fn main() -> void {
    let walk = Distance { metres: 12 };
    let ready = true;
    print_one(&walk);
    fmt::println("walk={} ready={}", &[&walk, &ready]);
}
```

```text
12 m
walk=12 m ready=true
```

In `print_one(&walk)` the compiler infers `T = Distance` from the argument.
It checks the bound and selects the `Distance` implementation. Inside that
implementation the receiver of the next `fmt::format` call is `&i64`, so
the compiler selects the integer implementation. If you remove the
`Distance` implementation, `print_one(&walk)` fails at compile time.
A similarly named ordinary function does not satisfy the bound.

The type `T` is still available in the generic function. For example, a
signature `fn show_and_return<T: fmt::Format>(x: T) -> T` can borrow
`&x` to print it and then return `move x` with its original type.
The bound gives the body a callable operation. The usual rules for moving
and borrowing the particular value still apply.

### Mix receiver types with `&dyn Format`

In the second call, `println` accepts `args: &[&dyn fmt::Format]`. Read
the type from the inside out. Each `&dyn fmt::Format` borrows one value
whose concrete type may differ from its neighbour's. The outer slice
contains those references. Here is the same call with the intermediate
array written out. Replace the `fmt::println` line in `main` with these lines.

```text
let args: [&dyn fmt::Format; 2] = [&walk, &ready];
fmt::println("walk={} ready={}", &args[..]);
```

The expected element type tells the compiler to convert each concrete
borrow to an interface view. At each conversion the compiler checks the
bound for the concrete type. The view keeps a reference to the original
value and enough information to select its implementation. Inside
`println`, the library calls `format(args[i], out)` for each placeholder.
At run time, element zero selects the `Distance` body and element one
selects the Boolean body. Formatting reads the original `walk` and
`ready` through their shared borrows.

Use a generic parameter when the signature needs to name the receiver
type again. Two arguments of type `&T` in one call have the same `T`.
Use a dynamic view when a branch, a returned reference, or an element
can select among several receiver types. A function can also accept a
bounded type and return a view of its argument.

```text
fn as_format<T: fmt::Format>(x: &T) -> &dyn fmt::Format { x }
```

The returned view keeps the borrow of `x`. To see where the borrow ends,
replace the body of the distance program's `main` with these lines and
include the `as_format` function above.

```text
let @walk = Distance { metres: 12 };
{
    let view = as_format(&walk);
    fmt::println("{}", &[view]);
}
walk.metres = 20;
print_one(&walk);
```

This prints `12 m` and then `20 m`. Move the assignment just before
`fmt::println` and the compiler rejects the write. The later call still
reads `walk` through `view`. A collection that stores the view keeps the
same borrow.

### Implement an operation for a family of types

Put the implementation's own type parameters immediately after `impl`.
The following declarations extend the distance program. Each field can
use the formatting operation because the implementation requires
`T: fmt::Format`.

```text
struct Pair<T> { first: T; second: T; }

impl<T: fmt::Format> fmt::format(pair: &Pair<T>, out: &mut fmt::Formatter) {
    fmt::format(&(*pair).first, out);
    fmt::write_bytes(out, " / ");
    fmt::format(&(*pair).second, out);
}
```

Add the following lines inside `main` to print `12 m / 20 m`.

```text
let route = Pair { first: walk, second: Distance { metres: 20 } };
print_one(&route);
```

For this call the compiler matches `Pair<Distance>` against `Pair<T>` and
checks `Distance: fmt::Format`. The implementation inherits the
operation's result type when it omits `-> void`. Parameter types and any
written result type must agree with the operation after substitution.

The compiler collects implementations from every module the entry file
imports, directly or indirectly. Use `export` on an operation or alias
that callers in other modules need to name. Put a plain `impl` in a loaded
module, as the distance program does for the imported `fmt::format`.
A call needs one applicable implementation. Adding a second implementation
for `Pair<Distance>` makes `print_one(&route)` ambiguous because both
implementations apply. Import order gives neither one priority.

### Define an operation with a receiver-dependent result

A reader can supply its own item type. The arrow in `<C -> Item>` states
a **functional dependency**. Once the receiver type `C` is known, all
implementations for that `C` must agree on `Item`. The program below lets
a generic function return that item and lets another function call readers
whose item type is fixed to `i64`.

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

This prints `7 7`. In `impl read<i64>(c: &Count)`, the parameter supplies
the receiver type `Count`, and the written type argument supplies `Item`.
A second `impl read<bool>(c: &Count)` would contradict the dependency.
An interface can have several inputs. With `<F, In -> Out>`, the pair
`(F, In)` determines `Out`.

In `Reader<Item = _>`, the underscore asks the compiler to obtain the
output from the implementation. `Item` is the name that `read_one` gives
that type in its own declaration. The caller can write `read_one::<Count>(&c)`.
A generic generator can use the same bound and `yield c.read()`.
A struct can use the name in its fields, as in
`struct Cached<C: Reader<Item = _>> { source: C; value: Item; }`.
The `value` field of `Cached<Count>` has type `i64`.

In `&dyn Reader<i64>`, the caller may choose the receiver at run time, and
every such call returns `i64`. Supply all interface arguments other than the
receiver when you write a dynamic view. Each operation in the view must
take `&T` or `&mut T` as its first parameter, where `T` is the erased
receiver type. Other parameters and the result must have types the caller
can name independently of `T`. For example, an operation
`interface<T> fn duplicate(x: &T) -> T;` can be a generic bound. Writing
`&dyn duplicate` fails because the caller cannot determine the result type.
Expose a result that callers need as an interface argument, as `Reader<i64>`
does here.

### Combine operations and borrow a mutable receiver

A constraint alias can collect several operations. In this program,
`Counter` includes both a read and a write. A function that calls both
operations takes an exclusive view. Its caller lends the original counter
for the call and then reads the updated value.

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

This prints `7 7`. The exclusive view permits both calls. A shared
`&dyn get` permits reads. The compiler rejects `&dyn Counter` because
`add` requires exclusive access. If an operation returns a reference into
the receiver, the result continues to borrow that storage. For example,
if a call returns `&mut i64` to a counter field, finish using that
reference before borrowing the whole counter again.

For an API that only reads, the choice of constraint changes which
callers can use it.

| Constraint alias | Which receivers qualify |
| --- | --- |
| `interface Counter = get + add;` | The type implements both operations. |
| `interface ReadOnly = Counter - add;` | The type implements `get`. A type that also implements `add` still qualifies. |
| `interface Fixed = get + !add;` | The type implements `get` and has no applicable `add` implementation. |

A shared view can expose fewer operations. Add these declarations beside
the counter example. A call to `just_get` preserves the original borrow
and gives the caller access to `get` alone.

```text
interface<T> fn is_zero(n: &T) -> bool;
impl is_zero(n: &i64) { *n == 0 }
interface Inspect = get + is_zero;
fn just_get(n: &dyn Inspect) -> &dyn get { n }
```

Recovering `is_zero` from the result fails. Its absence from the view
leaves its presence on the underlying type unknown. For the same reason,
converting `&dyn ReadOnly` to `&dyn Fixed` fails. Ambiguity in the lookup
of `add` also fails an absence check.

The current compiler rejects a direct return of an `&mut dyn Counter`
parameter as `&dyn ReadOnly`. To read a counter after a mutation, finish
the exclusive call and borrow the original counter again. For example,
after `advance(&mut n)` returns, write `let view: &dyn get = &n;`.

An `unsafe interface` can assign an obligation to implementers. Document
that obligation with the declaration and use `unsafe impl` for each
implementation. Calling its operation needs only the permissions in the
function signature.

### Use receiver calls and pass operations as callbacks

The `= .read` in the reader declaration makes `read` available as a
receiver selector. In `read_one`, the parameter `c` already has type
`&C`, so `c.read()` calls `read(c)`. In `main`, `c` owns a `Count`,
so `c.read()` calls `read(&c)`. The declaration supplies the selector.
An ordinary function can also name its receiver explicitly. For example,
`fn add(delta: i64, n: &mut i64) -> void = n.add { *n += delta; }`
makes `count.add(3)` call `add(3, &mut count)` on a mutable `count`.
Arguments run in the parameter order of that ordinary call.

Only functions in scope participate. After `import math as m;`, write
`count.m::add(3)` for an exported selector. The receiver type selects a
candidate. Other arguments and the expected result do not break a tie.
An unqualified call to a callable struct field keeps its usual meaning.
Reading `value.field` without parentheses accesses the field.

Use the operation's function name to pass it as a callback. For the reader
above, the expected function type selects how the callback handles its receiver.
These statements can go inside the reader program's `main`. They print `7 7`.

```text
let concrete: fn(&Count) -> i64 = read;
let dynamic: fn(&dyn Reader<i64>) -> i64 = read;
print_i64(concrete(&c));
print(" ");
print_i64(dynamic(&c));
```

### Formatting rules

`fmt::println` writes to standard output. Each `{}` consumes the next
argument. Use `{{` and `}}` to print braces. Unmatched braces and an incorrect
argument count abort the call. Pass `&[]` for a line with no arguments.

All integer types, including `usize`, print in decimal. A Boolean prints
`true` or `false`, a `void` value prints `()`, and a byte slice writes
its bytes directly.

For a finite `f32` or `f64`, the formatter uses the fewest significant
decimal digits that round back to the input at its original precision.
For example, `0.1` at either precision prints as `0.1`. Decimal exponents
from -5 through 15 use fixed notation. Outside that range the formatter
uses a lowercase `e`, as in `1e-6` and `1e16`. An integral value in
fixed notation keeps `.0`. Special values print as `0.0`, `-0.0`, `inf`,
`-inf`, or `NaN`.

The example in the repository implements `fmt::format` for a two-dimensional
point. Build it with `target/release/some-lang --std-root std build examples/println.lang -o points`
and run `./points` from the repository root. [Example](../examples/println.lang) and
[formatting library](../std/fmt.lang).

### Files and standard streams

Import `/io` and build with `--std-root std`. Use `stdin()`, `stdout()`,
or `stderr()` to select a standard stream. Use `open_read(path)` to open an
existing file, `create(path)` to create or truncate one, and `append(path)`
to append to an existing or new file. Each returns `Result<File, IoError>`.
Paths are byte slices. An embedded zero byte is an error.

```text
import /io as io;
import /fmt as fmt;

fn report(path: &[u8], n: i64) -> Result<void, io::IoError> {
    let file = io::create(path)?;
    {
        let @out = fmt::formatter(io::descriptor(&file));
        fmt::write_fmt(&mut out, "count={}\n", &[&n])?;
    }
    io::close(move file)
}
```

`descriptor(&file)` borrows the file. Copies of the descriptor keep that
borrow alive. End the borrow before closing the file. Scope exit closes
an owned file. Use explicit `close` when the caller must handle a close error.

`read(fd, dst)` and `write(fd, src)` return `Result<usize, IoError>`.
If an operation must wait, the calling task can suspend and its worker can
run another task. The call returns after the transfer finishes. The original
buffer stays borrowed through completion.
A read changes only the first returned-count bytes. A zero count on a
nonempty read from a regular file, pipe, or stream socket means EOF.
A noncanonical terminal can return zero when its read timer expires or
its settings permit immediate return.
A write can accept fewer bytes than requested.
`write_all` continues at the first unwritten byte and reports `WriteZero`
if a write makes no progress. `IoError::Os(code)` carries a positive POSIX
error number. A failed write can leave a prefix in the destination.

The Darwin runtime uses dispatch sources to wait for pipes and sockets.
A pipe probe briefly enables `O_NONBLOCK` on the open file description.
Duplicate descriptors share this flag. The runtime restores the flag
before suspending or returning. Socket probes use per-operation flags.
A nonblocking pipe or socket returns `EAGAIN` when the operation would block.
Each open or terminal transfer runs on a separate thread. A FIFO open can
wait for its peer, and terminal reads honor the terminal's timing settings.
Close operations and ordinary file transfers use two serial queues.

| Helper | Result |
| --- | --- |
| `read_exact(fd, dst)` | Fills the entire slice. Early EOF returns `UnexpectedEof`. An empty destination succeeds. |
| `copy(src, dst, buffer)` | Reads until EOF, writes each chunk in full, and returns the byte count. |
| `read_to_end(fd, buffer)` | Reads the remaining bytes into a new `Array<u8>`. |
| `read_file(path, buffer)` | Opens the file, reads all bytes, closes the file, and returns the array. |
| `write_file(path, data)` | Creates or truncates the file, writes all bytes, and checks the close result. |

`copy`, `read_to_end`, and `read_file` take a caller-owned scratch buffer.
An empty scratch buffer returns `EmptyBuffer`. A failed transfer can leave
a prefix in the destination. Task cancellation is cooperative. A cancellation
request does not interrupt an outstanding transfer.

Writing to a pipe with no readers returns `IoError::Os(EPIPE)`. On macOS,
the runtime enables `F_SETNOSIGPIPE` on the pipe during the write and restores
the previous setting afterward. Duplicates of the pipe descriptor share this
temporary setting. The process keeps its existing `SIGPIPE` handler. Socket
writes suppress the signal for the individual send operation.

`fmt::println` writes to stdout and `fmt::eprintln` writes to stderr.
Both return `Result<void, io::IoError>`. Within a custom formatter, send
each byte to the supplied `out`. The formatter remembers its first write
error and skips later writes. `write_fmt` returns that error to the caller.
The prelude shortcuts `print` and `print_i64` abort on a write error.

## 16. Current limits

The language does not yet support:

- Automatic interface derivation, operator overloading, macros, default
  arguments, or variadic functions.
- Struct-like enum variants. Enum payloads use tuple-style syntax.
- A `String` construction or manipulation API. Use byte slices for text.
- General iterator adapters. The available collections are `Array<T>`,
  `Matrix<T>`, and `RowView<T>`.
- Async/await syntax, general source-level raw pointers, exceptions, or stack unwinding.
  Tasks use `spawn` and `join`. The C FFI boundary is described in Section 14.
