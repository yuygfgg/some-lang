# 01 Your First Program

This chapter uses some-lang to write a statistics function. The input is a set of measurements, where negative numbers indicate failed measurements. For example, among `12, -2, 7, 0, 9` there are four valid readings with a total of 28.

The program is built in three steps. First compute the contribution of a single reading to the total, then process the whole set with a loop, and finally add counting so that the same function can also compute an average.

## 1.1 Preparing the Compiler

Put [cvc5](../../../docs/cli.md#toolchain) on `PATH` for static analysis.
If `some-lang` is already installed, create `main.lang` in an empty
directory and start with the next section.

Building the compiler from source requires Rust, Cargo, Git, Elan for the
pinned Lean toolchain, and a C compiler. With rustup, you can select the
toolchain from the repository's `rust-toolchain.toml`. Run one of the
following commands in the repository root.

| Need | Command in the repository root |
| --- | --- |
| Learn the language, interpreted execution | `cargo build --release --no-default-features` |
| Also generate native executables | `cargo build --release` |

Both builds produce `target/release/some-lang`. The native backend requires LLVM 23.1 and Clang 23 on both platforms. You also need glibc development headers and a linker on x86-64 Linux, or the system SDK on arm64 or x86-64 macOS. To select a specific LLVM installation, set `LLVM_SYS_231_PREFIX` to the directory containing `bin/llvm-config`.

The interpreter can run pure computations without LLVM. **Printing also uses the C bindings**, so running the programs below requires Clang. Projects with native packages (such as networking or SQLite) also require CMake 3.20+ and a C/C++ toolchain. The standard library ships with the compiler.

```sh
export PATH="$PWD/target/release:$PATH"
some-lang --help
practice=$(mktemp -d)
cd "$practice"
```

## 1.2 Your First Program

Save the following program as `main.lang`. It produces the same output as `print("Hello, world!")` in Python.

```some-lang
import /fmt as fmt;

fn main() -> void {
    @(fmt::println) { "Hello, world!" };
}
```

Run the following commands in the directory containing the file.

```sh
some-lang check main.lang
some-lang run main.lang
# the following two lines also work when the native backend is enabled
some-lang build main.lang -o hello
./hello
```

`check` checks the source program and produces no output when it passes. `run` runs the program with the interpreter and produces the following result.

```output
Hello, world!
```

The program starts in `main`. The keyword `fn` introduces a function. The empty parentheses mean that `main` takes no arguments. The return type `void` means that the function returns no computed result. Braces enclose the function body.

`import /fmt as fmt;` makes the [formatting module](../../../std/fmt/README.md) available under the name `fmt`. The compiler expands `@(fmt::println) { "Hello, world!" }` into code that writes the text and a newline. You can put a value or an expression between the braces.

With the native backend enabled, `build` can also produce a standalone executable. Both `run` and `build` check the source first. Because compile-time transformations and their C dependencies may execute during checking, verify that the source and dependencies are trusted before compiling.

> Source files are UTF-8 encoded, so non-ASCII characters may appear in strings and comments. Identifiers consist of ASCII letters, digits, and underscores and cannot begin with a digit. `//` starts a line comment, and `/* ... */` denotes a non-nesting block comment.

## 1.3 Function Parameters and Return Values

Consider a single measurement. A valid reading contributes its own value to the total; a failed measurement contributes 0. In Python this rule can be written as a function.

```python
def contribution(x):
    if x >= 0:
        return x
    else:
        return 0
```

The corresponding some-lang program follows. Save it as a new `main.lang`; after running it, you will see the sum of the two calls.

```some-lang
import /fmt as fmt;

fn contribution(x: i64) -> i64 {
    if (x >= 0) { x } else { 0 }
}

fn main() -> void {
    let good = contribution(12);
    let bad = contribution(-2);
    @(fmt::println) { good + bad };
}
```

```output
12
```

`contribution` takes and returns `i64`, a 64-bit signed integer. On the first call, parameter `x` is 12 and the function returns 12. On the second call, `x` is -2 and the function returns 0. `let` binds the two results to `good` and `bad`; the compiler infers the types of both variables from the return type.

The Python example executes `return` in each branch. In some-lang, the whole `if` is an expression, so its value can be used directly. The following form is equivalent to the original function body.

```text
let amount = if (x >= 0) { x } else { 0 };
return amount;
```

The condition `x >= 0` has type `bool`. When `x` is 12, the condition holds and the value of `if` comes from the first branch `{ x }`. When it does not hold, the value comes from the second branch `{ 0 }`. Both branches produce integers, so the result can be assigned to the same variable.

In some-lang, if the final expression of a block has no semicolon, its value is the value of the entire block. The function body itself is also a block, so the original program can use the value of `if` as its return value.

**Effect of semicolons**

Change `{ x }` to `{ x; }` and run `some-lang check main.lang`. The compiler rejects `x;` because the statement leaves an integer unused. An expression statement must produce `void` or diverge. To discard a value deliberately, write `let _ = x;`. That block now produces `void`, so the other branch must also produce `void` or diverge.

Here `@(fmt::println)` writes the sum in decimal. A write error terminates the program. [Chapter 8](08-io.md) explains how to handle write errors.

## 1.4 Iterating over an Array and Accumulating

Expanding the Python sum expression from the introduction into a loop reveals the state that must be retained across iterations. After each item is processed, `total` equals the sum of all valid readings seen so far.

```python
total = 0
for x in readings:
    total += contribution(x)
```

In some-lang, a variable declared with ordinary `let` cannot be reassigned. The loop updates the accumulator on every iteration, so `let @sum = 0;` declares a mutable `sum`. Without `@`, the compiler reports an error at the statement that updates `sum`.

Writing the loop as a function lets the caller specify the array range to summarize.

```some-lang
import /fmt as fmt;

fn contribution(x: i64) -> i64 {
    if (x >= 0) { x } else { 0 }
}

fn total(xs: &[i64]) -> i64 {
    let @sum = 0;
    for (x in xs) {
        sum += contribution(*x);
    }
    sum
}

fn main() -> void {
    let readings = [12, -2, 7, 0, 9];
    @(fmt::println) { total(&readings[..]) };
    @(fmt::println) { total(&[]) };
}
```

```output
28
0
```

The first call passes `&readings[..]`, a read-only borrow of the entire array. The parameter `xs: &[i64]` means that the function accepts a contiguous sequence of integers; such a sequence is called a **slice**. Passing `&readings[1..3]` instead would make the function process only the two numbers at indices 1 and 2, producing 7. Chapter 3 covers slices in more detail.

`for (x in xs)` visits the elements of the slice in order. The loop variable `x` is a reference to the current element and has type `&i64`. `contribution` accepts an integer, so the call uses `*x` to read the value the reference points to. The table below shows the result of each iteration.

| `*x` in this iteration | `contribution(*x)` | `sum` after this iteration |
| ---: | ---: | ---: |
| 12 | 12 | 12 |
| -2 | 0 | 12 |
| 7 | 7 | 19 |
| 0 | 0 | 19 |
| 9 | 9 | 28 |

The second call passes an empty slice, so the loop body never executes and the function returns the initial value 0. The accumulator's initial value therefore determines the result for empty input. Summation can start at 0, and a product can start at 1. If a maximum starts at 0, a set of all-negative inputs also yields 0. Chapter 4 explains how to represent the state before any number has been read.

## 1.5 Returning Multiple Values with a Tuple

Computing the average also requires the number of valid readings. In the table above, -2 and 0 both contribute 0 to the sum, but only the latter should count. `contribution`'s return value can no longer distinguish these cases, so the decision to count must be based on the original reading.

```some-lang
import /fmt as fmt;

fn summarize(xs: &[i64]) -> (usize, i64) {
    let @count: usize = 0;
    let @sum = 0;
    for (x in xs) {
        if (*x >= 0) {
            count += 1;
            sum += *x;
        }
    }
    (count, sum)
}

fn main() -> void {
    let (n, total) = summarize(&[12, -2, 7, 0, 9]);
    @(fmt::println) { "{} {}", n, total };
}
```

```output
4 28
```

`(count, sum)` combines two values into a **tuple**. The return type `(usize, i64)` specifies the type of each component. At the call site, `let (n, total)` destructures the tuple in the same order, binding the first component to `n` and the second to `total`.

The count, like an array length, has type `usize`. The first `{}` in the format string displays `n`. The second displays `total`. The space between them appears in the output. The formatter supports both `usize` and `i64` directly.

The statistics function is now complete. The following sections use several independent examples to further illustrate loops, scopes, and numeric operations.

## 1.6 Ranges and Recursion

The following two functions compute the sum of the first n non-negative integers using a loop and recursion, respectively. The `continue` in the loop demonstrates how to skip the rest of the current iteration. Since adding zero does not change the sum, the loop could also start at 1.

```some-lang
import /fmt as fmt;

fn series(n: i64) -> i64 {
    let @s = 0;
    for (i in 0..n) {
        if (i == 0) { continue; }
        s += i;
    }
    s
}

fn recursive(n: i64) -> i64 {
    if (n <= 1) { return 0; }
    n - 1 + recursive(n - 1)
}

fn main() -> void {
    let @n = 0;
    while (true) {
        if (series(n) != recursive(n)) { abort(); }
        if (n == 5) { break; }
        n += 1;
    }
    @(fmt::println) { series(n) };
}
```

```output
10
```

The half-open range `a..b` corresponds to Python's `range(a, b)`: it includes the start and excludes the end. If `a >= b`, the range is empty. `break;` exits the innermost loop, while `continue;` proceeds to the next iteration of that loop.

`main` compares the two functions' results for different inputs in sequence. If the results differ, it calls `abort()` to terminate the program. Its return type is `never`, meaning control never returns to the caller. Termination this way does not run destructors.

The recursive function decomposes the sum of the first n terms into the last term plus the sum of the first n − 1 terms. For example, `recursive(4)` equals `3 + recursive(3)`, and `recursive(3)` equals `2 + recursive(2)`. When the argument reaches 1, the function returns 0 directly and the recursion ends.

Functions can recurse directly or mutually; definition order does not affect calls. If recursion depth grows with input size, a loop is usually more appropriate.

## 1.7 Variable Scope

Braces delimit the scope of local variables. An inner block can declare a variable with the same name as one in the outer scope. After entering the inner variable's scope, the name refers to the new variable; after leaving it, the name refers to the outer variable.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let n = 3;
    {
        let n = n + 1;
        @(fmt::println) { n };
    }
    @(fmt::println) { n };
}
```

```output
4
3
```

In the inner `let n = n + 1;`, the `n` on the right still refers to the outer variable. After initialization, the inner `n` is 4 while the outer value remains 3. This is called **shadowing**.

A variable with the same name cannot be declared twice in the same scope. To update an existing variable, declare it with `let @n` and then modify it with `n += 1;`. A parameter can also be written `@n: i64`; in that case the function modifies a copy of the passed integer. `let @answer: i64;` can defer initialization, but on every execution path the variable must be assigned before its first read.

[Chapter 2A](02a-conditions.md#2a1-state-the-requirement-at-the-access)
shows how the checker decides whether two separate tests cover every path.

## 1.8 Numeric Types and Conversions

Suppose the total of two measurements is 5. Integer division `5 / 2` produces 2, and converting afterward with `as f64` still yields only 2.0, because integer division has already discarded the fractional part. To obtain 2.5, convert both operands before dividing: `(total as f64) / (n as f64)`. Before computing an average, also handle the case where the valid count is zero.

The table below lists common numeric types and their conversion rules.

| Form | Inference and conversion |
| --- | --- |
| `42`, `1_000`, `0xff`, `0b101` | Defaults to `i64`. Context may also specify `i8/i16/i32/i64`, `u8/u16/u32/u64`, or `usize` |
| `1.5`, `2e3` | Defaults to `f64`; `f32` is also available. Convert to floating point before dividing to obtain a fractional result |
| `len(xs)` | Returns the index type `usize`. Mixing with an existing `i64` requires an explicit conversion; converting a negative number to unsigned terminates the program |
| `x as i32` | Numeric conversion. Float-to-integer conversion truncates toward zero; NaN, infinity, or an out-of-range value terminates the program. Integer-to-float conversion may lose precision |
| `bit_cast::<i32, u32>(-1)` | Reinterprets a same-width number bitwise, producing 4294967295. Ordinary `(-1) as u32` terminates the program |

Integer addition, subtraction, multiplication, and division check for overflow; integer division truncates toward zero, and division by zero or an out-of-range shift amount terminates the program. Right-shifting a signed value preserves the sign. Floating-point operations follow the corresponding precision and include infinities and NaN. The boolean values `true` and `false` do not participate in numeric conversions.

Precedence from highest to lowest is postfix, prefix, `as`, multiplicative, additive, shift, `&`, `^`, `|`, range, [named infix call](07-operators.md), comparison, `&&`, `||`. Bitwise negation uses `~`, and logical negation uses `!`. Comparisons cannot be chained; write range checks as `0 <= x && x < 10`. Boolean `&&` and `||` short-circuit. Other operators evaluate their operands from left to right.

## 1.9 Receiver Selectors on Ordinary Functions

Suppose we adjust a reading by 2 before computing its contribution. We can write `contribution(adjust(2, reading))` or read the steps from left to right as `reading.shift(2).amount()`. Both spellings call the same two ordinary functions.

A **receiver selector** after the return type gives a function a name for dot calls and specifies which parameter receives the expression before the dot. The selector name can differ from the function name. Here `trace` prints each argument as it is evaluated.

```some-lang
import /fmt as fmt;

fn contribution(x: i64) -> i64 = .amount {
    if (x >= 0) { x } else { 0 }
}

fn adjust(by: i64, reading: i64) -> i64 = reading.shift {
    reading + by
}

fn trace(x: i64) -> i64 {
    @(fmt::println) { x };
    x
}

fn main() -> void {
    let amount = trace(7).shift(trace(2)).amount();
    @(fmt::println) { amount };
}
```

```output
2
7
9
```

| Declaration suffix | Dot call | Ordinary call |
| --- | --- | --- |
| `= .amount` | `reading.amount()` | `contribution(reading)` |
| `= reading.shift` | `reading.shift(2)` | `adjust(2, reading)` |

`= .name` selects the first parameter. With `= parameter.name` you can select any parameter by name. Fill that slot with the receiver, then fill the remaining slots from left to right. **Evaluate the resulting ordinary call in parameter order.** The example becomes `contribution(adjust(trace(2), trace(7)))`, so 2 prints before 7 even though `trace(7)` appears first in the source.

The selector belongs to the function declaration. An ordinary `fn` can offer dot syntax even for a built-in type such as `i64`. To pass the function itself as a value, use its declared name, such as `adjust`. The same selector syntax works on [generators](05-iteration.md) and [interface operations](06-interfaces.md). [Chapter 2](02-ownership.md#23-how-borrowing-restricts-access) shows how a dot call can borrow its receiver.

You can **overload a selector** in one module if the receiver types do not overlap. For example, two functions named `contribution` can both declare `= .amount` if one takes an `i64` and the other takes an `f64`. In `reading.amount()`, the type of `reading` selects the function. Give the functions distinct names if you also want to call them by name or pass them as values.

The other arguments and the expected result cannot disambiguate two matching selectors. If a selector comes from a module imported under an alias, put the qualifier after the dot, as in [`item.g::read()`](13-projects.md#131-modules-and-visibility).

## 1.10 Exercise: Change the Valid Range of Readings

Suppose the device now uses -1 to indicate a failed measurement, while other negative numbers represent sub-zero temperatures. Modify `summarize` so that `[-3, -1, 0, 5]` yields `(3, 2)`. Then verify with `[-1, -1]` and `[0, 0]` separately.

**Approach** Counting and summation should share the same validity test. The last two input sets both sum to 0, but their valid counts are 0 and 2. To decide whether the average is defined, check the valid count.

[Next chapter · Ownership and Borrowing](02-ownership.md) · [Contents](../SKILL.md)
