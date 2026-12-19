# 04 Data Types and Error Handling

Reading a line of measurement data may yield an integer, or it may encounter a blank line or a format error. If the program uses 0 for a blank line and -1 for an error, it can no longer distinguish those two outcomes from legitimate integers.

This chapter first discusses how to represent a missing numeric value, then extends that representation to cases where the reason for failure must be reported.

## 4.1 Representing Possibly Missing Values with Option

Chapter 1 noted that the accumulator's initial value determines the result for empty input. When computing the highest temperature, initializing the maximum with `let @best = 0;` produces the wrong result, 0, for `[-8, -3, -5]`. Using the first item as the initial value solves this problem, but empty input has no first item.

In Python, `best` can be initialized to `None` and assigned an integer once the first number is read. some-lang uses `Option<i64>` to express these two states. `Option::None` means that no value is currently present, and `Option::Some(n)` means that the integer value `n` is present. `Some(0)` and `None` are two different results.

```some-lang
import /fmt as fmt;

fn maximum(xs: &[i64]) -> Option<i64> {
    let @best: Option<i64> = Option::None;
    for (x in xs) {
        match (best) {
            Option::None => { best = Option::Some(*x); },
            Option::Some(old) => {
                if (*x > old) { best = Option::Some(*x); }
            },
        }
    }
    best
}

fn show(xs: &[i64]) -> void {
    match (maximum(xs)) {
        Option::None => { @(fmt::println) { "empty" }; },
        Option::Some(n) => { @(fmt::println) { n }; },
    }
}

fn main() -> void {
    show(&[-8, -3, -5]);
    show(&[]);
    show(&[0]);
}
```

```output
-3
empty
0
```

`match` evaluates the expression in parentheses once, then matches the result against each branch pattern in order. When it finds a matching pattern, the program executes the code to the right of the arrow.

`Option::Some(old)` performs two operations at once: it checks whether the variant of `best` is `Some` and binds the contained integer to `old`. That name is valid only in the corresponding branch. In the `None` branch, the program can store the first item directly without inventing a temporary value for a maximum that does not yet exist.

For the first input set, `best` changes as follows.

```text
before the loop      None
read -8              Some(-8)     first item, no previous value to compare
read -3              Some(-3)     new value is larger
read -5              Some(-3)     keep the current value
```

The type of `best` is always `Option<i64>`, while `*x` is an `i64`. Executing `best = Option::Some(*x);` wraps the integer in an optional value through the construction expression `Option::Some(*x)`. The pattern `Option::Some(old)` extracts the integer from the optional value. Writing `best = *x;` directly produces a type error.

## 4.2 Structs and Enums

A valid record contains both a line number and a value, and a `struct` can combine these two fields. Errors are represented differently. A format error must provide the line number, while an out-of-range value must also provide the original value. When an `enum` represents these mutually exclusive cases, each case is called a **variant**, and different variants may carry different data.

```text
Reading                         Problem
┌─────────┬─────────┐            BadNumber(line)
│ line    │ value   │                or
└─────────┴─────────┘            OutOfRange(line, value)
```

`Option` itself is an enum. Another commonly used enum, `Result<T, E>`, also has two variants: on success, `Ok` carries a value of type `T`, and on failure, `Err` carries an error of type `E`. `Option` is suitable for indicating whether a value exists, while `Result` lets the caller handle different failure reasons differently.

### Combining Result and Option

Return to the problem of reading input line by line. The function's return type is `Result<Option<Reading>, Problem>`, where the outer and inner types represent two independent decisions.

1. The outer `Result` indicates whether this line can be processed according to the rules. On a format error or an out-of-range value, the function returns an `Err` containing the reason.
2. The inner `Option` indicates whether a record was produced after successful processing. A blank line may be skipped legitimately, so it corresponds to success with no record.

For example, a blank line corresponds to `Ok(None)`, while the value 0 corresponds to `Ok(Some(Reading { line: 1, value: 0 }))`. Parsing and display are separated below: `decode` returns the processing result, and `show` decides how to display it.

### Parsing and Display

```some-lang
import /fmt as fmt;

struct Reading { line: usize; value: i64; }
enum Problem { BadNumber(usize), OutOfRange(usize, i64) }

fn decode(line: usize, text: &[u8]) -> Result<Option<Reading>, Problem> {
    if (len(text) == 0) { return Result::Ok(Option::None); }
    let n = match (parse_i64(text)) {
        Result::Ok(value) => value,
        Result::Err(_) => { return Result::Err(Problem::BadNumber(line)); },
    };
    if (n < -50 || n > 100) {
        return Result::Err(Problem::OutOfRange(line, n));
    }
    Result::Ok(Option::Some(Reading { line: line, value: n }))
}

fn show(line: usize, text: &[u8]) -> void {
    match (decode(line, text)) {
        Result::Ok(Option::Some(r)) => { @(fmt::println) { r.value }; },
        Result::Ok(Option::None) => { @(fmt::println) { "skip" }; },
        Result::Err(Problem::BadNumber(i)) => {
            @(fmt::println) { "bad line {}", i };
        },
        Result::Err(Problem::OutOfRange(_, x)) => {
            @(fmt::println) { "outside {}", x };
        },
    }
}

fn main() -> void {
    show(1, "+0");
    show(2, "");
    show(3, " 9");
    show(4, "101");
}
```

```output
0
skip
bad line 3
outside 101
```

`parse_i64` accepts an optional sign followed by at least one ASCII decimal digit. Whitespace, prefixes, separators, the empty string, and out-of-range values all produce `Result::Err(ParseError::Invalid)`. Here the error is converted into a business type carrying the line number, preserving the information the caller needs.

For `show(3, " 9")`, the input has two bytes and therefore does not enter the blank-line branch. The leading space makes integer parsing fail, and `decode` converts the parse error into `BadNumber(3)` with the line number and returns early. The third branch of `show` matches this result and binds the line number to `i`. For input `"101"`, integer parsing succeeds, and the error occurs in the subsequent range check.

If the final branch of `show` is deleted, the compiler reports that a variant remains unhandled. This is called **exhaustiveness checking**. Explicitly listing all variants has the advantage that, when a new variant is later added to `Problem`, the compiler can identify which matches need updating. The wildcard pattern `_` also matches variants added later, so it is appropriate when all remaining cases truly require the same handling.

### Construction and Pattern-Matching Syntax

- Struct fields **use semicolons in declarations and commas in construction**. Name every field and write `Reading { line: line, value: n }`. Public structs expose their fields by default; after marking a field `private`, other modules can construct the struct only through the provided functions.
- Enum branches are separated by commas, and payloads look like tuples. Both construction and matching use qualified names. The payload-free `Option::None` has no parentheses. When type inference lacks information from the other branch, annotate the binding or return value with the full generic type.
- `match (expression)` evaluates the expression once and checks exhaustiveness level by level. Integer and floating-point literal branches require a fallback; enums and booleans can be listed exhaustively. Matching has no fallthrough, guards, ranges, or alternative patterns, though branches may contain `if`. Unreachable branches are errors. Strings cannot be used as patterns.
- `let` and `for` accept only patterns that always succeed, such as `let Reading { line: _, value: x } = r;` or `let (a, @b) = pair;`. Tuple fields are written `pair.0` and `pair.1`. A one-element tuple is written `(x,)`. When two fields have the same type but different meanings, destructure early with `let (width, height) = size;` or use named fields to reduce the chance of swapping `.0` and `.1`. Ownership discarded with `_` is cleaned up.

## 4.3 Propagating Errors with `?`

Suppose two integers must be parsed, and failure of either parse should return that error. Using `match`, the first step can be written as follows.

```text
let x = match (parse_i64(a)) {
    Result::Ok(n) => n,
    Result::Err(e) => { return Result::Err(e); },
};
```

The second integer needs the same branch. Because both parses return encountered errors unchanged, the statement above can be shortened to `let x = parse_i64(a)?;`. On success, the expression's value is the parsed integer. On failure, the current function returns the corresponding error directly.

The `decode` function in the previous section must also add a line number, converting `ParseError` into `Problem`, so it must handle the error branch explicitly.

```some-lang
import /fmt as fmt;

fn pair(a: &[u8], b: &[u8]) -> Result<Array<i64>, ParseError> {
    let x = parse_i64(a)?;
    let y = parse_i64(b)?;
    Result::Ok([x, y])
}

fn values(a: &[u8], b: &[u8]) -> Result<Array<i64>, ParseError> {
    let result = pair(a, b);
    let @xs = (move result)?;
    push(&mut xs, 0);
    Result::Ok(move xs)
}

fn main() -> void {
    let result = values("12", "7");
    match (&result) {
        Result::Ok(xs) => { @(fmt::println) { "length={}", len(&xs[..]) }; },
        Result::Err(_) => { @(fmt::println) { "bad" }; },
    }
    match (move result) {
        Result::Ok(xs) => {
            for (x in move xs) { @(fmt::println) { x }; }
        },
        Result::Err(_) => {},
    }
}
```

```output
length=3
12
7
0
```

On `Ok`, `?` extracts the payload; on `Err`, it cleans up local values and returns early from the current function or closure. The enclosing function must return a `Result` with the same error type. The earlier `decode` must replace `ParseError` with a line-numbered `Problem`, so it matches explicitly. `Option`, generator bodies, and a `main` returning `void` cannot use `?` directly.

For inputs `"12"` and `"7"`, `pair` stores the two integers in an array. `values` receives the array, appends a zero, and wraps the array in `Ok` for return. The main program first prints the array length and then outputs each element.

If the second input is changed to `"7\n"`, the second parse fails. The `?` in `pair` returns early, the `?` in `values` propagates the error to `main`, and the append is not executed.

### Extracting a value or choosing a default

Import [`/unwrap`](../../../std/unwrap/README.md) for methods on `Option` and `Result`. Use `unwrap()` when failure must stop the program. Use `unwrap_or(value)` for a fixed fallback. The caller evaluates the fallback on every call. With `unwrap_or_else`, only a missing value or an error runs the callback.

```some-lang
import /fmt as fmt;
import /unwrap;

fn main() -> void {
    let limit: Option<i64> = Option::None;
    let fallback = limit.unwrap_or(10);
    let valid = parse_i64("42").unwrap();
    let invalid = parse_i64("bad").unwrap_or_else(|error| -1);
    @(fmt::println) { "{} {} {}", fallback, valid, invalid };
}
```

```output
10 42 -1
```

The callback receives no arguments for `Option` and the error for `Result`. Use `unwrap_err()` to extract the error from a `Result` and abort on success. Each method takes the receiver by value. For a noncopyable local, write `(move result).unwrap()`.

To ignore a successful value and propagate any error, write `let _ = parse_i64(text)?;`. To ignore the entire result, write `let _ = parse_i64(text);`. Both forms evaluate the call and clean up the discarded value before the next statement.

### Matching by Reference and by Value

A result just returned by a function can be used directly as `pair(a, b)?`. If a noncopyable result is already stored in a variable, use `(move result)?`; the parentheses indicate that the value is moved before the result is processed.

In `main`, the first match only needs to read the array length. `match (&result)` borrows the result, `xs` binds to a reference to the array, and the original result remains usable after the match. The second use, `match (move result)`, takes ownership of the array, after which its elements can be moved out one by one. If the original payload is itself a reference, matching by value still yields a reference.

| `r` has type `Result<i64, Problem>` | Type of `n` in `Ok(n)` | Type of `e` in `Err(e)` | How to return the `Problem` |
| --- | --- | --- | --- |
| `match (r)`, both branches copyable here | i64 | Problem | `Result::Err(e)` |
| `match (&r)` | &i64 | &Problem | `Result::Err(*e)` |
| `match (move r)` | i64 | Problem | `Result::Err(move e)`, also applicable when the error carries noncopyable resources |

When the goal is simply to propagate the same kind of error from each step, `?` expresses "return the first error encountered immediately". If the original value must be inspected and retained, consider matching by reference.

## 4.4 Extracting All Present Payloads from Optional Values

Taking `Option<Box<i64>>` as an example, extracting all `Box` values from a group of optional values requires moving each array element out in turn, opening the `Some` variant, and moving its value into the destination array. The following function uses the type parameter `T`, so it also applies to other noncopyable types.

```some-lang
import /fmt as fmt;

fn present<T>(items: Array<Option<T>>) -> Array<T> {
    let @kept = array::<T>();
    for (item in move items) {
        match (move item) {
            Option::Some(value) => { push(&mut kept, move value); },
            Option::None => {},
        }
    }
    move kept
}

fn main() -> void {
    let input = [Option::Some(boxed(2)), Option::None, Option::Some(boxed(5))];
    let output = present(move input);
    for (p in move output) { @(fmt::println) { unbox(move p) }; }
}
```

```output
2
5
```

`move items` consumes the input array, and each iteration's `item` is a new local variable. `match (move item)` transfers the payload into the pattern binding `value`, and `push(&mut kept, move value)` moves it into the output array. These three moves have different sources, so each must be marked separately.

## 4.5 Initialization State on Failure

If a conversion may fail, perform it before writing whenever possible, for example `let x = parse_i64(text)?; *slot = x;`. An ordinary `&mut T` requires the original location to still hold a value when `Err` is returned, but modifications already made are not rolled back automatically. If the conversion must first consume the old value and cannot restore the original location after failure, use `vacant`.

```some-lang
import /fmt as fmt;

enum Empty { NoData }

fn finish(vacant slot: &mut Array<i64>) -> Result<void, Empty> {
    let items = move *slot;
    if (len(&items[..]) == 0) { return Result::Err(Empty::NoData); }
    *slot = move items;
    Result::Ok(())
}

fn main() -> void {
    let @batch: Array<i64> = [];
    match (finish(vacant &mut batch)) {
        Result::Ok(()) => {},
        Result::Err(Empty::NoData) => { batch = [0]; },
    }
    @(fmt::println) { batch[0] };
}
```

```output
0
```

If the only requirement were to test whether the array is empty, a read-only borrow would suffice. Here `finish` moves the array out first to demonstrate how to handle the vacancy left at the original location when the function returns an error.

`vacant` appears in both the parameter and the call. When the function begins executing, the location that `slot` points to must already be initialized. On returning `Ok`, the function must restore a value at that location. On returning `Err`, the location may remain vacant. The checker tracks these two states separately across the branches of `match`, so the caller can reinitialize `batch` in the failure branch.

If the enclosing function's parameter is only an ordinary `&mut T`, it must restore the original location before returning. Propagating an error directly upward may violate this requirement. Another interface design returns the original value together with the failure reason, such as `Result<T, (T, E)>`.

## 4.6 Exercise: Choose Return Types for Query Functions

When looking up a user by name, the program must distinguish three cases: the file cannot be opened, the user does not exist, and the query succeeds. Design return types for two scenarios, registering a new user and paying an existing user's salary, and explain how the caller should handle a missing user.

**Approach** Registration can use `Result<Option<User>, IoError>`. A file-read failure must be reported as an error, while a missing user may simply proceed to registration. When paying a salary, processing must also stop if the user is not found. In that case, `NotFound` and file errors can be placed in the same business error enum.

[Previous chapter](03-collections.md) · [Next chapter · Closures, Generators, and Iterators](05-iteration.md) · [Contents](../SKILL.md)
