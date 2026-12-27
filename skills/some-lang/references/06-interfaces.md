# 06 Generics and Interfaces

A data preview tool usually needs to extract the first item from each column. Taking sensor measurements as an example, three columns store timestamps, station names, and sample records. The columns have different element types, but the preview operation is the same and must handle empty columns uniformly.

In Python, a single function can process all three columns.

```python
def first(xs):
    if len(xs) == 0:
        return None
    return xs[0]
```

`first` only checks the sequence length and accesses an element by index. It performs no arithmetic on the elements and does not compare their values. The algorithm itself therefore does not depend on the concrete element type.

The caller, however, must know what was returned. A timestamp can be used to compute a time difference, and a station name can be searched by byte. If that type information were lost, the compiler could not determine whether subsequent operations are valid.

**Generics** allow one function definition to apply to multiple types while preserving the type relationship between inputs and outputs. The following starts with a function that handles only integers and progressively derives its generic form.

## 6.1 From Concrete Types to Type Parameters

During preview, the original column remains alive, so the function can return a reference to the first item. When the column is empty, there is no element to reference, and the return type must use `Option` to represent that case.

```some-lang
import /fmt as fmt;

fn first_number(xs: &[i64]) -> Option<&i64> {
    if (len(xs) == 0) { Option::None } else { Option::Some(&xs[0]) }
}

fn main() -> void {
    let times = [10, 13, 19];
    match (first_number(&times[..])) {
        Option::Some(t) => { @(fmt::println) { times[2] - *t }; },
        Option::None => { @(fmt::println) { "empty" }; },
    }
}
```

```output
9
```

A station name has type `&[u8]`. To make this function handle station names, replace both occurrences of `i64` in the signature with `&[u8]`; the function body can remain unchanged. Aligning the two signatures reveals their common structure.

```text
timestamp     &[ i64   ]  →  Option<& i64   >
station name  &[ &[u8] ]  →  Option<& &[u8] >
any element   &[ T     ]  →  Option<& T     >
```

`T` in the last line is called a **type parameter**. The ordinary parameter `xs` denotes the value passed in this call, while the type parameter `T` denotes the element type in this call. The `<T>` after the function name declares this type parameter, which can be used in the parameter list, return type, and function body. A more specific name such as `Element` is also allowed.

The parameter type `&[T]` and the return type `Option<&T>` use the **same type parameter**. This means that whenever the return value contains a reference, the type it points to matches the input sequence's element type. Passing an integer slice returns `Option<&i64>`. Passing a station-name slice returns `Option<&&[u8]>`.

```some-lang
import /fmt as fmt;

fn first<T>(xs: &[T]) -> Option<&T> {
    if (len(xs) == 0) { Option::None } else { Option::Some(&xs[0]) }
}

fn main() -> void {
    let numbers = [5, 8];
    let words = ["north", "south"];
    match (first(&numbers[..])) {
        Option::Some(n) => { @(fmt::println) { *n }; },
        Option::None => {},
    }
    match (first(&words[..])) {
        Option::Some(s) => { @(fmt::println) { *s }; },
        Option::None => {},
    }
}
```

```output
5
north
```

In the second match, `words` contains elements of type `&[u8]`. The function `first` returns a reference to an element, so `s` has type `&&[u8]`. In `@(fmt::println) { *s }`, dereferencing once gives the formatter the byte slice `&[u8]`. The station name stays in its original storage.

In `first(&numbers[..])`, the compiler can infer `T = i64` from the argument. For `array()` with no arguments, the compiler needs additional information to determine the element type. The result type can be specified in the variable declaration with `let a: Array<i64> = array();`, or the type parameter can be specified explicitly at the call site with `let a = array::<i64>();`. Both forms provide the same information.

## 6.2 Ownership of Return Values and Type Bounds

Suppose the preview tool must cache the first item, release the original array after reading a column, and display the preview later. The `first` function from the previous section returns a reference to an array element. As long as the cache still uses that reference, the array cannot be released.

The cache needs to own a value independently, so consider changing the return type to `Option<T>` and `&xs[0]` to `xs[0]`. The following example is expected to fail checking because of array element ownership.

```some-lang error=T001
fn first<T>(xs: &[T]) -> Option<T> {
    if (len(xs) == 0) { Option::None } else { Option::Some(xs[0]) }
}

fn main() -> void {
    let xs = [boxed(1)];
    let result = first(&xs[..]);
}
```

The compiler reports T001 at `xs[0]`, indicating that reading a noncopyable value requires an explicit move. To explain this error, compare the two element types.

- When `T` is an integer, reading `xs[0]` copies an independent integer, and the original array remains unchanged.
- When `T` is `Box<i64>`, copying the handle directly would produce two owners responsible for releasing the same storage. Moving instead would leave the first array element vacant, while the function holds only a shared reference to the array.

Change the call site and the function body separately below to observe the difference between the two kinds of errors. Start from the counterexample above each time, make exactly one change, and run `some-lang check main.lang`.

**Change the argument type**

Replace `[boxed(1)]` with `[1]`. The only call in the program now passes an integer array, but the compiler still reports T001 at `xs[0]`. The generic declaration `<T>` does not restrict the element type. When checking the copy operation in the function body, the compiler relies on the bounds the declaration places on `T`. The fact that the current call uses integers cannot guarantee that the operation is valid for every type the declaration permits.

**Change how the value is obtained**

Change the non-empty branch to `Option::Some(move xs[0])`. The error now becomes C001, indicating that a value cannot be moved through a shared reference. The two diagnostics concern two different requirements. Copying depends on whether the element type supports `Copy`, while moving requires the function to have permission to take the element from its original location.

If the preview tool only needs elements that are implicitly copyable, write `T: Copy` in the declaration. The `Copy` to the right of the colon is called a **bound**. It restricts which types the caller may pass and guarantees that the function body can copy values of type `T`.

```some-lang
import /fmt as fmt;

fn first_copy<T: Copy>(xs: &[T]) -> Option<T> {
    if (len(xs) == 0) { Option::None } else { Option::Some(xs[0]) }
}

fn main() -> void {
    let times = [10, 13, 19];
    let saved = first_copy(&times[..]);
    drop times;
    match (saved) {
        Option::Some(t) => { @(fmt::println) { t }; },
        Option::None => { @(fmt::println) { "empty" }; },
    }
}
```

```output
10
```

This time `drop times;` executes before the result is displayed. Because `saved` stores a copy of the first item, releasing the original array does not affect subsequent output. If `first` from the previous section were used instead, releasing the array here would still conflict with the later read through the reference, even if the print statement were changed to `@(fmt::println) { *t };`.

Two other designs are common. If the original array must be preserved and the cache must independently own a `Box`, require `T: Clone` and write `Option::Some(clone(&xs[0]))` in the non-empty branch. This allocates storage for the copy. If the original array can be consumed directly by the function, the parameter can be changed to `Array<T>` and the needed element moved out. That design requires neither `Copy` nor `Clone`.

Before choosing a bound, determine which values must remain alive after the call. This choice often determines the function signature more than the concrete element type does.

### One Type Parameter Versus Multiple Type Parameters

To swap a pair of values and return them, write `fn flip<A, B>(a: A, b: B) -> (B, A) { (move b, move a) }`. The function owns both parameters, so moves complete the swap and no `Copy` bound is needed.

Two type parameters are used here so that the two values may have different types, such as a record and its line number. If both positions were written as `T`, the function could swap only values of the same type.

> Explicit type parameters can also be used to obtain a function value. For example, `let f: fn(&[i64]) -> Option<i64> = first_copy::<i64>;` fixes `T` to `i64`. There are no call parentheses on the right, so the function itself is assigned to `f`.

## 6.3 Describing Required Operations with Interfaces

Extracting the first item only requires access to an element's location. To sum a whole column of readings, the algorithm also needs to know how to obtain an addable numeric value from each element.

Suppose an old device returns integers directly, while a new device returns a `Reading` record containing a raw reading `raw` and a calibration offset `bias`. Writing a sum function for each device produces loop bodies that differ in only one place.

```text
old device      sum += *item;
new device      sum += (*item).raw + (*item).bias;
```

Replacing the concrete types in the two code fragments with `T` does not eliminate this difference. Integers have no `raw` field, and a record cannot be added directly to an integer. The operation the two element types truly share is producing an integer to sum. Naming this operation `value` lets the sum function call it uniformly.

In the following program, `total` is responsible only for iteration and accumulation. `interface` declares the operations the algorithm requires, and `impl` provides an implementation for each type.

```some-lang
import /fmt as fmt;

struct Reading { raw: i64; bias: i64; }

interface<T> fn value(x: &T) -> i64 = .value;
interface Measured = value;

impl value(x: &i64) { *x }
impl value(x: &Reading) { (*x).raw + (*x).bias }

fn total<T: Measured>(items: &[T]) -> i64 {
    let @sum = 0;
    for (item in items) { sum += item.value(); }
    sum
}

fn main() -> void {
    let old = [12, 3];
    let new = [Reading { raw: 7, bias: 1 }, Reading { raw: 3, bias: -1 }];
    @(fmt::println) { "{} {}", total(&old[..]), total(&new[..]) };
}
```

```output
15 10
```

Taking the second call as an example, the compiler determines the implementation for `item.value()` through the following relationships.

1. The argument to `total(&new[..])` infers `T` as `Reading`. The bound `T: Measured` requires `Reading` to provide every operation specified by `Measured`.
2. `interface Measured = value;` groups one operation under the name `Measured`. The operation `interface<T> fn value(x: &T) -> i64` takes a shared reference to `T` and returns an integer. Its [receiver selector](01-start.md#19-receiver-selectors-on-ordinary-functions) makes `item.value()` another spelling of `value(item)`. Here `item` already has type `&T`.
3. `impl value(x: &Reading)` defines the computation for the record type. The return type is already given by the interface declaration, so it can be omitted here. The two iterations compute 7 + 1 and 3 − 1, for a total of 10.

The compiler determines which implementation to call from the concrete `T`; this is called **static dispatch**. Readers familiar with Rust trait bounds or C++ concepts can understand interface bounds here in a similar way. some-lang requires a corresponding `impl`; an ordinary function with the same name cannot satisfy the requirement. If multiple implementations apply, changing the file import order cannot remove the ambiguity.

**Exercise: Add another device**

A third device uses tenths of a degree as its reading unit. Add the following definition, and in `main` construct an array from two `Tenths` values whose `raw` fields are 230 and 70. Calling the existing `total` directly should produce 30.

```text
struct Tenths { raw: i64; }
impl value(x: &Tenths) { (*x).raw / 10 }
```

The placement of unit conversion also affects precision. When both raw readings are 15, performing integer division on each first gives a sum of 2. Summing first and converting the unit afterward gives 3. To preserve tenths of a degree, all `value` implementations can agree to return integers in tenths of a degree and convert the unit once after the total is computed.

## 6.4 Handling Heterogeneous Sequences with Dynamic Dispatch

The existing `total` can process readings from the old and new devices separately. If records from different devices arrive interleaved and the receiving order must be preserved, multiple types must be handled in one call.

For example, the first item of `[12, sample]` is `i64` and the second is `Reading`. In a single generic call, `T` can represent only one type, so it cannot satisfy both requirements at once.

When the set of device kinds is fixed, the enums from Chapter 4 can represent different sources, and `match` can extract values separately. This design lists all device types in one place. Adding a device requires extending the enum and modifying the corresponding match branches.

Another design stores `&dyn Measured` uniformly in the array. Such a reference points to a concrete object that implements `Measured` and carries the dispatch information needed to call interface operations. Every reference in the array has the same type, but the objects they point to may have different types. Its usage resembles Rust trait objects or calling virtual functions through a base-class reference in C++.

```some-lang
import /fmt as fmt;

struct Reading { raw: i64; bias: i64; }

interface<T> fn value(x: &T) -> i64 = .value;
interface Measured = value;

impl value(x: &Reading) { (*x).raw + (*x).bias }
impl value(x: &i64) { *x }

fn total(items: &[&dyn Measured]) -> i64 {
    let @sum = 0;
    for (item in items) { sum += value(*item); }
    sum
}

fn main() -> void {
    let raw = 12;
    let sample = Reading { raw: 7, bias: 1 };
    let items: [&dyn Measured; 2] = [&raw, &sample];
    @(fmt::println) { total(&items[..]) };
}
```

```output
20
```

The first item in the loop points to an integer, and calling `value` yields 12. The second points to a record, and calling the same operation yields 8. The implementation actually called depends on the object reached at run time; this is called **dynamic dispatch**. The original data is still owned by `raw` and `sample`, and their lifetimes must cover the use of the references.

The dereference in `value(*item)` can be derived layer by layer from the element type. The array's element type is `&dyn Measured`, and the function parameter `&[&dyn Measured]` denotes a borrow of a slice of those elements. The loop borrows an individual element again, so `item` has type `&&dyn Measured`. Dereferencing once produces the `&dyn Measured` passed to `value`.

If the type annotation on `items` is omitted, the compiler tries to infer both elements as the same concrete type. When writing `total(&[&raw, &sample])` directly, the parameter already provides the target type to which the elements should be converted. To append elements, declare the container as `Array<&dyn Measured>`.

### Owning the Receivers

If a function creates the readings and returns the collection, the
collection must own the readings. Give each `boxed` call an expected
type of `Box<dyn Measured>`. The elements can then have different
concrete receiver types.

```some-lang
import /fmt as fmt;

struct Reading { raw: i64; bias: i64; }
interface<T> fn value(x: &T) -> i64;
interface Measured = value;
impl value(x: &Reading) { (*x).raw + (*x).bias }
impl value(x: &i64) { *x }

fn readings() -> Array<Box<dyn Measured>> {
    [boxed(12), boxed(Reading { raw: 7, bias: 1 })]
}

fn main() -> void {
    let items = readings();
    let @sum = 0;
    for (owner in &items[..]) { sum += value(&**owner); }
    @(fmt::println) { sum };
}
```

```output
20
```

Each loop iteration borrows a box. The first `*` reaches the box and
the second reaches the payload. The outer `&` borrows that payload for
`value`. Dropping the array releases both boxes. If a reading contains
a reference, its lender must still outlive each use of that reference.

### Which Type Relationships Must Be Preserved

Suppose an operation must merge two objects of the same model. Two `&dyn Measured` references may point to an integer and a record, so they cannot be guaranteed to have the same concrete type. Here the repeated `T` in `fn merge<T>(x: &T, y: &T)` expresses the required same-type relationship.

A dynamic view hides the receiver's concrete type. The first parameter of every operation must be `&T` or `&mut T`, and the hidden `T` cannot appear in the remaining parameters or the return type. Other type parameters must be determined. Write operations require `&mut dyn`. An existing view can be narrowed to a view containing only some operations.

### Checking a Receiver Type

Suppose a calibration step must adjust only the records that have a
bias field. The array can still hold both integers and records.
`dyn_mut::<Reading>` checks each receiver and returns an exclusive
borrow of a matching record. The integer keeps its original value.

```some-lang
import /fmt as fmt;

struct Reading { raw: i64; bias: i64; }
interface<T> fn value(x: &T) -> i64;
impl value(x: &Reading) { (*x).raw + (*x).bias }
impl value(x: &i64) { *x }

fn main() -> void {
    let @items: Array<Box<dyn value>> = [
        boxed(12), boxed(Reading { raw: 7, bias: 1 }),
    ];
    for (i in 0..len(&items[..])) {
        match (dyn_mut::<Reading>(&mut *items[i])) {
            Option::Some(r) => { (*r).bias += 2; },
            Option::None => {},
        }
        @(fmt::println) { value(&*items[i]) };
    }
}
```

```output
12
10
```

Each box still owns its receiver. The exclusive borrow ends before
`value` reads the updated record. Use `dyn_ref::<Reading>(&*items[i])`
for a shared borrow. Both [checked projections](../../../std/prelude/builtins/README.md#dynamic-receivers)
also accept an existing dynamic view with the required access.
The check compares the full type, so two records with identical fields
and different type names remain distinct.

## 6.5 Determining the Return Type from the Input Type

In the example above, every device's `value` returns `i64`. If a thermometer returns an integer and a switch returns a boolean, a unified sampling function must preserve the correspondence between the device type and the reading type.

The two devices in this example correspond to the following return types.

```text
Gauge    → i64
Switch   → bool
```

`interface<C -> Item>` writes this relationship into the declaration. `C` is the input type, and `Item` is the output type uniquely determined by it, similar to an associated type in Rust.

```some-lang
import /fmt as fmt;

interface<C -> Item> fn read(c: &C) -> Item = .read;
interface Reader<A> = read<A>;

struct Gauge { height: i64; }
struct Switch { on: bool; }

impl read<i64>(c: &Gauge) { (*c).height }
impl read<bool>(c: &Switch) { (*c).on }

fn sample<C: Reader<Item = _>>(c: &C) -> Item { c.read() }

fn main() -> void {
    let g = Gauge { height: 42 };
    let button = Switch { on: true };
    let state = if (sample(&button)) { "on" } else { "off" };
    @(fmt::println) { "{} {}", sample(&g), state };
}
```

```output
42 on
```

The results of the two `sample` calls are used in different contexts. `sample(&button)` returns a `bool` that selects the text for `state`. The formatter displays the `i64` result of `sample(&g)` followed by that text.

The bound `C: Reader<Item = _>` on `sample` requires the device type to implement the read operation and binds the inferred output type to the local type name `Item`, so the function's return type can refer to it.

To accept only devices that return integers, change the bound to `Reader<i64>` and the return type to `i64`. `Switch` would then no longer satisfy the requirement. Multiple inputs can also jointly determine one output type, for example `<F, In -> Out>`.

`Iterator` from Chapter 5 uses the same design. A countdown produces one integer at a time, while a line-reading iterator can produce one line of bytes at a time. A generic algorithm need not know how an iterator stores its progress internally, yet it can still determine the type of each item from the iterator's type.

Try removing `= .read` from the operation declaration and replacing `c.read()` with `read(c)`. Both calls to `sample` still produce the same results. The selector supplies the dot spelling, the bound requires an implementation, and `<C -> Item>` determines the result type.

## 6.6 Implementing Formatting for a Generic Struct

Structs can also declare type parameters. For example, `Interval<T>` uses the same `T` for the types of its lower and upper bounds, and `Interval<i64>` denotes an integer interval.

To print an interval as `[lower, upper]`, simply write the two boundary values in order. This process neither compares the bounds nor copies them, so it only requires `T` to support formatting.

The standard library's `/fmt` module provides two related operations. `fmt::write_bytes` writes a fixed byte sequence to the output target, such as a left bracket. `fmt::format` invokes the concrete type's formatting implementation. Alternating these two operations prints the whole interval.

```some-lang
import /fmt as fmt;

struct Interval<T> { low: T; high: T; }

impl<T: fmt::Format> fmt::format(x: &Interval<T>, out: &mut fmt::Formatter) {
    fmt::write_bytes(out, "[");
    fmt::format(&(*x).low, out);
    fmt::write_bytes(out, ", ");
    fmt::format(&(*x).high, out);
    fmt::write_bytes(out, "]");
}

fn main() -> void {
    let range = Interval { low: -2, high: 12 };
    @(fmt::println) { "range={}", range };
}
```

```output
range=[-2, 12]
```

`impl<T: fmt::Format>` limits the bound to the formatting implementation. Even if a type cannot be formatted, an interval of that type can still be constructed. Only when the interval is printed does the compiler need to find the corresponding formatting implementation.

## 6.7 Combining Interface Bounds

Suppose a meter provides two operations: read a value and reset. A display program only reads values, while a maintenance program also resets. The display program does not require reset support, so it may accept a meter that can also reset. If another use explicitly forbids connecting devices that can reset, the bound must exclude that implementation. The table's `- reset` and `!reset` express these two different requirements.

| Declaration | Meaning |
| --- | --- |
| `interface Meter = read_value + reset;` | Provides both operations |
| `interface View = Meter - reset;` | The user requires only the remaining operations; objects may still have reset |
| `interface Fixed = read_value + !reset;` | Requires proof that no applicable reset exists. Merely not knowing whether one is implemented is insufficient |
| `interface Tag;`, `impl Tag for Gauge;` | A method-free marker; the type's package may implement or explicitly exclude it, as in `impl !Copy for Gauge;` |
| `owned interface<T> fn ...` | Only the operation's package or the receiver type's package may implement it. The standard `clone` uses this restriction |
| `unsafe interface` and `unsafe impl` | The implementer is responsible for verifying extra guarantees, while calls can still be made from safe code. For example, promise `Send` for an external resource |

## 6.8 Exercise: Choose the Type Information to Preserve

Implement `fmt::format` for `Reading` so that it outputs `7+1=8`, using the existing `value` to compute the final number. Then print an `Interval<Reading>`; the Interval implementation should not need to change.

**Approach** The outer implementation calls `fmt::format` twice, and each call must find the implementation for `Reading`. In that implementation, the first two numbers come from `(*x).raw` and `(*x).bias`, and the third comes from `value(x)`. The interval requires only that its elements support `Format`, so its implementation still applies if the rule for computing readings changes.

**Extended exercise** Design two file-management functions. The first compares two objects of the same type and returns the larger original object. The second computes the total space occupied by files and directories and allows the two kinds of objects to be mixed.

The first function can use the same `T` for both parameters and the return value, and require `T` to provide an operation that queries size. The second function only needs to query the size of each item, so it can accept a group of dynamic references that implement that operation.

[Previous chapter](05-iteration.md) · [Next chapter · Operators and Infix Calls](07-operators.md) · [Contents](../SKILL.md)
