# Operators and ordering with `/ops`

Use operator interfaces to describe the operations that a generic function
needs. The prelude supplies these names without an import. Use
`import /ops as ops;` to select the standard operation if a local declaration
uses the same name.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Arithmetic](#arithmetic) | [`add`](#add) · [`sub`](#sub) · [`mul`](#mul) · [`div`](#div) · [`rem`](#rem) · [`pos`](#pos) · [`neg`](#neg) |
| [Bits](#bits) | [`bit_and`](#bit_and) · [`bit_or`](#bit_or) · [`bit_xor`](#bit_xor) · [`bit_not`](#bit_not) · [`shl`](#shl) · [`shr`](#shr) |
| [Logic](#logic) | [`logical_and`](#logical_and) · [`logical_or`](#logical_or) · [`not`](#not) |
| [Comparison](#comparison) | [`eq`](#eq) · [`ne`](#ne) · [`lt`](#lt) · [`le`](#le) · [`gt`](#gt) · [`ge`](#ge) |
| [Ordering and equality](#ordering-and-equality) | [`Ordering`](#ordering) · [`PartialEq`](#partialeq) · [`Eq`](#eq-interface) · [`PartialOrd`](#partialord) · [`Ord`](#ord) · [`partial_eq`](#partial_eq) · [`equal`](#equal) · [`partial_cmp`](#partial_cmp) · [`cmp`](#cmp) |
| [Compound assignment](#compound-assignment) | [`add_assign`](#add_assign) · [`sub_assign`](#sub_assign) · [`mul_assign`](#mul_assign) · [`div_assign`](#div_assign) · [`rem_assign`](#rem_assign) · [`bit_and_assign`](#bit_and_assign) · [`bit_or_assign`](#bit_or_assign) · [`bit_xor_assign`](#bit_xor_assign) · [`shl_assign`](#shl_assign) · [`shr_assign`](#shr_assign) |

[Operators and infix calls](../../skills/some-lang/references/07-operators.md) · [Precedence](../../docs/syntax.md#4-expressions-and-blocks) · [`clamp`](../math/README.md#clamp) · [SQL predicates](../sql/README.md#query)

A binary interface uses `L` for the left operand and `R` for the right
operand. The pair determines the result type `O`. A bound such as
`L: mul<R, Product = _>` names that result `Product`. The implementation
for `(L, R)` does not supply an implementation for `(R, L)`.

Any package can provide an implementation for a new pair of operand types.
The prelude reserves the built-in operations on matching primitive types.
Each call must have one applicable implementation. The compiler rejects conflicting outputs
unless the bounds prove that the implementations cannot disagree.

The compiler evaluates operands once, from left to right. Arithmetic,
bitwise and logical operations take their operands by value. Use `move`
for an existing noncopyable owner. Comparisons borrow both operands.

## Arithmetic

Built-in binary arithmetic uses matching numeric types. Integer overflow
aborts the program. Floating-point arithmetic uses the precision of the
operands. The return values and failures below describe the built-in
implementations. A custom implementation can define another result type.

### `add`

Add two values.

`interface<L, R -> O> fn add(a: L, b: R) -> O = +;`

**Args**
- `a` — Left operand.
- `b` — Right operand.

**Returns** — The sum.

**Failure** — Integer overflow aborts the program.

**Example — add an offset to a position**

```some-lang
import /fmt as fmt;

struct Position { mm: i64; }
struct Offset { mm: i64; }

impl add(a: Position, b: Offset) -> Position {
    Position { mm: a.mm + b.mm }
}

fn advance<L: add<R, O = _>, R>(a: L, b: R) -> O {
    move a + move b
}

fn main() -> void {
    let start = Position { mm: 17 };
    let end = advance(start, Offset { mm: 5 });
    @(fmt::println) { end.mm };
}
```

```output
22
```

### `sub`

Subtract the second value from the first.

`interface<L, R -> O> fn sub(a: L, b: R) -> O = -;`

**Args**
- `a` — Left operand.
- `b` — Right operand.

**Returns** — The difference.

**Failure** — Integer overflow aborts the program.

### `mul`

Multiply two values.

`interface<L, R -> O> fn mul(a: L, b: R) -> O = *;`

**Args**
- `a` — Left operand.
- `b` — Right operand.

**Returns** — The product.

**Failure** — Integer overflow aborts the program.

### `div`

Divide the first value by the second.

`interface<L, R -> O> fn div(a: L, b: R) -> O = /;`

**Args**
- `a` — Dividend.
- `b` — Divisor.

**Returns** — The quotient. Integer division truncates toward zero.

**Failure** — Integer division by zero or an unrepresentable integer quotient aborts the program.

### `rem`

Compute the integer remainder.

`interface<L, R -> O> fn rem(a: L, b: R) -> O = %;`

**Args**
- `a` — Integer dividend.
- `b` — Integer divisor of the same type.

**Returns** — The remainder after division toward zero.

**Failure** — Integer division by zero or an unrepresentable integer quotient aborts the program.

### `pos`

Apply unary plus.

`interface<T -> O> fn pos(a: T) -> O = +;`

**Args**
- `a` — Numeric value.

**Returns** — The original value.

### `neg`

Negate a value.

`interface<T -> O> fn neg(a: T) -> O = -;`

**Args**
- `a` — Signed integer or floating-point value.

**Returns** — The value with its sign reversed.

**Failure** — Negating the minimum signed integer aborts the program.

## Bits

All built-in bitwise operations require integer operands.

### `bit_and`

Keep the bits set in both integers.

`interface<L, R -> O> fn bit_and(a: L, b: R) -> O = &;`

**Args**
- `a` — First integer.
- `b` — Second integer of the same type.

**Returns** — The bitwise AND of the operands.

### `bit_or`

Combine the bits set in either integer.

`interface<L, R -> O> fn bit_or(a: L, b: R) -> O = |;`

**Args**
- `a` — First integer.
- `b` — Second integer of the same type.

**Returns** — The bitwise OR of the operands.

### `bit_xor`

Find bits that differ.

`interface<L, R -> O> fn bit_xor(a: L, b: R) -> O = ^;`

**Args**
- `a` — First integer.
- `b` — Second integer of the same type.

**Returns** — The bitwise exclusive OR of the operands.

### `bit_not`

Invert each bit.

`interface<T -> O> fn bit_not(a: T) -> O = ~;`

**Args**
- `a` — Integer value.

**Returns** — The complement in the original bit width.

### `shl`

Shift bits to the left.

`interface<L, R -> O> fn shl(a: L, b: R) -> O = <<;`

**Args**
- `a` — Integer to shift.
- `b` — Shift count in bits, of the same type as `a`.

**Returns** — The shifted value with zeros in the low bits.

**Failure** — A negative count or a count at least as large as the operand width aborts the program.

### `shr`

Shift bits to the right.

`interface<L, R -> O> fn shr(a: L, b: R) -> O = >>;`

**Args**
- `a` — Integer to shift.
- `b` — Shift count in bits, of the same type as `a`.

**Returns** — The shifted value. Signed inputs extend the sign bit. Unsigned inputs shift in zeros.

**Failure** — A negative count or a count at least as large as the operand width aborts the program.

**Example — read a field from a packed byte**

```some-lang
import /fmt as fmt;

fn main() -> void {
    let packed: u8 = 0x6c;
    let field = (packed >> 2) & 7;
    @(fmt::println) { field };
}
```

```output
3
```

## Logic

Boolean `&&` skips the right operand if the left operand is false.
Boolean `||` skips it if the left operand is true. Overloads evaluate
both operands. Explicit function calls also evaluate both arguments.

### `logical_and`

Combine two conditions with logical AND.

`interface<L, R -> O> fn logical_and(a: L, b: R) -> O = &&;`

**Args**
- `a` — Left operand.
- `b` — Right operand.

**Returns** — For Booleans, `true` when both operands are true.

### `logical_or`

Combine two conditions with logical OR.

`interface<L, R -> O> fn logical_or(a: L, b: R) -> O = ||;`

**Args**
- `a` — Left operand.
- `b` — Right operand.

**Returns** — For Booleans, `true` when at least one operand is true.

### `not`

Negate a condition.

`interface<T -> O> fn not(a: T) -> O = !;`

**Args**
- `a` — Condition to negate.

**Returns** — For Booleans, `true` when the operand is false.

**Example — observe evaluation of a right operand**

```some-lang
import /fmt as fmt;

struct Flag { value: bool; }

impl logical_and(a: Flag, b: Flag) -> Flag {
    Flag { value: a.value && b.value }
}

fn right() -> Flag {
    @(fmt::println) { "right" };
    Flag { value: true }
}

fn main() -> void {
    let _ = false && right().value;
    let _ = Flag { value: false } && right();
}
```

```output
right
```

## Comparison

An operator borrows both operands automatically. An explicit call such
as `lt(&x, &y)` takes two shared references. When an operand computes
a fresh value, the compiler keeps the value alive through the comparison.
A result cannot retain a reference to that temporary past its lifetime.

The built-in results below are Boolean. A comparison can also construct a
value such as [`Predicate<D>`](../sql/README.md#predicate-struct).
Conditions in `if` and `while` still require `bool`.

### `eq`

Test for equality.

`interface<L, R -> O> fn eq(a: &L, b: &R) -> O = ==;`

**Args**
- `a` — Shared reference to the first value.
- `b` — Shared reference to the second value.

**Returns** — `true` if the values compare equal.

### `ne`

Test for inequality.

`interface<L, R -> O> fn ne(a: &L, b: &R) -> O = !=;`

**Args**
- `a` — Shared reference to the first value.
- `b` — Shared reference to the second value.

**Returns** — `true` if the values differ or are unordered.

### `lt`

Test for a strictly smaller value.

`interface<L, R -> O> fn lt(a: &L, b: &R) -> O = <;`

**Args**
- `a` — Shared reference to the first value.
- `b` — Shared reference to the second value.

**Returns** — `true` if the first value is less than the second.

### `le`

Test for a lower or equal value.

`interface<L, R -> O> fn le(a: &L, b: &R) -> O = <=;`

**Args**
- `a` — Shared reference to the first value.
- `b` — Shared reference to the second value.

**Returns** — `true` if the first value is less than or equal to the second.

### `gt`

Test for a strictly larger value.

`interface<L, R -> O> fn gt(a: &L, b: &R) -> O = >;`

**Args**
- `a` — Shared reference to the first value.
- `b` — Shared reference to the second value.

**Returns** — `true` if the first value is greater than the second.

### `ge`

Test for a higher or equal value.

`interface<L, R -> O> fn ge(a: &L, b: &R) -> O = >=;`

**Args**
- `a` — Shared reference to the first value.
- `b` — Shared reference to the second value.

**Returns** — `true` if the first value is greater than or equal to the second.

**Example — return a comparison result with its own type**

```some-lang
import /fmt as fmt;

struct Temperature { celsius: i64; }
struct Alarm { active: bool; }

impl gt(a: &Temperature, b: &i64) -> Alarm {
    Alarm { active: (*a).celsius > *b }
}

fn main() -> void {
    let t = Temperature { celsius: 32 };
    let alarm = t > 30;
    if (alarm.active) { @(fmt::println) { "hot" }; }
}
```

```output
hot
```

## Ordering and equality

Implement the strongest applicable operation for a pair of values of
the same type. The prelude supplies the related comparisons. A second
implementation of an operation that already applies can make a call
ambiguous.

| Implement | Available comparisons | Examples |
| --- | --- | --- |
| `partial_eq` | `==`, `!=` | Values with a possible nonreflexive equality test |
| `equal` | `==`, `!=` | Booleans |
| `partial_cmp` | All six comparisons, with an unordered case | `f32`, `f64` |
| `cmp` | All six comparisons, with a total order | All integer types and `Ordering` |

### `Ordering`

Represent the result of comparing two ordered values.

`enum Ordering { Less, Equal, Greater }`

- `Less` — The first value precedes the second.
- `Equal` — The values compare equal.
- `Greater` — The first value follows the second.

`Ordering` implements [`Ord`](#ord). Its values satisfy `Less < Equal`
and `Equal < Greater`. Use `cmp(&a, &b) == Ordering::Less` to test the
result directly.

### `PartialEq`

Require an equality test that can return false for a value compared with itself.

`interface PartialEq = partial_eq;`

### `Eq` interface

Require reflexive, symmetric and transitive equality.

`interface Eq = equal + PartialEq;`

### `PartialOrd`

Require a partial order and a consistent equality test.

`interface PartialOrd = partial_cmp;`

### `Ord`

Require a total order. Every pair of values must be comparable.

`interface Ord = cmp;`

### `partial_eq`

Compare two values that can be unequal to themselves.

`interface<T> fn partial_eq(a: &T, b: &T) -> bool;`

**Args**
- `a` — Shared reference to the first value.
- `b` — Shared reference to the second value.

**Returns** — `true` if the values compare equal. A NaN compares unequal to every value.

### `equal`

Test equality under an equivalence relation.

`interface<T> fn equal(a: &T, b: &T) -> bool;`

**Args**
- `a` — Shared reference to the first value.
- `b` — Shared reference to the second value.

**Returns** — `true` if the values belong to the same equivalence class.

### `partial_cmp`

Compare two values that can be unordered.

`interface<T> fn partial_cmp(a: &T, b: &T) -> Option<Ordering>;`

**Args**
- `a` — Shared reference to the first value.
- `b` — Shared reference to the second value.

**Returns** — `Some(order)` for an ordered pair or `None` for an unordered pair. A NaN in either operand gives `None`.

**Example — detect an unordered pair**

```some-lang
import /fmt as fmt;
import /math as m;

fn main() -> void {
    let sample = m::nan();
    let limit = 3.0;
    match (partial_cmp(&sample, &limit)) {
        Option::None => { @(fmt::println) { "unordered" }; },
        Option::Some(_) => { @(fmt::println) { "ordered" }; },
    }
}
```

```output
unordered
```

### `cmp`

Compare two values in a total order.

`interface<T> fn cmp(a: &T, b: &T) -> Ordering;`

**Args**
- `a` — Shared reference to the first value.
- `b` — Shared reference to the second value.

**Returns** — The [`Ordering`](#ordering) of the two values.

**Example — order records by a key**

```some-lang
import /fmt as fmt;

struct Level { height: i64; }

impl cmp(a: &Level, b: &Level) {
    cmp(&(*a).height, &(*b).height)
}

fn larger<T: Ord>(a: T, b: T) -> T {
    if (a < b) { move b } else { move a }
}

fn main() -> void {
    let top = larger(Level { height: 8 }, Level { height: 12 });
    @(fmt::println) { top.height };
}
```

```output
12
```

## Compound assignment

A compound assignment evaluates its destination once. A custom operation
receives an exclusive reference to that place. The second operand passes by
value. Defining `add` and defining `add_assign` are independent choices.
The built-in operations use the same numeric rules as their binary forms.

### `add_assign`

Add the second operand to the destination.

`interface<L, R> fn add_assign(a: &mut L, b: R) -> void = +=;`

**Args**
- `a` — Exclusive reference to the initialized destination.
- `b` — Right operand.

**Effect** — Stores the result of [`add`](#add) in `*a` for built-in operands.

### `sub_assign`

Subtract the second operand from the destination.

`interface<L, R> fn sub_assign(a: &mut L, b: R) -> void = -=;`

**Args**
- `a` — Exclusive reference to the initialized destination.
- `b` — Right operand.

**Effect** — Stores the result of [`sub`](#sub) in `*a` for built-in operands.

### `mul_assign`

Multiply the destination by the second operand.

`interface<L, R> fn mul_assign(a: &mut L, b: R) -> void = *=;`

**Args**
- `a` — Exclusive reference to the initialized destination.
- `b` — Right operand.

**Effect** — Stores the result of [`mul`](#mul) in `*a` for built-in operands.

### `div_assign`

Divide the destination by the second operand.

`interface<L, R> fn div_assign(a: &mut L, b: R) -> void = /=;`

**Args**
- `a` — Exclusive reference to the initialized destination.
- `b` — Right operand.

**Effect** — Stores the result of [`div`](#div) in `*a` for built-in operands.

### `rem_assign`

Keep the remainder of integer division.

`interface<L, R> fn rem_assign(a: &mut L, b: R) -> void = %=;`

**Args**
- `a` — Exclusive reference to the initialized destination.
- `b` — Right operand.

**Effect** — Stores the result of [`rem`](#rem) in `*a` for built-in operands.

### `bit_and_assign`

Apply bitwise AND in place.

`interface<L, R> fn bit_and_assign(a: &mut L, b: R) -> void = &=;`

**Args**
- `a` — Exclusive reference to the initialized destination.
- `b` — Right operand.

**Effect** — Stores the result of [`bit_and`](#bit_and) in `*a` for built-in operands.

### `bit_or_assign`

Apply bitwise OR in place.

`interface<L, R> fn bit_or_assign(a: &mut L, b: R) -> void = |=;`

**Args**
- `a` — Exclusive reference to the initialized destination.
- `b` — Right operand.

**Effect** — Stores the result of [`bit_or`](#bit_or) in `*a` for built-in operands.

### `bit_xor_assign`

Apply bitwise exclusive OR in place.

`interface<L, R> fn bit_xor_assign(a: &mut L, b: R) -> void = ^=;`

**Args**
- `a` — Exclusive reference to the initialized destination.
- `b` — Right operand.

**Effect** — Stores the result of [`bit_xor`](#bit_xor) in `*a` for built-in operands.

### `shl_assign`

Shift the destination left.

`interface<L, R> fn shl_assign(a: &mut L, b: R) -> void = <<=;`

**Args**
- `a` — Exclusive reference to the initialized destination.
- `b` — Shift count in bits.

**Effect** — Stores the result of [`shl`](#shl) in `*a` for built-in operands.

### `shr_assign`

Shift the destination right.

`interface<L, R> fn shr_assign(a: &mut L, b: R) -> void = >>=;`

**Args**
- `a` — Exclusive reference to the initialized destination.
- `b` — Shift count in bits.

**Effect** — Stores the result of [`shr`](#shr) in `*a` for built-in operands.

**Example — update an element once**

```some-lang
import /fmt as fmt;

struct Count { n: i64; }
impl add_assign(a: &mut Count, b: i64) { (*a).n += b; }

fn main() -> void {
    let @counts = [Count { n: 1 }];
    counts[0] += 4;
    @(fmt::println) { counts[0].n };
}
```

```output
5
```

[Quick lookup](#quick-lookup) · [Standard library](../README.md)
