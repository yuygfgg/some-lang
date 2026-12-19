# 07 Operators and Infix Calls

A thermometer reports 193 tenths of a degree. Calibration adds 7 tenths.
The result is a temperature of 200 tenths. Subtracting the original
temperature from the result gives a **difference** of 7 tenths.

The two quantities use the same unit and integer representation. They have
different roles. The program can add a correction to a temperature, but
adding two absolute temperatures would be a mistake. This chapter uses
the [interfaces from Chapter 6](06-interfaces.md) to express these rules.

## 7.1 Choose an operation from two operand types

Give each quantity a type. Implement addition for a temperature and a
correction. Implement subtraction for two temperatures.

```some-lang
import /fmt as fmt;

struct Temperature { tenths: i64; }
struct Correction { tenths: i64; }

impl add(t: Temperature, c: Correction) -> Temperature {
    Temperature { tenths: t.tenths + c.tenths }
}

impl sub(a: Temperature, b: Temperature) -> Correction {
    Correction { tenths: a.tenths - b.tenths }
}

fn main() -> void {
    let raw = Temperature { tenths: 193 };
    let offset = Correction { tenths: 7 };
    let calibrated = raw + offset;
    let difference = calibrated - raw;
    @(fmt::println) { "{} {}", calibrated.tenths, difference.tenths };
}
```

```output
200 7
```

The [operator prelude](../../../std/prelude/ops.md) declares these operations.
The following declarations are already available to every module.

```text
interface<L, R -> O> fn add(a: L, b: R) -> O = +;
interface<L, R -> O> fn sub(a: L, b: R) -> O = -;
```

The selector `= +` connects the symbol to the operation. The arrow in
`<L, R -> O>` says that the types of both operands determine one result
type. The compiler selects an implementation for each expression.

| Expression | Left type | Right type | Result type |
| --- | --- | --- | --- |
| `raw + offset` | `Temperature` | `Correction` | `Temperature` |
| `calibrated - raw` | `Temperature` | `Temperature` | `Correction` |
| `t.tenths + c.tenths` | `i64` | `i64` | `i64` |

The last row uses checked integer addition. An overflow still stops the
program. Try changing `raw + offset` to `raw + raw`. No implementation
accepts that pair. Reversing the operands to `offset + raw` also needs
a separate implementation. The compiler never swaps the operands.

## 7.2 Carry the result type through a generic function

A scale factor can appear on either side of a correction. Define each
direction explicitly. One implementation can delegate to the other.

```some-lang
import /fmt as fmt;

struct Correction { tenths: i64; }

impl mul(c: Correction, k: i32) -> Correction {
    Correction { tenths: c.tenths * (k as i64) }
}

impl mul(k: i32, c: Correction) -> Correction { c * k }

fn product<L: mul<R, Product = _>, R>(a: L, b: R) -> Product {
    move a * move b
}

fn main() -> void {
    let step = Correction { tenths: 7 };
    let left = product(3, step);
    let right = product(step, 3);
    @(fmt::println) { "{} {} {}", left.tenths, right.tenths, product(3, 4) };
}
```

```output
21 21 12
```

The bound `L: mul<R, Product = _>` supplies the multiplication operation.
It also gives the result type a local name, `Product`. The first two calls
return a `Correction`. The implementation fixes the type of the literal
`3` to `i32`. The last call uses the default integer type `i64`.

The parameters `a` and `b` belong to `product`. Multiplication takes its
arguments by value. The explicit moves let the function accept noncopyable
owners. A bound of `Copy` alone would permit reads but would say nothing
about multiplication.

## 7.3 Give a two-argument function an infix spelling

Sometimes a function name describes a calculation better than a symbol.
For example, a gain of 3 doubles to 6 and then increases to 7 if we add
one **after** scaling. Adding one to the multiplier first gives 9.

```some-lang
import /fmt as fmt;

fn scaled_by(value: i64, factor: i64) -> i64 { value * factor }

fn main() -> void {
    let a = 3`scaled_by`2 + 1;
    let b = (3 `scaled_by` 2) + 1;
    let c = 3 * 2 + 1;
    let d = 3 `mul` 2 + 1;
    @(fmt::println) { "{} {} {} {}", a, b, c, d };
}
```

```output
9 7 7 9
```

The backticks delimit the function name. Spaces on either side are
optional. The first expression calls `scaled_by(3, 2 + 1)`. The second
calls `scaled_by(3, 2)` before the addition.

The last two expressions use the same multiplication operation. The
spelling determines how the parser groups the operands.

| Expression | Equivalent call | Result |
| --- | --- | --- |
| `3 * 2 + 1` | `mul(3, 2) + 1` | 7 |
| ``3 `mul` 2 + 1`` | `mul(3, 2 + 1)` | 9 |

A named infix call follows the ordinary rules for arguments. It evaluates
the left operand first. A path can include a module alias and explicit
type arguments. For example, ``a `units::scale` b`` calls
`units::scale(a, b)`. No selector declaration is necessary.

Arithmetic and ranges bind more tightly than a named call. Comparisons
bind less tightly. Consecutive named calls group from the left. See the
[precedence table](../../../docs/syntax.md#4-expressions-and-blocks).

## 7.4 Update a destination once

A calibration loop can apply a correction in place. The operation
`add_assign` receives an exclusive reference to the destination. This
keeps the existing owner in its slot.

```some-lang
import /fmt as fmt;

struct Temperature { tenths: i64; }
struct Correction { tenths: i64; }

impl add_assign(t: &mut Temperature, c: Correction) {
    (*t).tenths += c.tenths;
}

fn next_index(cursor: &mut usize) -> usize {
    let i = *cursor;
    *cursor += 1;
    i
}

fn main() -> void {
    let @values = [Temperature { tenths: 193 }, Temperature { tenths: 210 }];
    let @cursor: usize = 0;
    values[next_index(&mut cursor)] += Correction { tenths: 7 };
    @(fmt::println) { "{} {} {}", cursor, values[0].tenths, values[1].tenths };
}
```

```output
1 200 210
```

The cursor advanced once. The program updated only the first element.
Expanding the statement into a read and an assignment with two calls to
`next_index` would access different elements. Implement `add` to compute a
new value. Implement `add_assign` to update a destination. Either operation
can exist independently.

## 7.5 Compare values without consuming them

To limit a reading, compare the reading with two bounds. The function
must still own all three inputs after each comparison so that it can
return any one of them.

The prelude declares `lt` with two shared references. Writing `a < b`
borrows both operands for the comparison. With explicit calls, write
`lt(&a, &b)`. A computed operand can use temporary storage for the call.
A reference to that storage cannot escape its lifetime.

```some-lang
import /fmt as fmt;
import /math as m;

struct Reading { value: Box<i64>; }

impl cmp(a: &Reading, b: &Reading) {
    cmp(&*(*a).value, &*(*b).value)
}

fn reading(n: i64) -> Reading { Reading { value: boxed(n) } }

fn main() -> void {
    let raw = reading(205);
    if (raw > reading(200)) { @(fmt::println) { *raw.value }; }
    let limited = m::clamp(move raw, reading(0), reading(200));
    @(fmt::println) { *limited.value };
}
```

```output
205
200
```

`raw` owns a box. The first comparison leaves that box available.
The call to [`clamp`](../../../std/math/README.md#clamp) then takes ownership
of the three readings. It returns the upper bound and drops the other two.

### Choose the ordering guarantee

| Bound | Guarantee | Operation to implement |
| --- | --- | --- |
| `PartialEq` | Equality can be false even for a value compared with itself | `partial_eq` |
| `Eq` | Equality is reflexive, symmetric and transitive | `equal` |
| `PartialOrd` | Some pairs can be unordered | `partial_cmp` |
| `Ord` | Every pair is ordered | `cmp` |

An implementation of `cmp` returns `Ordering::Less`, `Ordering::Equal` or
`Ordering::Greater`. It supplies all six comparison operators through the
prelude. Use `partial_cmp` for a type with unordered pairs. Return
`Option::None` for such a pair.

```some-lang
import /fmt as fmt;
import /math as m;

fn main() -> void {
    let value = m::nan();
    let upper = 200.0;
    match (partial_cmp(&value, &upper)) {
        Option::None => { @(fmt::println) { "unordered" }; },
        Option::Some(_) => { @(fmt::println) { "ordered" }; },
    }
    if (m::is_nan(m::clamp(value, 0.0, upper))) {
        @(fmt::println) { "kept NaN" };
    }
}
```

```output
unordered
kept NaN
```

For NaN, both `value < upper` and `value >= upper` are false.
Negating one test cannot implement the other. This is why the generic
`clamp` checks `low <= high` before using strict comparisons. A NaN in
either bound causes the check to fail. A NaN in the input passes through.

## 7.6 Compare readings through a shared view

One sensor reports whole degrees. A second sensor reports tenths of a
degree. Both sensors use the same threshold in whole degrees. A caller
can borrow either reading through the [dynamic interface](06-interfaces.md#64-handling-heterogeneous-sequences-with-dynamic-dispatch)
`&dyn lt<i64, bool>`.

```some-lang
import /fmt as fmt;

struct Tenths { value: i64; }

impl lt(t: &Tenths, degrees: &i64) -> bool {
    (*t).value < *degrees * 10
}

fn below(reading: &dyn lt<i64, bool>, degrees: i64) -> bool {
    *reading < degrees
}

fn main() -> void {
    let whole: i64 = 20;
    let precise = Tenths { value: 198 };
    @(fmt::println) { "{} {}", below(&whole, 20), below(&precise, 20) };
}
```

```output
false true
```

The view hides the type of the left operand. The two type arguments
specify the right operand (`i64`) and the result (`bool`). In `below`,
`*reading < degrees` calls `lt(reading, &degrees)`. The comparison borrows
the reading. It leaves the sensor value in its original location.

The first reading equals the threshold. The second reading is 19.8 degrees,
so it is below the threshold. Only the second implementation scales the
threshold by 10.

## 7.7 Build a predicate with a comparison

A thermometer stores many readings. A database can select the valid ones.
The left operand below is a column, so `v >= 0` builds a predicate.
The compiler checks the operand types. The database will test each row
when the program executes the query.

```some-lang
import /fmt as fmt;
import /sql as sql;
import /sqlite as db;

fn main() -> void {
    let reading = sql::column::<db::SQLite, i64>("reading");
    let source = sql::scan(db::SQLite {}, "samples", reading);
    let q = (move source).sql::where(|v| v >= 0 && v < 200);
    let command = sql::compile(move q);
    @(fmt::println) { &command.text[..] };
}
```

```output
SELECT t."reading" FROM "samples" AS t WHERE (t."reading" >= ?1) AND (t."reading" < ?2)
```

The query binds 0 and 200 as parameters. Both comparisons must run to
build the two parts of the predicate. The overloaded `&&` combines them.
Only Boolean `&&` and `||` short-circuit. A normal call such as
`logical_and(a(), b())` always evaluates both arguments.

### Why the two comparisons can coexist

The operation `lt` has input types `L` and `R` and a result type `O`.
For values of the same type that support `partial_cmp`, `O` is `bool`.
For a column and a compatible operand, `O` is a SQL predicate.
A column can itself be the right operand.

The compiler checks the constraints of both implementations together.
No column in this program implements `partial_cmp`. The two implementations
therefore cannot apply to the same pair of inputs. Adding a matching
`partial_cmp` for a column could make the result type ambiguous. The
compiler rejects that conflict even if no call uses the pair.

For a condition in `if`, require a Boolean result. For example, a bound
`L: lt<R, bool>` permits `if (left < right)`. A SQL predicate cannot
satisfy that bound. [Chapter 14](14-services.md) shows how to execute a query.

## 7.8 Exercise

Add a second kind of correction in hundredths of a degree. Decide whether
applying it should return a temperature in tenths or a more precise type.
Implement the corresponding `add` operation. Use the `sum` function below
to check that the result type follows the operand types.

```text
fn sum<L: add<R, O = _>, R>(a: L, b: R) -> O { move a + move b }
```

[Previous chapter](06-interfaces.md) · [Next chapter · Input, Output, and Pipelines](08-io.md) · [Contents](../SKILL.md)
