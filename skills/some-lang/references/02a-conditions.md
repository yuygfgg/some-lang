# 2A Which Conditions Can the Checker Use?

A sensor reports an integer reading `x`. Assign code 1 when the reading
is at least `low` and strictly below `high`. Assign code 0 otherwise.
Can two separate `if` statements initialize `code` on every path?

```some-lang
import /fmt as fmt;

fn classify(low: i64, x: i64, high: i64) -> i64 {
    let @code: i64;
    if (low <= x && x < high) { code = 1; }
    if (x < low || x >= high) { code = 0; }
    code
}

fn main() -> void {
    @(fmt::println) { "{} {}", classify(10, 10, 20), classify(10, 20, 20) };
}
```

```output
1 0
```

The compiler accepts the read of `code`. To see why, look for an input
that skips both assignments. This automatic ownership check needs no
annotations. It runs even when [Lean proof checking](15-proofs.md) is off.

## 2A.1 State the requirement at the access

Let `P` be the **path condition** at an operation. It includes the type
ranges, earlier branch outcomes and successful arithmetic checks on the
way to that operation. Let `C` be a fact the operation needs. The checker
can establish `P ⇒ C` if **no values satisfy `P ∧ ¬C`**. In these formulas
`∧` means “and”, `∨` means “or” and `¬` means “not”.

Every triple of `i64` inputs reaches the final read in `classify`.
The binding starts vacant. No operation moves or drops `code`.
The required fact is that at least one assignment runs.

```text
A = (low ≤ x) ∧ (x < high)    first assignment
B = (x < low) ∨ (x ≥ high)    second assignment
C = A ∨ B                     code is initialized
```

Here `B = ¬A`. Even when `low >= high`, the second assignment covers
every input that the first one misses.

Change `x >= high` to `x > high`. Now the second call, with
`low = 10`, `x = 20` and `high = 20`, skips both assignments.
The checker reports C004 at the read. Removing that call from `main`
leaves the gap in `classify`.

## 2A.2 Follow the evaluation order

For a comparison `a` of unchanged local values, the true arm starts
with `P ∧ a` and the false arm with `P ∧ ¬a`. Only paths that reach an
operation contribute facts there. For example, after
`if (i == j) { return; }`, the continuing path has `i != j`.

Let `S` be a set of incoming paths. Each path carries the current values
of the bindings. `T(a, S)` contains the paths where `a` finishes with
`true`. `F(a, S)` contains those where it finishes with `false`.
Both include the effects of evaluating `a`. A path that aborts during
evaluation reaches neither arm. The symbol `∪` combines sets of paths.

| Boolean test | Paths to the true arm | Paths to the false arm |
| --- | --- | --- |
| `!a` | `F(a, S)` | `T(a, S)` |
| `a && b` | `T(b, T(a, S))` | `F(a, S) ∪ F(b, T(a, S))` |
| `a \|\| b` | `T(a, S) ∪ T(b, F(a, S))` | `F(b, F(a, S))` |

The first assignment in `classify` therefore has the same incoming
paths in these two forms.

```text
if (low <= x && x < high) { code = 1; }

if (low <= x) {
    if (x < high) { code = 1; }
}
```

Both forms evaluate the second comparison only when the first succeeds.
The compiler still type-checks both operands.
An `else` on the combined condition covers both ways to fail. An `else`
on the inner `if` covers only the case where the first test succeeds
and the second fails.

## 2A.3 Identify the values in each test

The checker gives each integer or Boolean parameter a value of its
declared type. A copy of a value keeps its identity. A **fresh value**
can be any value of its type, independently of earlier evaluations.

| Source expression | Relation the checker keeps |
| --- | --- |
| Integer or Boolean literal | Its exact value |
| Built-in integer `+x`, `-x`, `x + y`, `x - y` | The corresponding integer expression |
| `k * x` or `x * k` with an integer constant `k` | The constant multiple of `x` |
| Integer-to-integer `as` | The same value within the destination range |
| Built-in integer `==`, `!=`, `<`, `<=`, `>`, `>=` | The comparison of the two evaluated values |
| Boolean `==`, `!=`, `!`, `&&`, `\|\|` | The Boolean result in source evaluation order |
| `if (test) { x } else { y }` | The integer or Boolean value of the selected arm |
| Other integer or Boolean results | A fresh value for each evaluation |

On each path, the checker can compare **linear integer expressions**
of the form `k₀ + k₁x₁ + ... + kₙxₙ`. Each `k` is an integer constant.
For example, `let factor = 2 + 1;` supplies a constant for `factor * x`.
Testing `factor == 3` on an unknown parameter does not turn that
parameter into a constant operand.

The checker can combine comparisons. From `i < j` and `j <= k`, it can
infer `i != k`. From `2 * i < end`, it can infer `i + i < end`.

Each checked operation must succeed before evaluation continues.
For `i: u8`, reaching the subtraction in `(i + 1) - 1` requires
`0 ≤ i + 1 ≤ 255`. The final result equals `i` on that path.
At `i = 255` the addition aborts before the subtraction runs.

The last row includes products of two unknown integers, division,
remainder, shifts, bit operations, floating-point comparisons and
reads such as `xs[i]`, `record.field` and `*p`. For `xs[i]`, the checker
can identify the selected cell even when its contents are unknown.
An [overloaded operator](07-operators.md) follows the call rule below.

## 2A.4 Distinguish one evaluation from two

An ordinary call supplies a fresh scalar result. The checker does not
expand the helper's body to recover a comparison. In this example the
two calls have the same arguments and the helper has no side effects.
The checker still reports C004.

```some-lang error=C004
fn valid(x: i64) -> bool { x >= 0 }

fn contribution(x: i64) -> i64 {
    let @amount: i64;
    if (valid(x)) { amount = x; }
    if (!valid(x)) { amount = 0; }
    amount
}

fn main() -> void { let _ = contribution(12); }
```

Write `b₁` and `b₂` for the two results. The checker cannot exclude
`¬b₁ ∧ b₂`, which would skip both assignments. A rejection can expose
a missing relation even when no actual input fails.

Replace the two `if` statements with these lines. Both tests now refer
to one Boolean, so the checker can exclude `¬ok ∧ ok`.

```text
let ok = valid(x);
if (ok) { amount = x; }
if (!ok) { amount = 0; }
```

The same technique works for a product. After `let z = i * j;`, the
tests `z == 0` and `z != 0` cover every value of `z`. Evaluating `i * j`
again in each test loses that guarantee when both operands are unknown.

### Passing a known Boolean into a function

The caller can supply a known Boolean argument. When the checker
examines the body of `report` for the call below, it knows that
`ready` is true.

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

The assignment runs on the only path to the read. Change `report(true)`
to `report(false)` to see C004 with `ready = false`.

This information travels from the caller to the callee. On return, the
caller can follow [borrow dependencies](02-ownership.md#28-following-borrows-through-a-call).
The scalar result of an ordinary call still has a fresh identity.

## 2A.5 Track changes between tests

Use subscripts to distinguish successive values of the same binding.
Suppose `let old = i;` saves the value `i₀`. The next statement
determines what the checker knows on the continuing path.

| Next statement | Current value of `i` | Value of `old` |
| --- | --- | --- |
| `other += 1;` | `i₀` | `i₀` |
| `i += 1;` | `i₁ = i₀ + 1` | `i₀` |
| `let _ = advance(&mut i, end);` | A fresh `i₁` because the exclusive borrow permits a write | `i₀` |

Consider a cursor that advances to the next reading. The exclusive
borrow in `dst` stays live until the addition. The shared borrow in
`src` must therefore select a different element.

```some-lang error=C008
fn advance(i: &mut usize, end: usize) -> bool {
    *i += 1;
    *i < end
}

fn combine(xs: &mut [i64], @i: usize, j: usize) -> void {
    if (i != j && advance(&mut i, len(&*xs))) {
        let dst = &mut xs[i];
        let src = &xs[j];
        *dst += *src;
    }
}

fn main() -> void {
    let @data = [10, 20];
    combine(&mut data[..], 0, 1);
}
```

The left operand establishes `i₀ ≠ j`. The right operand can change
`i`. At the second borrow the checker needs `i₁ ≠ j`. The path condition
still permits `i₀ = 0`, `i₁ = 1` and `j = 1`. The call in `main` would
select element 1 twice. Nesting the second test inside the first
preserves this conflict.

To use the new position, add `if (i == j) { return; }` immediately
before the first borrow. To use the original position, save
`let start = i;` before the condition and borrow `&mut xs[start]`.
The index at the time of the borrow determines its position. The
runtime still checks [array bounds](03-collections.md#33-partitioning-non-overlapping-writable-regions).

## 2A.6 Check what survives a join

A **join** is a point where control paths meet. Suppose two paths reach
the join under conditions `P₁` and `P₂`. Let `I₁` and `I₂` describe
when a local integer holds a value on each path. For a binding that
the program only assigns and copies, the checker combines the facts as
follows.

```text
P = P₁ ∨ P₂
I = (P₁ ∧ I₁) ∨ (P₂ ∧ I₂)
```

The read needs `P ⇒ I`. In `classify`, the first `if` leaves `code`
initialized under `A`. The second leaves it initialized under
`B ∨ (¬B ∧ A)`, which simplifies to `A ∨ B`.

Knowing that a binding holds a value is separate from knowing which
value it holds. The checker retains a common definition across a join.
If the incoming definitions differ, the binding gets a fresh value.
An `if` expression keeps the relation between its condition and its
selected result.

```text
let a = if (x >= 0) { 1 } else { 0 };

let @b = 0;
if (x >= 0) { b = 1; }
```

Both variables are initialized. The checker can infer `x >= 0` from
`a == 1`. It cannot infer that condition from `b == 1`. Tests on
`b` itself, such as `b == 1` and `b != 1`, still refer to one value.

## 2A.7 Follow a borrow across branches and loops

The checker uses path conditions to find a reference's
[last use](02-ownership.md#26-what-keeps-a-borrow-live).

```some-lang
import /fmt as fmt;

fn adjust(@reading: i64, step: i64) -> i64 {
    let saved = &reading;
    if (step > 0) { reading += step; }
    if (step <= 0) { return *saved; }
    reading
}

fn main() -> void {
    @(fmt::println) { "{} {}", adjust(10, 2), adjust(10, 0) };
}
```

```output
12 10
```

For the write to conflict with the later read, one path would have to
satisfy `step > 0 ∧ step ≤ 0`. No integer does. Change the first test
to `step >= 0`. Now `step = 0` reaches both operations and causes C008.

Now put the two tests inside a loop and take the borrow before the loop.

```some-lang error=C008
fn main() -> void {
    let @reading = 10;
    let saved = &reading;
    let @step = 2;
    while (step >= 0) {
        if (step > 0) { reading += step; }
        if (step <= 0) { let _ = *saved; }
        step -= 2;
    }
}
```

The first iteration writes with `step₀ = 2`. The second reads through
the same reference with `step₁ = 0`. Both conditions can hold because
they describe different values. Move `let saved = &reading;` to the
start of the loop body. Each iteration now creates its own reference,
and the checker accepts the write.

At a loop header the checker starts with fresh scalar values. The loop
condition supplies facts for the current iteration. The ownership checker
still tracks initialization, vacancies and live borrows across iterations.
Test the current values inside the loop when an access depends on them.

The [language reference](../../../docs/semantics.md#automatic-scalar-analysis)
specifies when small counters can establish field initialization,
element initialization or the order of generator suspensions.
[Chapter 13](13-projects.md#checking-a-possible-counterexample) explains
how to interpret the input values in a diagnostic.

[Previous chapter](02-ownership.md) · [Next chapter · Arrays, Slices, and Text](03-collections.md) · [Contents](../SKILL.md)
