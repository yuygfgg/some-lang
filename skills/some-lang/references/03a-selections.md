# 3A Local Assumptions About Array Access

Two probes record a reading in each frame. A device stores the first
frame in probe order and the next frame in reverse order. How can a
calibration function change both readings at once?

Start with the [slice operations in Chapter 3](03-collections.md#33-partitioning-non-overlapping-writable-regions).
If you have already computed the two indices, test them directly.
After `if (i == j) { return; }` the continuing path has `i != j`.
That fact separates `&mut data[i]` and `&mut data[j]` while both
indices [keep their tested values](02a-conditions.md#2a5-track-changes-between-tests).

Sometimes a library knows a fact that the checker cannot derive.
An `unsafe` block lets the library author supply that fact at one
access. The author must establish it for every input that reaches
the access. The checker still follows the other borrows, moves and
cleanup operations through the function and its callers.

## 3A.1 Selecting separate readings

In the table, each entry is a physical index in `data`.

| Frame | Probe 0 | Probe 1 |
| --- | ---: | ---: |
| 0 | 0 | 1 |
| 1 | 3 | 2 |
| 2 | 4 | 5 |

The function `position` reverses both probe numbers on odd frames.
In either order the two probes occupy different cells. Use that fact
when you create the second exclusive reference.

```some-lang
import /fmt as fmt;

fn position(frame: usize, probe: usize) -> usize {
    let slot = if (frame % 2 == 0) { probe } else { 1 - probe };
    2 * frame + slot
}

fn readings(data: &mut [i64], frame: usize) -> (&mut i64, &mut i64) {
    let first = &mut data[position(frame, 0)];
    // Each frame stores the two probes in different slots.
    let second = unsafe { assume_disjoint(first, &mut data[position(frame, 1)]) };
    (move first, move second)
}

fn main() -> void {
    let @data = [10, 20, 18, 13];
    let (a, b) = readings(&mut data[..], 1);
    *a -= 10;
    *b -= 20;
    @(fmt::println) { "{} {}", data[2], data[3] };
}
```

```output
-2 3
```

The caller gets two ordinary references. A write to `data[3]` before
the last use of `a` would still conflict with the returned borrow.

To compare one selection with several live references, name all of
them. In `assume_disjoint(x, y, &mut data[k])` the new selection must
share no cells with either `x` or `y`. The two older references can
overlap each other if both are shared. Naming a reference does not
extend its lifetime.

If you only need a copy or a move, keep that operation in the claim.
Use `assume_disjoint(first, data[j])` for a copy and
`assume_disjoint(first, move data[j])` for a move. A move leaves a
vacancy. If `data` is an ordinary `&mut [T]` parameter, restore the
element [before the function returns](02-ownership.md#29-replacing-the-value-an-exclusive-reference-points-to).
A write can use
a short exclusive borrow, as in
`*unsafe { assume_disjoint(first, &mut data[j]) } += 1;`.
Each form requires a separate justification for the selection at `j`.

## 3A.2 Taking a second element

An explicit `move` leaves a vacancy even when the element is a number.
The positions of the other elements stay the same. For the device
above, taking the reading of probe 0 leaves the reading of probe 1
in place.

```some-lang
import /fmt as fmt;

fn position(frame: usize, probe: usize) -> usize {
    let slot = if (frame % 2 == 0) { probe } else { 1 - probe };
    2 * frame + slot
}

fn total(frame: usize) -> i64 {
    let data = [10, 20, 18, 13];
    let first = move data[position(frame, 0)];
    // Only the slot for probe 0 is vacant.
    let second = unsafe { assume_initialized(move data[position(frame, 1)]) };
    first + second
}

fn main() -> void {
    @(fmt::println) { total(1) };
}
```

```output
31
```

The claim concerns the selected cell at the instant of the move.
The program evaluates the index once. The move then leaves a second
vacancy. The claim cannot restore the first value or make the entire
array readable. If you need the whole array again, restore its missing
elements or use an operation that keeps the array full.

You can also copy or borrow the selected element. For example,
`unsafe { assume_initialized(&data[j]) }` states that the element at `j`
is present and returns a shared reference. Use this form on an owned array. The
checker must be able to transfer one element without reconstructing
a reference or a task obligation that the element holds.

### When one access needs two facts

Suppose `first` borrows one reading exclusively. You moved another
reading out of the array. Before you copy `data[k]`, establish that
the cell still holds a value and that `first` refers to a different
cell. You can state both facts at one access.

```text
let value = unsafe { assume_disjoint(first, assume_initialized(data[k])) };
*first += value;
```

The write keeps `first` live during the copy. The program evaluates `k`
once. Each claim has its own source location. If you omit a claim, the
checker asks for that fact only if it cannot prove the fact itself.

## 3A.3 Identifying the array behind a slice

Two sensors can store their readings in separate arrays. Here `views[0]`
borrows `left` and `views[1]` borrows `right`. After a dynamic selection
the checker can lose the connection between the selected slice and its
owner. The branch still tells you which array the slice uses.

```some-lang
import /fmt as fmt;

fn update(sensor: usize) -> void {
    let @left = [10, 13];
    let @right = [20, 18];
    let views = [&mut left[1..], &mut right[1..]];
    let current = move views[sensor];
    if (sensor == 0) {
        // Only views[0] can reach this borrow.
        let reading = unsafe { assume_target(left, &mut current[0]) };
        drop current;
        drop views;
        right[1] -= 20;
        *reading -= 10;
        @(fmt::println) { "{} {}", left[1], right[1] };
    }
}

fn main() -> void { update(0); }
```

```output
3 -2
```

`current[0]` still means `left[1]`. Naming `left` preserves the offset
of the slice. Dropping `views` releases the other sensor's slice.
The reference `reading` keeps its own cell borrowed.
The same form works for a subslice, such as
`unsafe { assume_target(left, &mut current[0..1]) }`.
Even an empty subslice has a backing array.

Use `assume_target` for slices of booleans, integers, or floating-point
numbers. Each candidate slice must come directly from a different local
dynamic array (`Array<T>`). An owner name cannot distinguish two windows
of the same array.

## 3A.4 Reading a preview

1. Replace the expression inside the last `let reading` with `&mut current[0]`.
2. Run `some-lang check main.lang`.
3. Inspect the candidate arrays and the remaining errors for each choice.
4. Use the branch and the construction of `views` to identify the owner.

The preview reports what the checker would accept with a proposed fact.
It cannot tell you whether the fact is true. In particular, choosing the
owner with the fewest remaining errors can give a false claim.

`some-lang run main.lang` checks the actual selection by default.
A false claim reports C018. A successful run checks only the paths that
the input exercised. Native builds omit the claim checks. Bounds and
arithmetic checks still apply. A false claim breaks the language's
safety guarantee.

[Previous chapter](03-collections.md) · [Next chapter · Data Types and Error Handling](04-results.md) · [Contents](../SKILL.md)
