# Local unsafe assumptions

Use a local assumption when you can establish a fact about an access that
the checker cannot derive. First try an explicit guard or a safe operation
such as `split_at`. An `unsafe` block still runs the full capability analysis.
The [tutorial](../skills/some-lang/references/03a-selections.md) uses
three examples from a sensor layout.

| Missing fact | Expression | What you must establish |
| --- | --- | --- |
| Separation | `unsafe { assume_disjoint(x, &mut a[j]) }` | The selection at this access shares no cells with the selection held by `x`. |
| Initialization | `unsafe { assume_initialized(move a[j]) }` | At this access, the selected element holds a complete value. |
| Source identity | `unsafe { assume_target(a, &mut s[j]) }` | The slice `s` uses the allocation that `a` owns when the borrow occurs. |

A safe function must establish its claim on **every** execution that reaches
the access. A check in the function or a private data invariant can establish
the claim. A false claim invalidates the safety guarantee for that execution.
No caller annotation, handwritten summary, or Lean file is required.

## Return two separate elements

Here `distinct` rejects equal indices. The checker cannot recover the
relation through this function call. Replacing `!distinct(i, j)` with
`i == j` lets the checker accept the ordinary borrow `&mut a[j]`.

```some-lang
import /fmt as fmt;

fn distinct(i: usize, j: usize) -> bool { i != j }

fn pair<T>(a: &mut [T], i: usize, j: usize) -> (&mut T, &mut T) {
    if (!distinct(i, j)) { abort(); }
    let x = &mut a[i];
    // The guard excludes equal indices in this slice.
    let y = unsafe { assume_disjoint(x, &mut a[j]) };
    (move x, move y)
}

fn main() -> void {
    let @a = [10, 20, 30];
    let (first, second) = pair(&mut a[..], 0, 1);
    *first += 3;
    *second += 7;
    @(fmt::println) { a[0] + a[1] };
}
```

```output
40
```

The caller receives ordinary exclusive references. A direct write to
`a[0]` before the last use of `first` still fails. The claim answers only
the comparison between `x` and the new borrow. A third borrow needs
its own justification against every live competitor.

All operands must identify selections from the same stable sequence.
A selection is one element or a half-open range. An empty range has no
cells. The last operand can also copy or move a single element. Each preceding
name must identify a single live local holder of a loan created in this
body. A copied reference with another live holder, an imported loan, or
a choice among loans cannot identify that occurrence.

The checker can use a mutable slice binding if it has one definition
and no reference can replace the descriptor. A write to a cell in the
slice leaves the descriptor unchanged.

### Copy, move, or update an element

Each line below shows a separate use. Assume that `x` borrows `a[i]`
exclusively and that the program has established `i != j`.

```text
let value = unsafe { assume_disjoint(x, a[j]) };
let taken = unsafe { assume_disjoint(x, move a[j]) };
*unsafe { assume_disjoint(x, &mut a[j]) } += 1;
```

The copy requires a copyable element. The move leaves a vacancy.
The update uses a short exclusive borrow. It evaluates the index once.
The checker does not rewrite an assignment that includes a read or
cleanup of the old value.

### Justify several comparisons at one borrow

If a third selection needs two comparisons, name both older borrows.

```text
let z = unsafe { assume_disjoint(x, y, &mut a[k]) };
```

The claim establishes separation between `z` and `x` and between `z` and
`y`. It says nothing about the relationship between `x` and `y`.
Two older shared borrows can even select the same cell. The checker
continues to check unlisted loans. The diagnostic can suggest several
names in one edit and replay them together. If a claim already names
`x`, the diagnostic identifies a missing comparison with `y`.

## Access an initialized element

A move or an explicit `drop` leaves a hole. In this example the test
inside `distinct` establishes that the next selection is still present.
The program could also put the test `i == j` directly in `sum`. In that
case the checker can prove the fact and the wrapper can be removed.

```some-lang
import /fmt as fmt;

fn distinct(i: usize, j: usize) -> bool { i != j }

fn sum(i: usize, j: usize) -> i64 {
    let values = [4, 3];
    if (!distinct(i, j)) { abort(); }
    let first = move values[i];
    // Only the element at i has been taken.
    let second = unsafe { assume_initialized(move values[j]) };
    first + second
}

fn main() -> void {
    @(fmt::println) { sum(1, 0) };
}
```

```output
7
```

The operand can be `values[j]`, `move values[j]`, `&values[j]`, or
`&mut values[j]`. Use a direct index of a local or parameter that owns
an `Array<T>` or `[T; N]`. The checker must be able to transfer `T`
independently. It rejects an element that carries a reference, a
callback, or a task obligation. An array with a pending restoration
through an element reference also needs the ordinary repair.

The claim covers the complete value, including its owned fields.
It cannot create the array, restore a missing value, or permit an
access through a conflicting loan. The move in `sum` leaves two holes.
Borrowing the whole array would still fail. A read or a borrow at a
later index requires a new check.

## Combine two facts at one selection

There are three different indices. The reference `x` makes `a[i]`
unavailable for direct access. The move at `j` leaves a vacancy.
The final read needs both separation from `x` and a value at `k`.

```some-lang
import /fmt as fmt;

fn distinct(i: usize, j: usize, k: usize) -> bool {
    i != j && j != k && i != k
}

fn total(i: usize, j: usize, k: usize) -> i64 {
    if (!distinct(i, j, k)) { abort(); }
    let @a = [3, 7, 11];
    let x = &mut a[i];
    let y = unsafe { assume_disjoint(x, move a[j]) };
    let z = unsafe { assume_disjoint(x, assume_initialized(a[k])) };
    *x + y + z
}

fn main() -> void {
    @(fmt::println) { total(0, 1, 2) };
}
```

```output
21
```

The compiler attaches both claims to the same read. It evaluates the
index once. The checked interpreter tests the inner claim first and
reports the span of the failing call. You can reverse the nesting order.
For a borrow through a slice, you can instead combine separation with
`assume_target`. Each kind can appear only once on one access.

## Borrow from one possible owner

The array `slices` stores a view of `a` at index zero and a view of `b`
at index one. Selecting a view by a dynamic index can lose the connection
between the index and the owner. The guard recovers that connection for
the programmer.

```some-lang
import /fmt as fmt;

fn edit(i: usize) -> void {
    let @a = [10, 20];
    let @b = [30, 40];
    let slices = [&mut a[1..], &mut b[1..]];
    let s = move slices[i];
    if (i == 0) {
        // Only the first slice reaches this borrow.
        let z = unsafe { assume_target(a, &mut s[0]) };
        drop s;
        drop slices;
        b[1] = 1;
        *z += 2;
        @(fmt::println) { a[1] + b[1] };
    }
}

fn main() -> void {
    edit(0);
    edit(1);
}
```

```output
23
```

The borrow still uses `s`. Its first element is `a[1]`. Dropping the
descriptors releases the sibling view of `b`. The reference `z` keeps
its lender borrowed. Moving the write to `b[1]` before `drop slices`
would conflict with the sibling. Writing to `a[1]` before using `z`
also fails.

The checker must know a complete set of live grants. Each grant must
come from a direct slice of a local `Array<T>` with a distinct owner.
`T` must be a Boolean, integer, or floating-point type. The second
operand borrows an element or a subslice, such as `&mut s[1..]`. An
empty subslice still has a backing allocation. Name the current
array owner if the handle moved. Two slices of one owner cannot be
distinguished by the owner's name alone. A claim cannot add an owner,
change an offset, or turn a shared grant into exclusive access.
For a scalar copy, the checker can often check every possible owner
and accept the read without a claim.

## Read a suggestion

Remove the wrapper from `edit` and keep `&mut s[0]`.
The checker reports C001 at the borrow. The diagnostic includes
the following lines.

```text
  = note: possible source arrays include `a`, `b`
  = unsafe: Replace `<owner>` only if you know which array backs this borrow on every path.
            unsafe { assume_target(<owner>, &mut s[0]) }
  = preview: Other operations that still fail: 0 with `a`, 1 with `b`. A preview does not verify the assumption.
```

Choose the owner from the invariant. The number of remaining errors cannot
tell you which claim is true. For example, changing `b[1] = 1` to
`a[1] = 1` makes the false choice `b` look attractive in a preview.

A C007 diagnostic can show an `assume_initialized` expression. It
can also identify the earlier index evaluation. A C008 diagnostic
can show a complete `assume_disjoint` expression.
A possible counterexample describes the facts available to the checker.
In the first example, the checker can consider `i = j = 0` even though
`distinct` prevents that input from reaching the borrow. A proof that
both selected ranges must overlap is different. The compiler rejects a
contradictory annotation with C018.

The [driver](../src/driver/capability.rs) proposes an edit only for an
identifiable expression and named bindings. It can omit edits for generated
code, shadowed names, or several failing sites. An isolated
[preview](../src/driver/preview.rs) attaches the proposed fact to one MIR
operation and reruns analysis. The driver limits the total to eight replays.
It omits a target template if it cannot check the entire candidate set.
The preview neither edits source nor executes the program. Review every
claim manually.

When an initialization claim exposes a missing separation check, the
driver can replay both claims together. A suggestion inside an existing
claim replaces only the innermost access. A whole assignment can include
a read, a cleanup, and a write. The diagnostic can suggest checking
a short exclusive borrow separately, without replacing the assignment.

## Evaluation and checking

- The forms use unqualified call syntax in an explicit `unsafe` block
  in the same function or closure. A declared value with the same name
  takes precedence. The forms cannot be passed as function values.
- Each leading name identifies a binding or parameter. It adds no read,
  move, copy, capture, borrow, or last use. The last operand is the
  indexed access itself. Its base and indices evaluate once in the usual order.
  The checker resolves the names at the access. An earlier
  borrow keeps the selection it made even if its index variable changes.
- A malformed use is a type error. C018 reports a claim that the checker
  cannot bind to an eligible loan, an impossible choice, or a detected
  contradiction. Other failures keep their ordinary diagnostic codes.
- `some-lang run` checks the actual cells or backing allocation by default.
  A false claim reports C018 at the claim and exits with status 1. An
  out-of-bounds selection still aborts first. `--no-run-checks` disables
  these dynamic checks in the Rust interpreter. The Lean interpreter
  also checks claims when executing MIR. A successful run tests one path.
- Use `--meta-checks` to test assumptions in a compile-time transformation.
  A failure identifies the claim and the invocation that triggered it.
- Native code emits the original access with its ordinary bounds and
  arithmetic checks. The claim adds no runtime metadata or optimizer
  assumption. Keep tests for both valid paths and rejected accesses.
  Never run a deliberately false claim as native code.

## Compiler contract

[Lowering](../src/mir/lower.rs) attaches the claims to one `Copy`,
`Move`, or `Borrow` operation.
[Verification](../src/mir/assumption.rs) checks the operation and operands.
The [capability transfer](../src/analysis/transfer/assumptions.rs)
resolves the claim in each reached input. The transfer must cover the
concrete successors of every execution that satisfies the claim.

For separation, the [sibling check](../src/analysis/transfer/regions.rs)
uses each named loan for one comparison. A borrow site alone does not
identify an instance across a loop or recursive call. All other grants
still require the ordinary checks. A selection inside one half of a
`split_at` stays separate from the other half. The checker uses that
fact only if it holds for every holder of the competing grant.

For initialization, the checker uses the evaluated index. A dominating
move or drop of the same element can refute the claim. A possible
intervening write prevents that conclusion. An earlier vacancy remains
in the incoming state. The checker applies the ordinary copy, move,
or borrow after the local check.

For target selection, the transfer projects through the existing slice
grant for the named owner. It preserves independent holders, obligations,
and cleanup. An early input may contain only `b`. A later predecessor
can contribute `a`. Until then the solver withholds the affected
continuation and records a pending check. It revisits the check as the
input grows. A reachable missing choice at convergence fails before
the solver can classify a silent context as divergent.

A successful transfer preserves the ordinary effects on ownership, loans, and the
[ordered summary](semantics.md#119-finite-function-summaries-and-ordered-checks).
These effects survive the closing brace. The caller receives no general
aliasing guarantee about the variables.

## Use in a layout library

This matrix has a physical row stride of four cells and a logical width
of three. Each row ends with a padding cell. Odd rows reverse the order
of the lanes. The mapping uses a branch and a remainder operation.
It need not be affine.

```some-lang
import /fmt as fmt;

fn position(row: usize, pitch: usize, width: usize, lane: usize) -> usize {
    let column = if (row % 2 == 0) { lane } else { width - 1 - lane };
    row * pitch + column
}

fn lane_pair<T>(cells: &mut [T], row: usize, pitch: usize, width: usize,
                left: usize, right: usize) -> (&mut T, &mut T) {
    if (width == 0 || pitch < width || row >= len(&*cells) / pitch) { abort(); }
    if (left >= width || right >= width || left == right) { abort(); }

    let x = &mut cells[position(row, pitch, width, left)];
    // Reversing a row preserves distinct columns.
    let y = unsafe { assume_disjoint(x, &mut cells[position(row, pitch, width, right)]) };
    (move x, move y)
}

fn main() -> void {
    let @cells = [0, 1, 2, -1, 3, 4, 5, -1];
    let (x, y) = lane_pair(&mut cells[..], 1, 4, 3, 0, 2);
    *x += 10;
    *y += 20;
    @(fmt::println) { "{} {} {} {}", cells[4], cells[5], cells[6], cells[7] };
}
```

```output
23 4 15 -1
```

The guards check the dimensions and logical indices. Both lookups use
the same row. Within the row the mapping either keeps both lane numbers
or reverses both. Distinct lanes therefore select distinct cells.
The caller updates positions six and four. The padding stays unchanged.
Removing the wrapper gives C008 on the second selection.

A whole view has additional obligations. A strided view must stay inside
its source. A lane cursor must transfer one lane and retain authority for
the remaining lanes. Recombining rows needs common provenance and exact
coverage. A pairwise separation claim establishes none of these transfers.
Grouping `n` rows with a user-defined classifier can still require `n`
calls. Erasing the claim does not erase the work of computing the layout.
See [programmable grouping](semantics.md#66-programmable-grouping-and-strided-views)
and the [diagnostic review](capability-diagnostic-review.md).

## Regression tests

- [Source and MIR](../tests/assumption_lowering.rs) cover name resolution,
  evaluation order, and cleanup.
- [Analysis](../tests/assumption_analysis.rs) covers safe callers, moved
  owners, extra loans, and nonreturning paths.
- [Diagnostics](../tests/assumption_diagnostics.rs) cover unresolved
  comparisons, templates, replays, and known overlap.
- [Interpreter checks](../tests/assumption_runtime.rs) compare Rust and
  Lean execution, including false claims without a later conflicting access.
- [Proof checks](../tests/proof_scopes.rs) require the program to reach a
  marker after a borrow or move. A false claim prevents the proof from succeeding.
- [Native code](../tests/native_assumptions.rs) compares the instructions
  with and without a redundant claim at both optimization levels.
- The [layout fixture](../tests/fixtures/borrow_assumptions.lang) checks
  480 pairs of lanes, two row orders, and both choices of array owner
  in the interpreters and native builds.
- The [table fixture](../tests/fixtures/assumption_table.lang) tests all
  27 three-entry tables with indices from zero to two. It checks six
  permutations and rejects the other 21 tables before any claim.
  Run `some-lang run tests/fixtures/assumption_table.lang` from the
  repository root. A successful run produces no output.
