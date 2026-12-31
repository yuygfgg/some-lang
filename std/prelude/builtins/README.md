# Built-in declarations

These names are available in every module without an import. For example, `array::<i64>()`
creates an empty array and `push(&mut values, 3)` appends an element.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Values and type properties](#values-and-type-properties) | [`Option`](#option-enum) · [`Result`](#result-enum) · [`Copy`](#copy-interface) · [`Send`](#send-interface) · [`Sync`](#sync-interface) |
| [Arrays and boxes](#arrays-and-boxes) | [`Array`](#array-struct) · [`array`](#array) · [`len`](#len) · [`push`](#push) · [`remove`](#remove) · [`clear`](#clear) · [`Box`](#box-struct) · [`boxed`](#boxed) · [`unbox`](#unbox) |
| [Dynamic receivers](#dynamic-receivers) | [`dyn_ref`](#dyn_ref) · [`dyn_mut`](#dyn_mut) |
| [Exclusive slices](#exclusive-slices) | [`split_at`](#split_at) · [`recombine_slices`](#recombine_slices) |
| [Iteration](#iteration) | [`Range`](#range-struct) · [`Frame`](#frame-struct) · [`Iterator`](#iterator-interface) · [`next`](#next) |
| [Matrix ownership](#matrix-ownership) | [`Matrix`](#matrix-struct) · [`RowView`](#rowview-struct) · [`matrix_from_values`](#matrix_from_values) · [`matrix_rows`](#matrix_rows) · [`row_count`](#row_count) · [`column_count`](#column_count) · [`element_mut`](#element_mut) |
| [Row partitions and layouts](#row-partitions-and-layouts) | [`split_rows`](#split_rows) · [`take_row`](#take_row) · [`append_rows`](#append_rows) · [`recombine_rows`](#recombine_rows) · [`RowLayout`](#rowlayout-struct) · [`LayoutError`](#layouterror-enum) · [`try_row_layout`](#try_row_layout) |
| [Numbers and termination](#numbers-and-termination) | [`bit_cast`](#bit_cast) · [`ParseError`](#parseerror-enum) · [`parse_i64`](#parse_i64) · [`abort`](#abort) |
| [Atomic cells](#atomic-cells) | [`Atomic`](#atomic-struct) · [`atomic`](#atomic) · [`atomic_load`](#atomic_load) · [`atomic_store`](#atomic_store) · [`atomic_exchange`](#atomic_exchange) · [`atomic_compare_exchange`](#atomic_compare_exchange) · [`atomic_fetch_add`](#atomic_fetch_add) · [`atomic_fetch_sub`](#atomic_fetch_sub) |
| [Tasks and cancellation](#tasks-and-cancellation) | [`Task`](#task-struct) · [`spawn`](#spawn) · [`join`](#join) · [`request_cancel`](#request_cancel) · [`cancel_requested`](#cancel_requested) |
| [Task groups](#task-groups) | [`TaskGroup`](#taskgroup-struct) · [`task_group`](#task_group) · [`spawn_in`](#spawn_in) · [`join_group`](#join_group) · [`task::scope`](../../task/README.md#scope) |
| [Shared storage and claims](#shared-storage-and-claims) | [`Shared`](#shared-struct) · [`Claim`](#claim-struct) · [`shared`](#shared) · [`retain`](#retain) · [`try_claim`](#try_claim) · [`claim_mut`](#claim_mut) · [`publish`](#publish) · [`release`](#release) |
| [Foreign handles](#foreign-handles) | [`ffi_is_null`](#ffi_is_null) · [`model_unknown`](#model_unknown) |

[Source map](#source-map) · [Prelude and `/clone`](../README.md) · [Standard library](../../README.md)

## Values and type properties

### `Option` enum

Use `Option<T>` when absence is a normal result. Inspect it with `match` or
[`/unwrap`](../../unwrap/README.md).

`enum Option<T>`

**Variants**
- `Some(T)` — A present value of type `T`, including zero, an empty container or another option.
- `None` — No value. There is no payload to extract.

### `Result` enum

Represent success and failure with separate payload types. In an ordinary function, `?`
extracts success or returns the error with the same error type.

`enum Result<T, E>`

**Variants**
- `Ok(T)` — Successful output of type `T`. Use `Ok(())` for a successful operation without data.
- `Err(E)` — Failure reason of type `E`.

### `Copy` interface

Mark values that ordinary reads may duplicate. Scalars and shared references can be copied.
Copying a reference keeps the borrow live. Use [`clone`](../README.md#clone) to request a
type's explicit duplication policy.

`interface Copy`

### `Send` interface

Permit transfer of a value to another worker, including destruction there. An exclusive
borrow transfers exclusive access. A user-supplied unsafe implementation must uphold this
guarantee.

`unsafe interface Send`

### `Sync` interface

Permit sharing a read-only reference across workers. If mutation through a shared reference
is possible, the implementation must coordinate access. Opaque foreign handles require
explicit evidence.

`unsafe interface Sync`

[Quick lookup](#quick-lookup)

## Arrays and boxes

### `Array` struct

A growable owner of elements of type `T`. Borrow `&a[..]` to read elements or `&mut a[..]`
to modify them. Changes to the length require access to the owner. A move transfers the
storage.

`struct Array<T>`

### `array`

Start an empty growable sequence.

`fn array<T>() -> Array<T>`

**Returns** — An `Array<T>` of length zero. Specify the element type with `array::<i64>()`
when no later expression determines it.

### `len`

Measure a sequence view.

`fn len<T>(view: &[T]) -> usize`

**Args**
- `view` — Shared slice of elements, for example `&a[..]`.

**Returns** — Number of elements in this slice as `usize`. For `&[u8]` this counts bytes. A
subslice has its own length.

### `push`

Append one element.

`fn push<T>(array: &mut Array<T>, item: T) -> void`

**Args**
- `array` — Exclusive access to the array. Release element and slice borrows first.
- `item` — Value of the element type to place at the end.

**Effect** — Increases length by one. The new element's index is the old length. Storage can
move as the array grows.

### `remove`

Delete one element and close the gap.

`fn remove<T>(array: &mut Array<T>, index: usize) -> T`

**Args**
- `array` — Array to shorten.
- `index` — Zero-based position strictly below the current length.

**Returns** — The removed element by value. Later elements shift one position toward index
zero. Length decreases by one.

**Failure** — An out-of-bounds access fails. Moving `a[index]` directly would instead leave
a vacant slot without shifting.

### `clear`

Remove all elements.

`fn clear<T>(array: &mut Array<T>) -> void`

**Args**
- `array` — Growable array to empty.

**Effect** — Drops each element and sets the length to zero. The owner remains usable.
Destructors can run during this call.

### `Box` struct

Own one separately allocated `T`. Moving the box keeps its payload at the same address.
Dereference it to access the value.

`struct Box<T>`

### `boxed`

Put a value into separate storage.

`fn boxed<T>(value: T) -> Box<T>`

**Args**
- `value` — The payload to transfer, including any borrows it contains.

**Returns** — A `Box<T>` owning the value. Dropping the box also drops its payload.

### `unbox`

Extract a boxed value.

`fn unbox<T>(owner: Box<T>) -> T`

**Args**
- `owner` — Box to consume after ending its borrows.

**Returns** — The owned payload `T`. The box storage is released without cloning the payload.

**Failure** — An interface box cannot be unboxed. Borrow its receiver with
[`dyn_ref`](#dyn_ref) or [`dyn_mut`](#dyn_mut).

[Quick lookup](#quick-lookup)

## Dynamic receivers

Use these [checked projections](../../../skills/some-lang/references/06-interfaces.md#checking-a-receiver-type)
when an operation needs a specific receiver type. The compiler supplies
both implementations. Call each projection directly. A projection cannot
serve as a function value or a user implementation target. Specify only
the requested type `T`. The dynamic view determines `D`.

### `dyn_ref`

Check the receiver type and borrow a match for reading.

`interface<D, T> fn dyn_ref(view: &D) -> Option<&T>`

**Args**
- `view` — An existing `&dyn I` or `&mut dyn I`. For a `Box<dyn I>`, pass
  `&*owner`. This direct borrow works even if the interface has mutable
  operations.

**Returns** — `Some` with a shared borrow when the concrete receiver has
type `T`, including all type arguments. A different type gives `None`.
The lender must remain live for each use of the borrow.

**Example — inspect a borrowed receiver**

```some-lang
import /fmt as fmt;

struct Point { x: i64; y: i64; }
interface<T> fn x_coord(item: &T) -> i64;
impl x_coord(item: &Point) { (*item).x }
impl x_coord(item: &i64) { *item }

fn y_coord(item: &dyn x_coord) -> i64 {
    match (dyn_ref::<Point>(item)) {
        Option::Some(p) => (*p).y,
        Option::None => 0,
    }
}

fn main() -> void {
    let p = Point { x: 5, y: 3 };
    let n = 2;
    @(fmt::println) { "{} {}", y_coord(&p), y_coord(&n) };
}
```

```output
3 0
```

### `dyn_mut`

Check the receiver type and borrow a match for writing.

`interface<D, T> fn dyn_mut(view: &mut D) -> Option<&mut T>`

**Args**
- `view` — An existing `&mut dyn I`. For a mutable `Box<dyn I>`, pass
  `&mut *owner`.

**Returns** — `Some` with an exclusive borrow when the concrete receiver
has type `T`. A different type gives `None` and leaves the receiver
unchanged. End the borrow before using the owner again.

**Failure** — The compiler rejects a shared view and an exclusive borrow
of an immutable box.

**Example — update a boxed receiver**

```some-lang
import /fmt as fmt;

struct Counter { count: i64; }
interface<T> fn read(item: &T) -> i64;
impl read(item: &Counter) { (*item).count }

fn main() -> void {
    let @owner: Box<dyn read> = boxed(Counter { count: 4 });
    match (dyn_mut::<Counter>(&mut *owner)) {
        Option::Some(item) => { (*item).count += 1; },
        Option::None => abort(),
    }
    @(fmt::println) { read(&*owner) };
}
```

```output
5
```

[Quick lookup](#quick-lookup)

## Exclusive slices

Use `split_at` for consecutive regions. For regularly spaced elements,
use [`/slice`](../../slice/README.md). Its [lane partition](../../slice/README.md#split_lanes_mut)
gives each lane independent write access to its elements.

### `split_at`

Partition a writable slice into two disjoint slices.

`fn split_at<T>(whole: &mut [T], index: usize) -> (&mut [T], &mut [T])`

**Args**
- `whole` — Exclusive view to consume or reborrow.
- `index` — Number of elements in the prefix. Valid values run from zero through the slice
  length.

**Returns** — A pair `(left, right)` covering the original range. `left` ends before `index`
and `right` starts there. Either slice can be empty.

**Failure** — A split beyond the end fails the bounds check.

### `recombine_slices`

Try to restore a contiguous writable range.

`fn recombine_slices<T>(a: &mut [T], b: &mut [T]) -> Result<&mut [T], (&mut [T], &mut [T])>`

**Args**
- `a` — Exclusive view of the first range.
- `b` — Exclusive view immediately following `a` in the same storage.

**Returns** — `Ok(whole)` containing both ranges in order. If the views are incompatible,
`Err((a, b))` gives both views back without losing access.

[Quick lookup](#quick-lookup)

## Iteration

### `Range` struct

The half-open interval `start..end` of values of type `T`. A loop starts at `start` and
excludes `end`. Equal endpoints produce no iterations.

`struct Range<T>`

### `Frame` struct

The suspended state of a generator `G`. The generator's yield type determines the item type.
A frame can hold borrowed inputs and locals across suspensions.

`struct Frame<G>`

### `Iterator` interface

A bound requiring the `next` operation for an associated `Item`. The
[`/iter` adapters](../../iter/README.md) consume an iterator. Use a borrowed cursor to
resume later.

`interface Iterator<Item> = next<Item>`

### `next`

Request one item with `next(&mut it)` or `it.next()`.

`interface<I -> Item> fn next(it: &mut I) -> Option<Item> = .next`

**Method** — `it.next()`.

**Args**
- `it` — Exclusive access to the cursor. Release a result borrowing its state before
  requesting another item.

**Returns** — `Some(item)` on a yield or `None` to end the loop. A completed generator frame
continues returning `None`.

[Quick lookup](#quick-lookup)

## Matrix ownership

### `Matrix` struct

Own a rectangular row-major array of `T`. Its dimensions are fixed at construction. Access
elements through a `RowView`.

`struct Matrix<T>`

### `RowView` struct

An exclusive loan of an ordered group of source rows. A view can hold noncontiguous rows.
Row indices inside every view start at zero. All views retain the matrix's column count.

`struct RowView<T>`

### `matrix_from_values`

Transfer a flat array into a matrix.

`fn matrix_from_values<T>(rows: usize, columns: usize, values: Array<T>) -> Matrix<T>`

**Args**
- `rows` — Number of rows.
- `columns` — Number of columns per row.
- `values` — Exactly `rows * columns` values in row-major order. Source element
  `r * columns + c` becomes cell `(r, c)`.

**Returns** — A matrix owning the supplied elements.

**Failure** — Dimension product overflow or a length mismatch terminates execution.

### `matrix_rows`

Borrow every matrix row exclusively.

`fn matrix_rows<T>(source: &mut Matrix<T>) -> RowView<T>`

**Args**
- `source` — Matrix to keep borrowed while any derived view or element reference survives.

**Returns** — A view covering all rows in physical order. Creating views does not copy elements.

### `row_count`

Measure the current row selection.

`fn row_count<T>(view: &RowView<T>) -> usize`

**Args**
- `view` — Borrow the view to inspect.

**Returns** — Count of rows held by the view. A successful `take_row` reduces this count by one.

### `column_count`

Measure row width.

`fn column_count<T>(view: &RowView<T>) -> usize`

**Args** — Same as [`row_count`](#row_count).

**Returns** — The source matrix's number of columns, even when the view has no rows.

### `element_mut`

Borrow one cell for reading and writing.

`fn element_mut<T>(view: &mut RowView<T>, row: usize, column: usize) -> &mut T`

**Args**
- `view` — Exclusive view holding the requested row.
- `row` — Zero-based position in this view. It can differ from the physical row number.
- `column` — Zero-based column within the matrix width.

**Returns** — An exclusive reference to the original cell. Release it before transferring or
recombining the view.

**Failure** — Either out-of-range index fails the bounds check.

[Quick lookup](#quick-lookup)

## Row partitions and layouts

### `split_rows`

Divide one row selection by position.

`fn split_rows<T>(whole: RowView<T>, at: usize) -> (RowView<T>, RowView<T>)`

**Args**
- `whole` — View to consume.
- `at` — Prefix length, from zero through `row_count` inclusive.

**Returns** — Two views in the same order as the input. The first holds `at` rows and the
second holds the remainder.

**Failure** — A split beyond the view length fails.

### `take_row`

Detach one row from the front.

`fn take_row<T>(remaining: &mut RowView<T>) -> Option<RowView<T>>`

**Args**
- `remaining` — Exclusive access to the view to shorten.

**Returns** — `Some(row)` with a one-row view, or `None` when the input is already empty.
Other rows keep their order.

### `append_rows`

Extend a row selection in place.

`fn append_rows<T>(target: &mut RowView<T>, rows: RowView<T>) -> void`

**Args**
- `target` — Destination view to retain.
- `rows` — Disjoint view from the same matrix to consume.

**Effect** — Transfers all rows to the end of `target` in their current order. No elements
move between physical rows.

**Requirement** — The source matrix must match. The two row sets must be disjoint.

### `recombine_rows`

Restore access to the full matrix in physical order.

`fn recombine_rows<T>(a: RowView<T>, b: RowView<T>) -> RowView<T>`

**Args**
- `a` — First view to consume.
- `b` — Complementary view from the same matrix. Together the views must cover each source
  row exactly once.

**Returns** — One full view in original matrix order. End all element borrows first. To
concatenate a subset in a chosen order, use `append_rows`.

**Failure** — Incompatible sources, overlap or incomplete coverage are invalid. This
operation provides no recoverable error result.

### `RowLayout` struct

Describe physical row numbers with `first + i * step` for local positions `0 <= i < count`.

**Fields**
- `first: usize` — First physical row index.
- `count: usize` — Number of physical rows described.
- `step: usize` — Positive distance between successive row indices. Use one for contiguous rows.

### `LayoutError` enum

Classify a rejected row layout.

**Variants**
- `SourceMismatch` — The layout validation refers to an incompatible source.
- `LayoutMismatch` — Invalid step, overflow, out-of-range rows or different row membership
  or order.
- `IncompleteCoverage` — The proposal covers too few held rows.

### `try_row_layout`

Check whether a stride describes the exact rows already held.

```text
fn try_row_layout<T>(
    view: RowView<T>,
    layout: RowLayout
) -> Result<RowView<T>, (RowView<T>, LayoutError)>
```

**Args**
- `view` — View to consume and recover on either outcome.
- `layout` — Requested physical layout, in the current row order.

**Returns** — `Ok(view)` if the requested layout matches. `Err((view, reason))` returns the
original view and a `LayoutError` on failure.

**Example** — Rows 0 and 2 accept `first = 0`, `count = 2`, `step = 2`. A step of one would
select a different second row.

[Quick lookup](#quick-lookup)

## Numbers and termination

### `bit_cast`

Reinterpret a numeric bit pattern.

`fn bit_cast<From, To>(value: From) -> To`

**Args**
- `value` — Value of a concrete integer or floating-point type `From`. Choose a concrete
  numeric `To` of the same width.

**Returns** — A `To` containing the identical bits, including sign bits and NaN payloads.
Use a type annotation to select the result type.

### `ParseError` enum

Failure category for decimal integer parsing.

**Variants**
- `Invalid` — Invalid spelling or a value outside the signed 64-bit range.

### `parse_i64`

Parse a complete ASCII decimal integer.

`fn parse_i64(text: &[u8]) -> Result<i64, ParseError>`

**Args**
- `text` — Optional leading `+` or `-` followed by one or more digits. Exclude whitespace,
  separators and line endings.

**Returns** — `Ok(n)` for a representable `i64`. Empty input, a lone sign, trailing bytes
and overflow give `Err(ParseError::Invalid)`.

### `abort`

Stop the entire program immediately.

`fn abort() -> never`

**Control flow** — Never returns. The result type `never` permits use in a branch that
cannot continue. Use `Result` when a caller needs to recover.

[Quick lookup](#quick-lookup)

## Atomic cells

All atomic operations use sequential consistency. An individual operation is indivisible. A
separate load followed by a store can lose another task's update.

### `Atomic` struct

A cell for a boolean or integer `T`. Shared references support atomic updates. Use a claim
on `Shared<T>` to coordinate changes to multiple fields.

`struct Atomic<T>`

### `atomic`

Construct an atomic cell.

`fn atomic<T>(initial: T) -> Atomic<T>`

**Args**
- `initial` — First boolean or integer value to store.

**Returns** — A new `Atomic<T>` whose initial load reads `initial` until another operation
changes it.

### `atomic_load`

Read one atomic snapshot.

`fn atomic_load<T>(cell: &Atomic<T>) -> T`

**Args**
- `cell` — Shared reference to the cell.

**Returns** — The value observed by this load. Another task can update the cell immediately
afterward.

### `atomic_store`

Set the cell unconditionally.

`fn atomic_store<T>(cell: &Atomic<T>, next: T) -> void`

**Args**
- `cell` — Cell to modify through shared access.
- `next` — Replacement value of the same type.

**Effect** — Stores `next` and returns no previous value.

### `atomic_exchange`

Replace the value and retrieve its predecessor.

`fn atomic_exchange<T>(cell: &Atomic<T>, next: T) -> T`

**Args** — Same as [`atomic_store`](#atomic_store).

**Returns** — The old value before the replacement. Reading and updating form one atomic
operation.

### `atomic_compare_exchange`

Replace a value only when it equals the expected value.

`fn atomic_compare_exchange<T>(cell: &Atomic<T>, expected: T, desired: T) -> Result<T, T>`

**Args**
- `cell` — Atomic cell to compare and possibly update.
- `expected` — Value required for success.
- `desired` — Value to install on success.

**Returns** — `Ok(previous)` if the comparison succeeded. `Err(observed)` on mismatch,
leaving the cell unchanged. The comparison is strong.

### `atomic_fetch_add`

Increment or adjust an integer atomically.

`fn atomic_fetch_add<T>(cell: &Atomic<T>, delta: T) -> T`

**Args**
- `cell` — Integer cell to update.
- `delta` — Amount of type `T` to add with `atomic_fetch_add` or subtract with
  `atomic_fetch_sub`.

**Returns** — The value before the addition. Adding 3 to a cell containing 7 returns 7 and
stores 10.

**Failure** — Arithmetic overflow aborts.

### `atomic_fetch_sub`

Subtract from an integer atomically.

`fn atomic_fetch_sub<T>(cell: &Atomic<T>, delta: T) -> T`

**Args** — Same as [`atomic_fetch_add`](#atomic_fetch_add).

**Returns** — The value before subtraction. Subtracting 3 from a cell containing 7 returns 7
and stores 4.

**Failure** — An unrepresentable result aborts.

[Quick lookup](#quick-lookup)

## Tasks and cancellation

### `Task` struct

A handle to one child that produces a result of type `T`.

`struct Task<T>`

**Ownership** — Each handle owns one obligation to [`join`](#join). You can move the handle
into a helper or an array. Every normal path out of the call that created the child must
join it, even when `T` is `void`. Dropping a live handle is a check error.

### `spawn`

Queue work for a child task in the worker pool.

`fn spawn<R>(work: fn() -> R) -> Task<R>`

**Args**
- `work` — Zero-argument callable to run once in a new task. Its captures and result must
  satisfy the [task transfer rules](../../../skills/some-lang/references/10-tasks.md#passing-data-between-tasks).

**Returns** — A handle to the child. The parent can continue without waiting. The child
can finish before the parent stores the handle.

**Ownership** — The child takes ownership of moved captures. Borrowed captures keep their
loans until the join. A timer or an event can notify the parent but cannot consume the handle.

### `join`

Wait for a child and collect its result.

`fn join<R>(task: Task<R>) -> R`

**Args**
- `task` — Owned handle to consume exactly once.

**Returns** — The child's return value `R`. A reference in the result keeps its lender
borrowed after the join.

**Waiting** — A completed child supplies the result immediately. Otherwise the caller can
park until the child finishes its work and cleanup. A waiting child releases its worker.
The root always resumes on the main thread.

**Errors** — If `R` is a `Result`, join all other children before propagating an error.
Use [`task::join_all`](../../task/README.md#join_all) to collect a batch in order.

**Example — use the result of one child**

```some-lang
import /fmt as fmt;

fn main() -> void {
    let child = spawn(|| 6 * 7);
    let local = 8;
    @(fmt::println) { local + join(move child) };
}
```

```output
50
```

### `request_cancel`

Request cooperative cancellation.

`fn request_cancel<R>(task: &Task<R>) -> void`

**Args**
- `task` — Borrow the child handle so the parent can still join it.

**Effect** — Sets the child's cancellation flag. The child decides when to return. A blocked
operation can continue after the request.

### `cancel_requested`

Poll the current task's cancellation state.

`fn cancel_requested() -> bool`

**Returns** — `true` if cancellation has been requested for this task. Check between work
units to leave time for cleanup.

**Example — wake a waiting child after requesting cancellation**

The event ends the wait. The cancellation request tells the child which result to return.
The parent still joins the child.

```some-lang
import /fmt as fmt;
import /wait as w;

fn main() -> void {
    let ready = w::event();
    let child = spawn(|| with (event = &ready) {
        w::wait(event);
        cancel_requested()
    });
    request_cancel(&child);
    w::signal(&ready);
    if (join(move child)) { @(fmt::println) { "cancelled" }; }
}
```

```output
cancelled
```

[Quick lookup](#quick-lookup)

## Task groups

### `TaskGroup` struct

An owned group of children that each return `void`.

`struct TaskGroup`

**Ownership** — The creating task owns the group. Helpers on that task can borrow it to
add work. A child cannot take the group or borrow it to add siblings. The group releases
each child after its cleanup finishes. It stores no individual result handles.

### `task_group`

Create an empty group for the current task.

`fn task_group() -> TaskGroup`

**Returns** — A new group. Bind it to a writable local to add children.

**Lifetime** — Call [`join_group`](#join_group) on every normal path out of the creating
function. Use [`task::scope`](../../task/README.md#scope) to arrange the wait around a
callback that can return early.

### `spawn_in`

Add one child to a group and queue its work.

`fn spawn_in(group: &mut TaskGroup, work: fn() -> void) -> void`

**Args**
- `group` — Exclusive borrow of a group in the calling task. The borrow ends after this
  call, so the caller can add another child.
- `work` — Zero-argument callable to run once in the child. The capture rules are the
  same as for [`spawn`](#spawn). Each child must return `void`.

**Effect** — The group takes responsibility for the child before the child can run.
The parent continues without waiting for a result.

**Ownership** — Move resources into the child or borrow values that live through
[`join_group`](#join_group). The parent must respect each child's loans until that wait.
Use [`spawn`](#spawn) when the parent needs an individual result or cancellation handle.

### `join_group`

Close a group and wait for its remaining children.

`fn join_group(group: TaskGroup) -> void`

**Args**
- `group` — Owned group to consume exactly once in the creating task.

**Effect** — Waits until all children finish their work and cleanup. An empty group returns
immediately. The parent can use the borrowed resources again after this call.

**Waiting** — The parent can park. Waiting does not request cancellation. A child that
needs the parent to signal an event can block the wait indefinitely. Signal that event
before closing the group.

**Example — lend a writable value to one child**

```some-lang
import /fmt as fmt;

fn main() -> void {
    let @value: i64 = 5;
    let @group = task_group();
    spawn_in(&mut group, || with (p = &mut value) {
        *p += 7;
    });
    join_group(move group);
    @(fmt::println) { value };
}
```

```output
12
```

[Quick lookup](#quick-lookup)

## Shared storage and claims

For a single operation, import `/sync` and call
[`h.try_with`](../../sync/README.md#try_with) or
[`h.try_with_mut`](../../sync/README.md#try_with_mut). Both publish
automatically. Use a [mutex](../../sync/README.md#mutex-struct) to wait
for access. [Sharing Data Between Tasks](../../../skills/some-lang/references/10a-sharing.md)
explains the difference between a borrow, a claim and a handle.

### `Shared` struct

An owning lifetime handle for a payload of type `T`. Several tasks can retain the same
storage. Access to the data requires a claim.

`struct Shared<T>`

### `Claim` struct

Exclusive access to one shared payload. Every normal path after acquisition must `publish`
the claim. Awaiting a task that needs the same claim can deadlock.

`struct Claim<T>`

### `shared`

Allocate shared storage.

`fn shared<T>(value: T) -> Shared<T>`

**Args**
- `value` — Payload to move into stable storage.

**Returns** — The first `Shared<T>` handle. Use `retain` to give another owner access to the
same storage.

### `retain`

Extend the lifetime of shared storage.

`fn retain<T>(handle: &Shared<T>) -> Shared<T>`

**Args**
- `handle` — Handle referring to the desired payload.

**Returns** — Another owner of the same storage, equivalent to `clone(handle)`. No payload
copy or claim is taken.

### `try_claim`

Attempt immediate exclusive access.

`fn try_claim<T>(handle: &Shared<T>) -> Option<Claim<T>>`

**Args**
- `handle` — Shared handle for the desired storage.

**Returns** — `Some(claim)` on success. `None` when another claimant holds it. A failed
attempt does not wait.

### `claim_mut`

Borrow the claimed data.

`fn claim_mut<T>(claim: &mut Claim<T>) -> &mut T`

**Args**
- `claim` — Exclusive reference to an acquired claim.

**Returns** — An exclusive reference to the payload. The borrow can end
at the last use of the reference and its reborrows. The claim stays active
until [`publish`](#publish). See the [counter example](../../../skills/some-lang/references/10a-sharing.md#10a4-publishing-a-change).

### `publish`

Make the payload available to the next claimant.

`fn publish<T>(owner: Claim<T>) -> void`

**Args**
- `owner` — Owned active claim to consume.

**Effect** — Ends exclusivity and makes completed updates visible. This discharges the
obligation created by successful acquisition.

**Failure** — The checker rejects publication if the payload lacks `Send`, a field is
missing or a caller still borrows the payload. The `Send` check also applies when
one task holds all handles. If the payload contains an exclusive reference, restore the
referenced value and end any reborrows before publication. Dropping the last
`Shared<T>` handle leaves an active claim in control until `publish` consumes it.

### `release`

Give up one lifetime handle.

`fn release<T>(owner: Shared<T>) -> void`

**Args**
- `owner` — Owned `Shared<T>` to consume.

**Effect** — Releases one reference, as dropping the handle does. Other owners keep the
storage alive. A claim still requires `publish`.

[Quick lookup](#quick-lookup)

## Foreign handles

### `ffi_is_null`

Check an opaque C handle without dereferencing it.

`fn ffi_is_null<T>(handle: T) -> bool`

**Args**
- `handle` — A value of a declared external handle type.

**Returns** — `true` for a null handle. A non-null result alone gives no guarantee about
lifetime or ownership.

### `model_unknown`

Represent an unconstrained result in a foreign function model.

`fn model_unknown<T>() -> T`

**Returns** — An independent unknown value of the requested scalar or handle type. Each call
represents a separate choice for analysis. Use only inside an extern model.

## Source map

| Source | Declarations |
| --- | --- |
| [types.lang](types.lang) | Owners, views, checked projections, enums, markers and the iterator interface |
| [collections.lang](collections.lang) | Arrays, sequence lengths and boxes |
| [matrix.lang](matrix.lang) | Matrix construction, row access, layout and recombination |
| [scalars.lang](scalars.lang) | Bit casts, signed integer parsing and program termination |
| [slices.lang](slices.lang) | Splitting and recombining exclusive slices |
| [strided.lang](strided.lang) | Internal sequence references and checked projections for [`/slice`](../../slice/README.md) |
| [concurrency.lang](concurrency.lang) | Atomics, tasks, cancellation, shared storage and claims |
| [ffi.lang](ffi.lang) | C handles and external models |

[Quick lookup](#quick-lookup) · [Prelude and `/clone`](../README.md) · [Standard library](../../README.md)
