# Strided views with `/slice`

Use `import /slice;` to read or change regularly spaced elements of a slice.
A view borrows the original elements. Creating a view leaves every element
at its original address. A write through a view updates the source.

For interleaved audio, use the channel number as the offset and the channel
count as the stride. A channel then has one logical index per frame.
The samples stay interleaved in memory. An API that requires contiguous
channel buffers still needs a copy when the channel has gaps.

Native code stores a fixed-size descriptor for a view or lane cursor.
The checked interpreters also track the identities of the selected cells.
Neither interpreter copies the element values to form a view.

## Quick lookup

| Task | Shared view | Writable view |
| --- | --- | --- |
| Create a view | [`StridedView`](#stridedview-struct) · [`strided`](#strided) | [`StridedViewMut`](#stridedviewmut-struct) · [`strided_mut`](#strided_mut) |
| Inspect the layout | [`.len()`](#view_len) · [`.stride()`](#view_stride) | [`.len()`](#mut_len) · [`.stride()`](#mut_stride) · [`.as_view()`](#as_view) |
| Borrow one element | [`.at(i)`](#at) · [`.get(i)`](#view_get) | [`.at_mut(i)`](#at_mut) · [`.get_mut(i)`](#view_get_mut) |
| Select a range | [`.subview(start, end)`](#subview) · [`.step_by(step)`](#step_by) | [`.subview_mut(start, end)`](#subview_mut) · [`.step_by_mut(step)`](#step_by_mut) |
| Borrow a contiguous slice | [`.as_slice()`](#as_slice) | [`.as_mut_slice()`](#as_mut_slice) |
| Start a cursor | [`StridedItems`](#strideditems-struct) · [`.items()`](#view_items) | [`StridedItemsMut`](#strideditemsmut-struct) · [`.items_mut()`](#items_mut) |
| Split by position | [`.subview(start, end)`](#subview) | [`.split_at(mid)`](#split_at_mut) |

[Split by lane](#split_lanes_mut) · [`LanesMut`](#lanesmut-struct) · [`.len()`](#lanes_len) · [`.take_lane()`](#take_lane) · [Revisit lanes by index](#revisit-lanes-by-index) · [Process two channels together](#process-two-channels-together)

[Standard library](../README.md) · [Slices](../../skills/some-lang/references/03-collections.md#33-partitioning-non-overlapping-writable-regions) · [Iterator adapters](../iter/README.md) · [Tasks](../../skills/some-lang/references/10-tasks.md#102-concurrently-modifying-different-ranges-of-an-array)

## Shared views

### `StridedView` struct

Read a sequence at a fixed stride.

`struct StridedView<T> { private data: &__Strided<T>; }`

**Fields** — The private reference `data` records the source, first
element, logical length and stride. Copying a view copies this descriptor.
Each copy keeps the source borrowed.

### `strided`

Borrow elements at source indices `offset + i * stride` for consecutive
logical indices `i` starting at zero.

`fn strided<T>(xs: &[T], offset: usize, stride: usize) -> StridedView<T> = .strided`

**Args**
- `xs` — Input slice. All positions are relative to its first element.
- `offset` — First source index, from zero through `len(xs)`.
- `stride` — Positive distance between elements, in elements of `T`.

**Returns** — All selected elements up to the end of `xs`. An offset
equal to the slice length gives an empty view.

**Failure** — An offset past the end or a zero stride aborts the program.

**Example — read the right channel twice**

```some-lang
import /fmt as fmt;
import /slice;

fn main() -> void {
    let pcm = [1, 10, 2, 20, 3, 30];
    let right = pcm[..].strided(1, 2);
    let @samples = right.items();
    for (x in &mut samples) {
        @(fmt::println) { *x };
    }
    @(fmt::println) { "first {}", *right.at(0) };
}
```

```output
10
20
30
first 10
```

### `view_len`

Count the elements of a shared view.

`fn view_len<T>(v: StridedView<T>) -> usize = .len`

**Args**
- `v` — View to inspect.

**Returns** — The number of logical elements, including zero for an empty view.

### `view_stride`

Read the physical spacing of a shared view.

`fn view_stride<T>(v: StridedView<T>) -> usize = .stride`

**Args**
- `v` — View to inspect.

**Returns** — The distance in source elements between consecutive logical
indices. Empty and single-element views retain the specified stride.

### `at`

Borrow an element at a required position.

`fn at<T>(v: StridedView<T>, i: usize) -> &T = .at`

**Args**
- `v` — Shared view.
- `i` — Zero-based logical index, less than `v.len()`.

**Returns** — A shared reference to the selected source element.

**Failure** — An index outside the view aborts the program.

### `view_get`

Try to borrow one element.

`fn view_get<T>(v: StridedView<T>, i: usize) -> Option<&T> = .get`

**Args**
- `v` — Shared view.
- `i` — Zero-based logical index.

**Returns** — `Some(reference)` for an element in the view or `None` if
`i >= v.len()`.

### `subview`

Select a half-open range of logical indices.

`fn subview<T>(v: StridedView<T>, start: usize, end: usize) -> StridedView<T> = .subview`

**Args**
- `v` — Shared view.
- `start` — First index to include.
- `end` — First index to exclude. The upper limit is `v.len()`.

**Returns** — A view of `end - start` elements with the same stride.
Equal endpoints give an empty view.

**Failure** — The program aborts if `start > end` or `end > v.len()`.

### `step_by`

Select every `step`-th logical element, starting at index zero.

`fn step_by<T>(v: StridedView<T>, step: usize) -> StridedView<T> = .step_by`

**Args**
- `v` — Shared view.
- `step` — Positive distance in logical elements of `v`.

**Returns** — A view with stride `v.stride() * step`.

**Failure** — A zero step or a product that exceeds `usize` aborts the
program. The product must fit even for an empty or single-element view.

### `as_slice`

Try to borrow the entire view as a contiguous slice.

`fn as_slice<T>(v: StridedView<T>) -> Option<&[T]> = .as_slice`

**Args**
- `v` — Shared view.

**Returns** — `Some(slice)` if the stride is one or the view contains
at most one element. Otherwise the result is `None`. No slice includes
a skipped element.

**Example — select every second reading within a channel**

```some-lang
import /fmt as fmt;
import /slice;
import /unwrap;

fn main() -> void {
    let values = [1, 10, 2, 20, 3, 30, 4, 40];
    let right = values[..].strided(1, 2);
    let part = right.subview(1, 4).step_by(2);
    @(fmt::println) { "{} {}", part.len(), part.stride() };
    @(fmt::println) { *part.get(1).unwrap() };
    let last = part.subview(1, 2).as_slice().unwrap();
    @(fmt::println) { last[0] };
}
```

```output
2 4
40
40
```

## Writable views

### `StridedViewMut` struct

Access selected elements through an exclusive borrow.

`struct StridedViewMut<T> { private data: &mut __Strided<T>; }`

**Fields** — The private reference `data` records the layout and the
exclusive borrow. Move the view to transfer access. A subview or cursor
borrows the view temporarily. End conflicting borrows before using it again.

### `strided_mut`

Borrow a regularly spaced subset of one writable slice.

`fn strided_mut<T>(xs: &mut [T], offset: usize, stride: usize) -> StridedViewMut<T> = .strided_mut`

**Args**
- `xs` — Exclusive input slice. To borrow a named slice `s` again later,
  pass `&mut *s`.
- `offset` — First source index, from zero through the slice length.
- `stride` — Positive distance in source elements.

**Returns** — A writable view of the elements at `offset + i * stride`.
The view retains the input borrow. For simultaneous access to several
lanes, call [`split_lanes_mut`](#split_lanes_mut) once.

**Failure** — An offset past the end or a zero stride aborts the program.

### `mut_len`

Count the elements of a writable view.

`fn mut_len<T>(v: &StridedViewMut<T>) -> usize = .len`

**Args**
- `v` — View to inspect.

**Returns** — The number of logical elements.

### `mut_stride`

Read the physical spacing of a writable view.

`fn mut_stride<T>(v: &StridedViewMut<T>) -> usize = .stride`

**Args**
- `v` — View to inspect.

**Returns** — The distance in source elements between consecutive logical indices.

### `as_view`

Borrow a writable view for reading.

`fn as_view<T>(v: &StridedViewMut<T>) -> StridedView<T> = .as_view`

**Args**
- `v` — Writable view to read.

**Returns** — A shared view of the same elements. End all uses of the
shared view and its copies before writing to those elements.

### `at_mut`

Borrow an element for writing at a required position.

`fn at_mut<T>(v: &mut StridedViewMut<T>, i: usize) -> &mut T = .at_mut`

**Args**
- `v` — Writable view.
- `i` — Zero-based logical index, less than `v.len()`.

**Returns** — An exclusive reference to the selected source element.
To hold two writable elements at once, first split the view by position
or split the original slice by lane.

**Failure** — An index outside the view aborts the program.

### `view_get_mut`

Try to borrow one element for writing.

`fn view_get_mut<T>(v: &mut StridedViewMut<T>, i: usize) -> Option<&mut T> = .get_mut`

**Args**
- `v` — Writable view.
- `i` — Zero-based logical index.

**Returns** — `Some(reference)` for an element in the view or `None` if
`i >= v.len()`.

### `subview_mut`

Borrow a half-open range of logical indices for writing.

`fn subview_mut<T>(v: &mut StridedViewMut<T>, start: usize, end: usize) -> StridedViewMut<T> = .subview_mut`

**Args**
- `v` — Writable view to reborrow.
- `start` — First index to include.
- `end` — First index to exclude. The upper limit is `v.len()`.

**Returns** — A view of `end - start` elements with the same stride.
Equal endpoints give an empty view.

**Failure** — The program aborts if `start > end` or `end > v.len()`.

### `step_by_mut`

Borrow every `step`-th logical element for writing, starting at index zero.

`fn step_by_mut<T>(v: &mut StridedViewMut<T>, step: usize) -> StridedViewMut<T> = .step_by_mut`

**Args**
- `v` — Writable view to reborrow.
- `step` — Positive distance in logical elements of `v`.

**Returns** — A writable view with stride `v.stride() * step`.

**Failure** — A zero step or a stride product that exceeds `usize` aborts
the program, including for an empty or single-element view.

**Example — update a selection and reuse the parent**

```some-lang
import /fmt as fmt;
import /slice;
import /unwrap;

fn main() -> void {
    let @values = [1, 10, 2, 20, 3, 30, 4, 40];
    let @right = strided_mut(&mut values[..], 1, 2);
    {
        let @tail = right.subview_mut(1, 4);
        let @selected = tail.step_by_mut(2);
        *selected.get_mut(1).unwrap() += 2;
    }
    *right.at_mut(0) += 1;
    let read = right.as_view();
    @(fmt::println) { "{} {}", *read.at(0), *read.at(3) };
}
```

```output
11 42
```

### `as_mut_slice`

Try to borrow the entire view as a contiguous writable slice.

`fn as_mut_slice<T>(v: &mut StridedViewMut<T>) -> Option<&mut [T]> = .as_mut_slice`

**Args**
- `v` — Writable view to reborrow.

**Returns** — `Some(slice)` if the stride is one or the view has at most
one element. Otherwise the result is `None`. Two such slices can
[recombine](../prelude/builtins/README.md#recombine_slices) only in
physical order with no gap in the original storage.

### `split_at_mut`

Consume a writable view and partition it at a logical index.

`fn split_at_mut<T>(v: StridedViewMut<T>, mid: usize) -> (StridedViewMut<T>, StridedViewMut<T>) = .split_at`

**Args**
- `v` — View to consume. Use `(move v).split_at(mid)` for a named view.
- `mid` — Number of elements in the first part, from zero through `v.len()`.

**Returns** — Two independent writable views. The first contains
`[0, mid)`. The second contains `[mid, v.len())`. Both keep the stride.
Either part can be empty.

**Failure** — A split past the logical end aborts the program.

**Example — hold both parts of a channel**

```some-lang
import /fmt as fmt;
import /slice;
import /unwrap;

fn main() -> void {
    let @pcm = [1, 10, 2, 20, 3, 30];
    {
        let left = pcm[..].strided_mut(0, 2);
        let (@head, @tail) = (move left).split_at(1);
        let first = head.as_mut_slice().unwrap();
        let last = tail.at_mut(1);
        first[0] += *last;
        *last = 0;
    }
    @(fmt::println) { "{} {} {}", pcm[0], pcm[1], pcm[4] };
}
```

```output
4 10 0
```

## Lane partition

### `LanesMut` struct

Transfer one independent writable lane per request.

`struct LanesMut<T> { private remaining: &mut __Lanes<T>; }`

**Fields** — The private reference `remaining` holds the unissued lanes.
The cursor is move-only. [`next`](../prelude/builtins/README.md#next)
and `.take_lane()` advance the same cursor.

### `split_lanes_mut`

Partition a slice by its indices modulo `width`.

`fn split_lanes_mut<T>(xs: &mut [T], width: usize) -> LanesMut<T> = .split_lanes_mut`

**Args**
- `xs` — Exclusive input slice. The first element of this slice has index zero.
- `width` — Positive number of lanes. For interleaved audio, use the
  channel count.

**Returns** — A cursor over exactly `width` lanes in order. Lane `c`
contains indices `c`, `c + width`, `c + 2 * width` and so on while the
index is within the slice. If the last frame is incomplete, the first
lanes contain one more element. When `width` exceeds the slice length,
the last lanes are empty. Every source element belongs to exactly one lane.

**Failure** — A width of zero aborts the program.

For a runtime channel count, use `for (@lane in &mut lanes)` to process
one writable lane per iteration. This needs no array of descriptors.
To store the views for later use, see [Revisit lanes by index](#revisit-lanes-by-index).

**Example — inspect a partial frame**

```some-lang
import /fmt as fmt;
import /slice;

fn main() -> void {
    let @pcm = [1, 10, 100, 2, 20];
    let @lanes = pcm[..].split_lanes_mut(3);
    for (lane in &mut lanes) {
        @(fmt::println) { lane.len() };
    }
    @(fmt::println) { "remaining {}", lanes.len() };
}
```

```output
2
2
1
remaining 0
```

### `lanes_len`

Count the lanes that the cursor can still transfer.

`fn lanes_len<T>(lanes: &LanesMut<T>) -> usize = .len`

**Args**
- `lanes` — Cursor to inspect.

**Returns** — The number of remaining lanes, including empty lanes.

### `take_lane`

Remove the next lane from the cursor.

`fn take_lane<T>(lanes: &mut LanesMut<T>) -> Option<StridedViewMut<T>> = .take_lane`

**Args**
- `lanes` — Cursor returned by `split_lanes_mut`.

**Returns** — `Some(view)` for each lane, including an empty lane.
After the last lane, each call returns `None`. The caller can keep earlier
lanes while taking new ones. Dropping the cursor releases the unissued
lanes. Issued views retain their own borrows.

**Example — process one channel per task**

The loop transfers each lane to one task. The [task group](../prelude/builtins/README.md#task-groups)
waits for every task before the parent reads the buffer.

```some-lang
import /fmt as fmt;
import /slice;

fn adjust(@lane: StridedViewMut<i64>, bias: i64) -> void {
    let @items = lane.items_mut();
    for (x in &mut items) { *x += bias; }
}

fn main() -> void {
    let @pcm = [1, 10, 100, 2, 20];
    {
        let @lanes = split_lanes_mut(&mut pcm[..], 3);
        let @tasks = task_group();
        let @bias = 0;
        for (lane in &mut lanes) {
            bias += 1;
            spawn_in(&mut tasks, || with (v = move lane, b = bias) adjust(move v, b));
        }
        join_group(move tasks);
    }
    @(fmt::println) { "{} {} {} {} {}", pcm[0], pcm[1], pcm[2], pcm[3], pcm[4] };
}
```

```output
2 12 103 3 22
```

### Revisit lanes by index

**Example — visit the channels in reverse order twice**

[`collect`](../iter/README.md#collect) allocates an array of view
descriptors. The samples stay in `pcm`. With a dynamic index, the
checker can reject a nested borrow such as `channels[i].items_mut()`.
Borrow the slot first. Move out its descriptor. Finish using the cursor
before returning the descriptor to the same slot.

```some-lang
import /fmt as fmt;
import /iter;
import /slice;

fn main() -> void {
    let @pcm = [1, 10, 100, 2, 20, 200];
    {
        let @channels = split_lanes_mut(&mut pcm[..], 3).collect();
        for (j in 0..6) {
            let i = 2 - j % 3;
            let slot = &mut channels[i];
            let @lane = move *slot;
            {
                let @items = lane.items_mut();
                for (v in &mut items) { *v += i as i64; }
            }
            *slot = move lane;
        }
    }
    @(fmt::println) { "{} {} {}", pcm[0], pcm[1], pcm[2] };
}
```

```output
1 12 104
```

## Element cursors

### `StridedItems` struct

Advance through the shared elements of one view.

`struct StridedItems<T> { private view: StridedView<T>; private index: usize; }`

**Fields** — The private field `view` stores a copy of the shared view.
The private field `index` identifies the next logical position.
[`next`](../prelude/builtins/README.md#next) returns `Option<&T>`.

### `view_items`

Start a shared cursor at index zero.

`fn view_items<T>(v: StridedView<T>) -> StridedItems<T> = .items`

**Args**
- `v` — Shared view to iterate.

**Returns** — A fresh cursor. Each cursor has its own position.
Advancing one cursor leaves the view and other cursors unchanged.

### `StridedItemsMut` struct

Advance through the writable elements of one view.

`struct StridedItemsMut<T> { private view: &mut StridedViewMut<T>; private index: usize; }`

**Fields** — The private field `view` borrows the writable view.
The private field `index` identifies the next logical position.
[`next`](../prelude/builtins/README.md#next) returns `Option<&mut T>`.

### `items_mut`

Start a writable cursor at logical index zero.

`fn items_mut<T>(v: &mut StridedViewMut<T>) -> StridedItemsMut<T> = .items_mut`

**Args**
- `v` — Writable view to iterate.

**Returns** — A cursor that borrows `v` exclusively. Finish using the
current element before advancing this cursor. To advance two cursors
together, create them from separate views.

### Process two channels together

**Example — mix stereo samples in place**

[`zip`](../iter/README.md#zip) stops when either channel ends. An unmatched
sample at the end of the left channel keeps its value.

```some-lang
import /fmt as fmt;
import /iter;
import /slice;
import /unwrap;

fn main() -> void {
    let @pcm = [6, 2, 10, 4, 9];
    {
        let @lanes = split_lanes_mut(&mut pcm[..], 2);
        let @left = lanes.take_lane().unwrap();
        let @right = lanes.take_lane().unwrap();
        let @pairs = zip(left.items_mut(), right.items_mut());
        for ((l, r) in &mut pairs) {
            let mid = (*l + *r) / 2;
            let side = (*l - *r) / 2;
            *l = mid;
            *r = side;
        }
    }
    @(fmt::println) { "{} {} {} {} {}", pcm[0], pcm[1], pcm[2], pcm[3], pcm[4] };
}
```

```output
4 2 7 3 9
```
