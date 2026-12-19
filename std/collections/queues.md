# Deques and binary heaps with `/collections`

Use `import /collections;` for the constructors and receiver selectors
below. Choose a deque when insertion order matters. Choose a binary heap
when a comparison determines which item to remove next.

## Quick lookup

| Task | Reference |
| --- | --- |
| [Create a deque](#create-a-deque) | [`Deque`](#deque-struct) · [`deque`](#deque) · [`deque_from`](#deque_from) · [`deque_len`](#deque_len) · [`deque_is_empty`](#deque_is_empty) · [`deque_clear`](#deque_clear) |
| [Add or remove items](#add-or-remove-items) | [`deque_push_front`](#deque_push_front) · [`deque_push_back`](#deque_push_back) · [`deque_pop_front`](#deque_pop_front) · [`deque_pop_back`](#deque_pop_back) |
| [Borrow deque items](#borrow-deque-items) | [`deque_front`](#deque_front) · [`deque_back`](#deque_back) · [`deque_get`](#deque_get) · [`deque_front_mut`](#deque_front_mut) · [`deque_back_mut`](#deque_back_mut) · [`deque_get_mut`](#deque_get_mut) |
| [Traverse a deque](#traverse-a-deque) | [`deque_iter`](#deque_iter) · [`deque_iter_mut`](#deque_iter_mut) · [`deque_into_iter`](#deque_into_iter) |
| [Create a priority queue](#create-a-priority-queue) | [`BinaryHeap`](#binaryheap-struct) · [`heap`](#heap) · [`heap_from`](#heap_from) · [`heap_len`](#heap_len) · [`heap_is_empty`](#heap_is_empty) · [`heap_clear`](#heap_clear) |
| [Use a priority queue](#use-a-priority-queue) | [`heap_push`](#heap_push) · [`heap_peek`](#heap_peek) · [`heap_pop`](#heap_pop) |
| [Traverse a heap](#traverse-a-heap) | [`heap_iter`](#heap_iter) · [`heap_into_iter`](#heap_into_iter) |

[Collections](README.md) · [Moving and borrowing](../../skills/some-lang/references/02-ownership.md) · [Iterators](../iter/README.md) · [Comparing items](../algorithm/README.md#sort_by)

## Create a deque

### `Deque` struct

Own a sequence that supports insertion and removal at either end.

`struct Deque<T>`

The private fields store a circular buffer, the front position and the
number of live items. Logical index zero always refers to the front.
Indexing and removal at either end take constant time. Insertion takes
amortized constant time. When the buffer fills, the deque grows the
buffer and moves the wrapped prefix behind the old tail.

An item that contains a reference keeps its lender borrowed. Removing
the item transfers this obligation to the caller. For a dynamic index,
the checker can retain a borrow for several possible items. It can
reject updates to entries that hold a callback, an unjoined task or
an unpublished claim.

### `deque`

Create an empty deque.

`fn deque<T>() -> Deque<T>`

**Returns** — An empty owner. Specify the item type, for example
`deque::<i64>()`, when the context does not determine it.

### `deque_from`

Move the items of an array into a deque in index order.

`fn deque_from<T>(items: Array<T>) -> Deque<T>`

**Args**
- `items` — Owned input array. Pass a named array with `move`.

**Returns** — A new deque with the first array item at the front.
Construction takes linear time. An empty array gives an empty deque.

### `deque_len`

Count the items in the deque.

`fn deque_len<T>(q: &Deque<T>) -> usize = .len`

**Args**
- `q` — Deque to inspect.

**Returns** — The number of live items.

### `deque_is_empty`

Check whether the deque contains any items.

`fn deque_is_empty<T>(q: &Deque<T>) -> bool = .is_empty`

**Args**
- `q` — Deque to inspect.

**Returns** — `true` when `q.len() == 0`.

### `deque_clear`

Remove all items from the deque.

`fn deque_clear<T>(q: &mut Deque<T>) -> void = .clear`

**Args**
- `q` — Deque to empty.

**Effect** — Drops the remaining items and resets the length to zero.
The caller can reuse the deque.

## Add or remove items

### `deque_push_front`

Insert an item before the current front.

`fn deque_push_front<T>(q: &mut Deque<T>, item: T) -> void = .push_front`

**Args**
- `q` — Deque to extend.
- `item` — New first item. Use `move` for a named noncopyable value.

**Effect** — The deque owns the item and its length increases by one.

### `deque_push_back`

Append an item after the current back.

`fn deque_push_back<T>(q: &mut Deque<T>, item: T) -> void = .push_back`

**Args**
- `q` — Deque to extend.
- `item` — New last item. Use `move` for a named noncopyable value.

**Effect** — The deque owns the item and its length increases by one.

### `deque_pop_front`

Remove the first item.

`fn deque_pop_front<T>(q: &mut Deque<T>) -> Option<T> = .pop_front`

**Args**
- `q` — Deque to shorten.

**Returns** — `Some(item)` transfers the former front to the caller.
An empty deque returns `None`.

### `deque_pop_back`

Remove the last item.

`fn deque_pop_back<T>(q: &mut Deque<T>) -> Option<T> = .pop_back`

**Args**
- `q` — Deque to shorten.

**Returns** — `Some(item)` transfers the former back to the caller.
An empty deque returns `None`.

**Example — serve the oldest job or move an urgent job to the front**

```some-lang
import /fmt as fmt;
import /collections;
import /unwrap;

fn main() -> void {
    let @jobs = deque::<i64>();
    jobs.push_back(4);
    jobs.push_back(5);
    jobs.push_front(9);
    let urgent = jobs.pop_front().unwrap();
    let oldest = jobs.pop_front().unwrap();
    let last = jobs.pop_back().unwrap();
    @(fmt::println) { "{} {} {}", urgent, oldest, last };
}
```

```output
9 4 5
```

## Borrow deque items

A successful lookup keeps the item in the deque. End the borrow before
adding, removing or clearing items. A mutable borrow also prevents a
second lookup through the deque while the borrow is live.

### `deque_front`

Borrow the first item.

`fn deque_front<T>(q: &Deque<T>) -> Option<&T> = .front`

**Args**
- `q` — Deque to inspect.

**Returns** — A shared reference in `Some`, or `None` for an empty deque.

### `deque_back`

Borrow the last item.

`fn deque_back<T>(q: &Deque<T>) -> Option<&T> = .back`

**Args**
- `q` — Deque to inspect.

**Returns** — A shared reference in `Some`, or `None` for an empty deque.

### `deque_get`

Borrow an item by its logical index.

`fn deque_get<T>(q: &Deque<T>, i: usize) -> Option<&T> = .get`

**Args**
- `q` — Deque to inspect.
- `i` — Zero-based offset from the front.

**Returns** — A shared reference in `Some`, or `None` when `i >= q.len()`.

### `deque_front_mut`

Borrow the first item for writing.

`fn deque_front_mut<T>(q: &mut Deque<T>) -> Option<&mut T> = .front_mut`

**Args**
- `q` — Deque to update.

**Returns** — An exclusive reference in `Some`, or `None` for an empty deque.

### `deque_back_mut`

Borrow the last item for writing.

`fn deque_back_mut<T>(q: &mut Deque<T>) -> Option<&mut T> = .back_mut`

**Args**
- `q` — Deque to update.

**Returns** — An exclusive reference in `Some`, or `None` for an empty deque.

### `deque_get_mut`

Borrow an item for writing by its logical index.

`fn deque_get_mut<T>(q: &mut Deque<T>, i: usize) -> Option<&mut T> = .get_mut`

**Args**
- `q` — Deque to update.
- `i` — Zero-based offset from the front.

**Returns** — An exclusive reference in `Some`, or `None` when `i >= q.len()`.

**Example — edit an item after the front moves**

```some-lang
import /fmt as fmt;
import /collections;
import /unwrap;

fn main() -> void {
    let @q = deque_from([10, 20, 30]);
    let _ = q.pop_front();
    q.push_back(40);
    *q.get_mut(1).unwrap() += 2;
    let front = q.front().unwrap();
    let middle = q.get(1).unwrap();
    let back = q.back().unwrap();
    @(fmt::println) { "{} {} {}", *front, *middle, *back };
}
```

```output
20 32 40
```

## Traverse a deque

All three iterators start at the front and stop after the back.

### `deque_iter`

Visit the items through shared references.

`gen deque_iter<T>(q: &Deque<T>) -> &T = .iter`

**Args**
- `q` — Deque to borrow for the traversal.

**Returns** — An iterator that yields one shared reference per item.
End the iterator and its outstanding borrows before modifying the deque.

### `deque_iter_mut`

Visit the items through exclusive references.

`gen deque_iter_mut<T>(q: &mut Deque<T>) -> &mut T = .iter_mut`

**Args**
- `q` — Deque to borrow exclusively for the traversal.

**Returns** — An iterator that lends one writable item at a time. End
the current borrow before requesting the next item.

### `deque_into_iter`

Consume the deque and visit each owned item.

`gen deque_into_iter<T>(@q: Deque<T>) -> T = .into_iter`

**Args**
- `q` — Deque to transfer to the iterator.

**Returns** — An iterator that transfers ownership of each item to the
caller. Dropping the iterator cleans up the remaining items.

**Example — update and then consume noncopyable items**

```some-lang
import /fmt as fmt;
import /collections;

fn main() -> void {
    let @q = deque_from([boxed(1), boxed(2), boxed(3)]);
    {
        let @items = q.iter_mut();
        for (p in &mut items) { **p += 1; }
    }
    let @owners = (move q).into_iter();
    for (item in &mut owners) { @(fmt::println) { unbox(move item) }; }
}
```

```output
2
3
4
```

## Create a priority queue

### `BinaryHeap` struct

Own a priority queue ordered by a comparison function.

`struct BinaryHeap<T>`

The private fields store an array and a comparison function. A parent
always has at least as much priority as each child. `before(a, b)`
must return `true` when `a` should leave the heap before `b`. Use a
consistent strict weak ordering. Items of equal priority can leave in
either order. A comparator can update its captures, for example to count
comparisons. It must preserve the ordering throughout the heap's lifetime.

The signatures below use `alg` for `import /algorithm as alg;`.
Use the [`alg::swap`](../algorithm/README.md#swap) bound in generic
functions that reorder heap items. The checker must be able to track
each item's borrows and cleanup obligations through the exchange. It can
reject comparisons that dereference dynamically selected references to
different storage locations.

Use a [mutex](../sync/README.md#mutex-struct) to let tasks push and pop
items from the same heap. Each guard protects both the items and the
comparator. A borrowed capture keeps its lender borrowed until the heap
and all handles to it have released the capture.

### `heap`

Create an empty binary heap.

`fn heap<T>(before: fn(&T, &T) -> bool) -> BinaryHeap<T>`

**Args**
- `before` — Comparison function. For integers, `|a, b| *a < *b` gives
  the smallest item priority. Use `>` for the largest item.

**Returns** — A new heap that owns the comparator and its captures.

### `heap_from`

Build a heap from an owned array in linear time.

`fn heap_from<T: alg::swap>(data: Array<T>, before: fn(&T, &T) -> bool) -> BinaryHeap<T>`

**Args**
- `data` — Items to rearrange. Pass a named array with `move`.
- `before` — Comparison function for the lifetime of the heap.

**Returns** — A heap that owns the array and the comparator. An empty
array gives an empty heap.

### `heap_len`

Count the items in the heap.

`fn heap_len<T>(h: &BinaryHeap<T>) -> usize = .len`

**Args**
- `h` — Heap to inspect.

**Returns** — The number of items.

### `heap_is_empty`

Check whether the heap contains any items.

`fn heap_is_empty<T>(h: &BinaryHeap<T>) -> bool = .is_empty`

**Args**
- `h` — Heap to inspect.

**Returns** — `true` when `h.len() == 0`.

### `heap_clear`

Remove every item from the heap.

`fn heap_clear<T>(h: &mut BinaryHeap<T>) -> void = .clear`

**Args**
- `h` — Heap to empty.

**Effect** — Drops all items and retains the comparator. Any borrow
held by the comparator stays live.

## Use a priority queue

### `heap_push`

Insert one item and restore heap order.

`fn heap_push<T: alg::swap>(h: &mut BinaryHeap<T>, item: T) -> void = .push`

**Args**
- `h` — Heap to extend.
- `item` — Value to transfer to the heap.

**Effect** — Increases the length by one. Insertion uses at most a
logarithmic number of comparisons. The array can grow on insertion.

### `heap_peek`

Borrow the highest-priority item in constant time.

`fn heap_peek<T>(h: &BinaryHeap<T>) -> Option<&T> = .peek`

**Args**
- `h` — Heap to inspect.

**Returns** — A shared reference in `Some`, or `None` for an empty heap.
End the borrow before changing the heap. To change an item's priority,
pop the item, modify it and push it back.

### `heap_pop`

Remove the highest-priority item in logarithmic time.

`fn heap_pop<T: alg::swap>(h: &mut BinaryHeap<T>) -> Option<T> = .pop`

**Args**
- `h` — Heap to shorten.

**Returns** — `Some(item)` transfers the removed value to the caller.
An empty heap returns `None`.

**Example — process the earliest deadline first**

```some-lang
import /fmt as fmt;
import /collections;
import /unwrap;

fn main() -> void {
    let @deadlines = heap::<i64>(|a, b| *a < *b);
    deadlines.push(30);
    deadlines.push(10);
    deadlines.push(20);
    @(fmt::println) { *deadlines.peek().unwrap() };
    while (!deadlines.is_empty()) {
        @(fmt::println) { deadlines.pop().unwrap() };
    }
}
```

```output
10
10
20
30
```

**Example — put a shared priority queue behind a mutex**

The worker inserts two jobs. The parent waits for the worker before it
locks the queue. The comparator captures `largest_first` when the parent
creates the heap. Both tasks use that ordering.

```some-lang
import /fmt as fmt;
import /collections;
import /sync;
import /unwrap;

fn main() -> void {
    let largest_first = true;
    let queue = mutex(heap::<i64>(|a, b| {
        if (largest_first) { *a > *b } else { *a < *b }
    }));
    let worker = spawn(|| with (jobs = queue.clone()) {
        let @guard = jobs.lock();
        (*guard.value()).push(7);
        (*guard.value()).push(18);
    });
    join(move worker);
    let @guard = queue.lock();
    @(fmt::println) { (*guard.value()).pop().unwrap() };
    @(fmt::println) { (*guard.value()).pop().unwrap() };
}
```

```output
18
7
```

## Traverse a heap

### `heap_iter`

Borrow items in the heap's internal array order.

`gen heap_iter<T>(h: &BinaryHeap<T>) -> &T = .iter`

**Args**
- `h` — Heap to borrow for the traversal.

**Returns** — An iterator that yields shared references in linear time.
The order after the first item is unspecified. End the iterator and its
outstanding borrows before changing the heap.

### `heap_into_iter`

Consume the heap in priority order.

`gen heap_into_iter<T: alg::swap>(@h: BinaryHeap<T>) -> T = .into_iter`

**Args**
- `h` — Heap to transfer to the iterator.

**Returns** — An iterator that yields the same sequence as repeated
calls to `pop`. A full traversal of `n` items takes `O(n log n)` time.
Dropping the iterator cleans up the remaining items and comparator.

**Example — total the scores and then consume them in descending order**

```some-lang
import /fmt as fmt;
import /collections;

fn main() -> void {
    let scores = heap_from([3, 5, 1, 5], |a, b| *a > *b);
    {
        let @view = scores.iter();
        let @sum: i64 = 0;
        for (item in &mut view) { sum += *item; }
        @(fmt::println) { sum };
    }
    let @ranked = (move scores).into_iter();
    for (score in &mut ranked) { @(fmt::println) { score }; }
}
```

```output
14
5
5
3
1
```

[Quick lookup](#quick-lookup) · [Collections](README.md)
