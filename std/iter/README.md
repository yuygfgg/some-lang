# Iterator adapters with `/iter`

Use `import /iter;` to advance a slice cursor, compose lazy adapters or
consume a sequence. Adapters own their sources. To keep a cursor, call
[`next(&mut source)`](../prelude/builtins/README.md#next) directly.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Slice cursors](#slice-cursors) | [`Items`](#items-struct) · [`items`](#items) |
| [Lazy adapters](#lazy-adapters) | [`map`](#map) · [`take`](#take) · [`filter`](#filter) · [`skip`](#skip) · [`enumerate`](#enumerate) · [`zip`](#zip) |
| [Early exit](#early-exit) | [`find`](#find) · [`any`](#any) · [`all`](#all) |
| [Reduction](#reduction) | [`fold`](#fold) · [`count`](#count) · [`collect`](#collect) |

[Sum two squares](#fold) · [Standard library](../README.md) · [Closures, generators and iterators](../../skills/some-lang/references/05-iteration.md)

## Slice cursors

### `Items` struct

Advance through shared references to the elements of one slice.

`struct Items<T> { private data: &[T]; private index: usize; }`

**Fields** — The input slice and next index are private. Create the cursor
with `items`. Its [`next`](../prelude/builtins/README.md#next) operation
returns `Option<&T>`.

### `items`

Start a read-only cursor at the first element of a slice.

`fn items<T>(data: &[T]) -> Items<T> = .items`

**Args**
- `data` — Input slice. Use `&xs[..]` for an array.

**Returns** — A cursor that borrows the slice. Each item borrows its
element directly. Keep the array alive while using either the cursor or
the items.

**Example — sum a slice without moving the array**

```some-lang
import /fmt as fmt;
import /iter;

fn main() -> void {
    let xs = [1, 4, 5];
    let total = items(&xs[..]).fold(0, |acc, x| acc + *x);
    @(fmt::println) { total };
}
```

```output
10
```

## Lazy adapters

Creating an adapter stores the inputs in a generator frame. The first request for an
item starts the body. A frame keeps any borrows held by its inputs.

### `map`

Apply a conversion to each requested item, in source order.

`gen map<I: Iterator<Item = _>, U>(@source: I, @transform: fn(Item) -> U) -> U = .map`

**Method** — `(move source).map(transform)`.

**Args**
- `source` — An iterator of `Item` values. Transfer an existing noncopyable iterator with
  `move`.
- `transform` — A callable that receives one item by value and returns a `U`. The frame
  keeps the same callable across requests.

**Yields** — One `U` for each `Some(item)`. The first `None` ends iteration. An empty source
never calls `transform`.

**Example** — Mapping `n * n` over `3, 4` produces `9, 16`. Stopping after one result calls
the transform once.

### `take`

Limit the number of items requested from a source.

`gen take<I: Iterator<Item = _>>(@source: I, @count: usize) -> Item = .take`

**Method** — `(move source).take(count)`.

**Args**
- `source` — The iterator to own. Dropping the adapter also drops any remaining source state.
- `count` — Maximum number of items, measured from the current cursor position.

**Yields** — Up to `count` unchanged items. Stops at the first `None` or the limit,
whichever comes first. A zero limit makes no call to `next`.

**Boundary** — Taking two items from a longer source makes two successful requests. The
adapter does not probe for a third.

### `filter`

Yield only the items accepted by a predicate.

`gen filter<I: Iterator<Item = _>>(@source: I, @keep: fn(&Item) -> bool) -> Item = .filter`

**Args**
- `source` — Iterator to own.
- `keep` — Callback that borrows each item. If `Item` is `&T`, the callback
  receives `&&T`.

**Yields** — Each accepted item by value. Rejected items are dropped.

### `skip`

Discard an initial number of items.

`gen skip<I: Iterator<Item = _>>(@source: I, @count: usize) -> Item = .skip`

**Args**
- `source` — Iterator to own.
- `count` — Number of items to skip from the current position.

**Yields** — Each remaining item. Skipping zero preserves all items.
A shorter source produces no items.

**Example — skip a header and keep positive values**

```some-lang
import /fmt as fmt;
import /iter;

fn main() -> void {
    let xs = [99, 2, -1, 5];
    let kept = items(&xs[..]).skip(1).filter(|n| **n > 0).map(|n| *n).collect();
    for (n in &kept[..]) { @(fmt::println) { *n }; }
}
```

```output
2
5
```

### `enumerate`

Add a zero-based index to each item.

`gen enumerate<I: Iterator<Item = _>>(@source: I) -> (usize, Item) = .enumerate`

**Args**
- `source` — Iterator to own.

**Yields** — `(index, item)` in source order. Each new adapter starts at zero.

### `zip`

Combine corresponding items until either iterator ends.

`gen zip<A, B, I: Iterator<A>, J: Iterator<B>>(@left: I, @right: J) -> (A, B) = .zip`

**Args**
- `left` — First iterator to own.
- `right` — Second iterator to own.

**Yields** — Pairs in input order. Each request advances `left` first.
If `right` ends first, the adapter consumes and drops one unmatched left
item. Dropping the adapter releases both iterators.

See [Process two channels together](../slice/README.md#process-two-channels-together)
for an example with two writable cursors over interleaved samples.

**Example — pair labels with readings**

```some-lang
import /fmt as fmt;
import /iter;

fn main() -> void {
    let names = ["A", "B"];
    let values = [3, 7, 9];
    let @pairs = items(&names[..]).zip(items(&values[..])).enumerate();
    for (entry in &mut pairs) {
        let (i, pair) = entry;
        let (name, value) = pair;
        @(fmt::println) { "{} {} {}", i, *name, *value };
    }
}
```

```output
0 A 3
1 B 7
```

## Early exit

Each operation takes ownership of its iterator. It drops the remaining
state when it returns.

### `find`

Take the first matching item.

`fn find<I: Iterator<Item = _>>(@source: I, @test: fn(&Item) -> bool) -> Option<Item> = .find`

**Args**
- `source` — Iterator to search.
- `test` — Predicate that borrows each candidate.

**Returns** — `Some(item)` by value on the first match or `None` after
exhausting the source.

### `any`

Check whether at least one item passes a test.

`fn any<I: Iterator<Item = _>>(@source: I, @test: fn(Item) -> bool) -> bool = .any`

**Args**
- `source` — Iterator to search.
- `test` — Callback that consumes each tested item.

**Returns** — `true` on the first success. An empty input returns `false`.

### `all`

Check whether every item passes a test.

`fn all<I: Iterator<Item = _>>(@source: I, @test: fn(Item) -> bool) -> bool = .all`

**Args**
- `source` — Iterator to search.
- `test` — Callback that consumes each tested item.

**Returns** — `false` on the first failure. An empty input returns `true`.

**Example — check a batch and find the first negative reading**

```some-lang
import /fmt as fmt;
import /iter;
import /unwrap;

fn main() -> void {
    let xs = [2, -3, 0];
    if (items(&xs[..]).any(|n| *n < 0) && !items(&xs[..]).all(|n| *n >= 0)) {
        let bad = items(&xs[..]).find(|n| **n < 0).unwrap();
        @(fmt::println) { *bad };
    }
}
```

```output
-3
```

## Reduction

### `fold`

Reduce the remaining items from left to right in one call.

`fn fold<I: Iterator<Item = _>, A>(@source: I, @acc: A, @combine: fn(A, Item) -> A) -> A = .fold`

**Method** — `(move source).fold(acc, combine)`.

**Args**
- `source` — The iterator to consume up to its first `None`. Apply `take` first to bound an
  infinite source.
- `acc` — The initial accumulator of type `A`. Its type also determines the result type.
- `combine` — A callable that takes the previous accumulator first and the next item second.
  Its return value replaces the accumulator.

**Returns** — The last accumulator by value, or the original `acc` if the source is empty.
An item of type `Result` reaches `combine` like any other item.

**Example** — Folding `3, 4` from `10` with subtraction computes `(10 - 3) - 4` and returns `3`.

**Example — sum two squares**

```some-lang
import /fmt as fmt;
import /iter;

gen readings(data: &[i64]) -> i64 {
    for (n in data) {
        if (*n >= 0) { yield *n; }
    }
}

fn main() -> void {
    let data = [-1, 3, 4, 8];
    let total = readings(&data[..])
        .take(2)
        .map(|n| n * n)
        .fold(0, |sum, n| sum + n);
    @(fmt::println) { total };
}
```

```output
25
```

The generator skips `-1`. The callback squares 3 and 4.
The `take` adapter never requests 8.

### `count`

Consume the iterator and count its items.

`fn count<I: Iterator<Item = _>>(@source: I) -> usize = .count`

**Args**
- `source` — Finite iterator to consume.

**Returns** — The number of remaining items. An empty iterator returns zero.

### `collect`

Move the remaining items into a new array.

`fn collect<I: Iterator<Item = _>>(@source: I) -> Array<Item> = .collect`

**Args**
- `source` — Finite iterator whose items can remain live across calls to `next`.

**Returns** — An array in source order, empty if the source is exhausted.
The array owns its elements. References still borrow their original data.

**Lifetime** — Shared references into a shared input can survive the
next request. Keep the input alive and unchanged while using the array.
A generator that lends its own reusable storage or reborrows exclusive
access cannot advance while that loan remains live. Map each such item
to an independent value before collecting.

**Example — keep borrowed fields and count lines**

```some-lang
import /fmt as fmt;
import /iter;
import /string as s;

fn main() -> void {
    let fields = s::split("a,,b", ",").filter(|f| len(*f) != 0).collect();
    let second = fields[1];
    let count = s::lines("a\nb\n").count();
    @(fmt::println) { "{} {}", second, count };
}
```

```output
b 2
```

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Closures, generators and iterators](../../skills/some-lang/references/05-iteration.md)
