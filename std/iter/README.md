# Iterator adapters with `/iter`

Use `import /iter;` for these adapters. All three take ownership of the
source. To keep the cursor, call [`next(&mut source)`](../prelude/builtins/README.md#next).
Wrap an array or range in a generator to supply iterator items.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Lazy adapters](#lazy-adapters) | [`map`](#map) · [`take`](#take) |
| [Reduction](#reduction) | [`fold`](#fold) |

[Combine all three adapters](#fold) · [Standard library](../README.md) · [Closures, generators and iterators](../../skills/some-lang/references/05-iteration.md)

## Lazy adapters

Creating either adapter stores the inputs in a generator frame. The first request for an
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
    print_i64(total);
    print("\n");
}
```

```output
25
```

The generator skips `-1`. The callback squares 3 and 4.
The `take` adapter never requests 8.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Closures, generators and iterators](../../skills/some-lang/references/05-iteration.md)
