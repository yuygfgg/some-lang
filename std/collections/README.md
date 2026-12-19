# Collections with `/collections`

Use `import /collections;` to store values by key, keep distinct members,
add items at both ends of a queue or process items by priority. Keep a
built-in [`Array<T>`](../prelude/builtins/README.md#arrays-and-boxes) when
you need contiguous storage, indexed access and a slice of the items.

## Quick lookup

| Task | Type and constructors | Common operations |
| --- | --- | --- |
| Look up a value by key | [`Map<K, V>`](maps.md#map-struct) · [`map`](maps.md#map) · [`map_from`](maps.md#map_from) | [`insert`](maps.md#map_insert) · [`get`](maps.md#map_get) · [`get_mut`](maps.md#map_get_mut) · [`remove`](maps.md#map_remove) |
| Keep each member once | [`Set<T>`](maps.md#set-struct) · [`set`](maps.md#set) · [`set_from`](maps.md#set_from) | [`insert`](maps.md#set_insert) · [`contains`](maps.md#set_contains) · [`take`](maps.md#set_take) |
| Add and remove at either end | [`Deque<T>`](queues.md#deque-struct) · [`deque`](queues.md#deque) · [`deque_from`](queues.md#deque_from) | [`push_back`](queues.md#deque_push_back) · [`pop_front`](queues.md#deque_pop_front) · [`get`](queues.md#deque_get) |
| Remove the highest-priority item | [`BinaryHeap<T>`](queues.md#binaryheap-struct) · [`heap`](queues.md#heap) · [`heap_from`](queues.md#heap_from) | [`push`](queues.md#heap_push) · [`peek`](queues.md#heap_peek) · [`pop`](queues.md#heap_pop) |
| Define a key or a borrowed query | [`Key`](maps.md#key-interface) · [`Lookup<K>`](maps.md#lookup-interface) | [`hash`](maps.md#hash) · [`key_eq`](maps.md#key_eq) · [`key_matches`](maps.md#key_matches) |

[Arrays and slices](../../skills/some-lang/references/03-collections.md) · [Iteration](../../skills/some-lang/references/05-iteration.md) · [Sorting and search](../algorithm/README.md) · [Standard library](../README.md)

## Choose the order and cost

- A hash map or set provides expected constant-time lookup with well-distributed
  hashes. A collision chain can require a linear scan. Traversal order can
  change after removal. For a text key, store a [`String`](../string/README.md)
  and [query with a byte slice](maps.md#queries) to avoid copying the query.
- A deque adds items in amortized constant time and removes them in constant
  time. Pair `push_back` with `pop_front` for first-in, first-out processing.
- A binary heap compares items with the function supplied at construction.
  `peek` takes constant time. `push` and `pop` take logarithmic time, apart
  from storage growth. Use [consuming iteration](queues.md#heap_into_iter)
  for priority order. A [borrowed iterator](queues.md#heap_iter) visits the
  heap's storage order.

Use `.iter()` to lend items. Use `(move items).into_iter()` to transfer
ownership. End a borrowed iterator and its yielded references before
changing the collection. If you also import [`/iter`](../iter/README.md),
use `import /iter as it;` to distinguish the two `map` functions.

**Example — queue the first occurrence of each item**

```some-lang
import /fmt as fmt;
import /collections;
import /unwrap;

fn main() -> void {
    let @seen = set::<i64>();
    let @pending = deque::<i64>();
    for (item in [4, 2, 4, 9, 2]) {
        if (seen.insert(item)) { pending.push_back(item); }
    }
    while (!pending.is_empty()) {
        @(fmt::println) { pending.pop_front().unwrap() };
    }
}
```

```output
4
2
9
```

## Share a collection between tasks

Keep related reads and writes under one [`Mutex`](../sync/README.md#mutex-struct)
guard. In this example, the guard covers both the lookup and the insertion.
A second task cannot insert the same key between those operations. Each call
to `record` releases its guard before the parent waits for the child.

**Example — count two readings with the same key**

```some-lang
import /fmt as fmt;
import /collections;
import /sync;
import /unwrap;

fn record(counts: &Mutex<Map<i64, i64>>, key: i64) -> void {
    let @guard = counts.lock();
    let table = guard.value();
    match ((*table).get_mut(key)) {
        Option::Some(n) => { *n += 1; },
        Option::None => { let _ = (*table).insert(key, 1); },
    }
}

fn main() -> void {
    let counts = mutex(map::<i64, i64>());
    let child = spawn(|| with (peer = counts.clone()) record(&peer, 7));
    record(&counts, 7);
    join(move child);
    let @guard = counts.lock();
    @(fmt::println) { *(*guard.value()).get(7).unwrap() };
}
```

```output
2
```
