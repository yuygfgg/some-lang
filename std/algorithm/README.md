# Slice algorithms with `/algorithm`

Use `import /algorithm as alg;` to rearrange a slice, locate a key or
borrow an extremum. A comparison callback receives two shared references.
Return `true` only when the first item precedes the second. Use a consistent
strict weak ordering throughout an operation.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Rearrange a slice](#rearrange-a-slice) | [`swap`](#swap) · [`reverse`](#reverse) · [`sort_by`](#sort_by) · [`stable_sort_by`](#stable_sort_by) |
| [Search](#search) | [`binary_search_by`](#binary_search_by) · [`min_by`](#min_by) · [`max_by`](#max_by) |

[Generics and interfaces](../../skills/some-lang/references/06-interfaces.md) · [Iterators](../iter/README.md) · [Byte ordering](../bytes/README.md#compare)

## Rearrange a slice

The `swap` interface supports copyable elements and moves independent
owners such as `Box<i64>` between disjoint slots. For a generic wrapper,
use the bound `T: alg::swap`. The checker must be able to track each
element's loans and cleanup obligations across both assignments. It can
reject dynamic exchanges of elements that hold outstanding task handles
or contain borrowed values inside noncopyable owners. A comparison that
dereferences a dynamically indexed reference can also fail checking when
the possible references point to different storage locations.

### `swap`

Exchange two elements in place.

`owned interface<T> fn swap(data: &mut [T], i: usize, j: usize) -> void`

**Args**
- `data` — Writable slice of elements to rearrange.
- `i` — First zero-based index.
- `j` — Second zero-based index.

**Effect** — The elements trade positions. Equal indices leave the slice unchanged.

**Failure** — An out-of-bounds index terminates the program.

### `reverse`

Reverse the order of a slice in place.

`fn reverse<T: swap>(data: &mut [T]) -> void`

**Args**
- `data` — Writable slice of elements to rearrange.

**Effect** — The function exchanges successive pairs from the ends inward.
An empty or one-element slice stays unchanged.

**Example — move the first item to the end, then reverse**

```some-lang
import /fmt as fmt;
import /algorithm as alg;

fn main() -> void {
    let @xs = [1, 2, 3, 4];
    alg::swap(&mut xs[..], 0, 3);
    alg::reverse(&mut xs[..]);
    for (x in &xs[..]) { @(fmt::println) { *x }; }
}
```

```output
1
3
2
4
```

### `sort_by`

Sort a slice in place with ipnsort.

`fn sort_by<T: swap>(data: &mut [T], @less: fn(&T, &T) -> bool) -> void`

**Args**
- `data` — Writable slice of elements to rearrange.
- `less` — Strict ordering for the elements.

**Effect** — Orders the elements in place. Equivalent elements can change
their relative order. The function keeps the same comparator and its
captures throughout the sort.

An ordered or strictly descending slice takes one linear scan.
For other inputs, [ipnsort](https://github.com/Voultapher/sort-research-rs/blob/main/writeup/ipnsort_introduction/text.md)
selects a pivot from three samples. For partitions of at least 64 elements,
it selects each sample recursively. When a pivot equals the lower bound of
its partition, the next partition step skips the entire group of equal keys.

Copyable elements use a forward Lomuto partition. Other elements use
a two-way Hoare partition to limit moves. Insertion sort handles
partitions of at most 32 copyable elements or 16 other elements.
Heapsort handles larger partitions at a depth of `2 * floor(log₂(n))`.
The worst case uses `O(n log n)` comparisons and `O(log n)` stack space.

**Example — sort descending with repeated keys**

```some-lang
import /fmt as fmt;
import /algorithm as alg;

fn main() -> void {
    let @values = [2, 7, 2, 5];
    alg::sort_by(&mut values[..], |x, y| *x > *y);
    for (x in &values[..]) { @(fmt::println) { *x }; }
}
```

```output
7
5
2
2
```

### `stable_sort_by`

Sort a slice with [Powersort](https://www.wild-inter.net/publications/munro-wild-2018)
and preserve the input order of equivalent elements.

`fn stable_sort_by<T: swap>(data: &mut [T], less: fn(&T, &T) -> bool) -> void`

**Args**
- `data` — Writable slice of elements to rearrange.
- `less` — Strict ordering for the elements. Two elements are equivalent
  when neither precedes the other.

**Effect** — The function finds ordered runs and reverses strictly
descending runs. It uses the positions of adjacent runs to choose the
merge order. The left run supplies the next element when the keys are
equivalent. The same comparator keeps its captures across all merges.

An ordered or strictly descending slice needs one scan and no allocation.
Other inputs use a reusable array of `n` destination indices. The function
moves the elements within the input slice. The worst case uses
`O(n log n)` comparisons, `O(n)` extra space and `O(log n)` stack space.

**Failure** — If the work array cannot grow to the input length, the
operation fails. The slice can already contain a reversed run.

**Example — preserve the order of records with the same key**

The tens digit is the key. The units digit identifies each record.

```some-lang
import /fmt as fmt;
import /algorithm as alg;

fn main() -> void {
    let @records = [32, 11, 31, 20, 12, 30];
    alg::stable_sort_by(&mut records[..], |a, b| *a / 10 < *b / 10);
    for (record in &records[..]) { @(fmt::println) { *record }; }
}
```

```output
11
12
20
32
31
30
```

## Search

### `binary_search_by`

Find the first equivalent item or the insertion position.

`fn binary_search_by<T>(data: &[T], key: &T, @less: fn(&T, &T) -> bool) -> Result<usize, usize>`

**Args**
- `data` — Slice sorted by `less`. Unsorted input can give an incorrect result.
- `key` — Item to locate.
- `less` — The same strict order that produced the slice.

**Returns** — `Ok(i)` for the first equivalent element, using zero-based indices.
Elements are equivalent when neither precedes the other.

**Errors** — `Err(i)` for a missing key. Inserting the key at `i` preserves
the order. The position can equal the slice length.

**Example — locate the first duplicate**

```some-lang
import /fmt as fmt;
import /algorithm as alg;
import /unwrap;

fn less(x: &i64, y: &i64) -> bool { *x < *y }

fn main() -> void {
    let @xs = [8, 3, 2, 3];
    alg::sort_by(&mut xs[..], less);
    let key = 3;
    let i = alg::binary_search_by(&xs[..], &key, less).unwrap();
    @(fmt::println) { i };
}
```

```output
1
```

### `min_by`

Borrow the first minimum element.

`fn min_by<T>(data: &[T], @less: fn(&T, &T) -> bool) -> Option<&T>`

**Args**
- `data` — Slice in any order.
- `less` — Strict order for comparing items.

**Returns** — `Some(item)` borrowing the first minimum from `data` or `None`
for an empty slice.

### `max_by`

Borrow the first maximum element.

`fn max_by<T>(data: &[T], @less: fn(&T, &T) -> bool) -> Option<&T>`

**Args**
- `data` — Slice in any order.
- `less` — Strict order for comparing items.

**Returns** — `Some(item)` borrowing the first maximum from `data` or `None`
for an empty slice.

**Example — measure a range without sorting**

```some-lang
import /fmt as fmt;
import /algorithm as alg;
import /unwrap;

fn main() -> void {
    let samples = [7, 1, 9];
    let min = alg::min_by(&samples[..], |x, y| *x < *y).unwrap();
    let max = alg::max_by(&samples[..], |x, y| *x < *y).unwrap();
    @(fmt::println) { *max - *min };
}
```

```output
8
```
