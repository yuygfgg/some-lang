# Hash maps and sets with `/collections`

Use `import /collections;` to associate keys with values or track distinct
members. To also use [`/iter`](../iter/README.md), give one module an alias.
Both modules export `map`, and both provide a `take` selector.

## Quick lookup

| Task | Reference |
| --- | --- |
| [Choose a key](#keys) | [`Key`](#key-interface) · [`hash`](#hash) · [`key_eq`](#key_eq) |
| [Query a key](#queries) | [`Lookup`](#lookup-interface) · [`key_matches`](#key_matches) |
| [Create a map](#maps) | [`Map`](#map-struct) · [`map`](#map) · [`map_from`](#map_from) · [`map_len`](#map_len) · [`map_is_empty`](#map_is_empty) |
| [Search a map](#search-a-map) | [`map_contains`](#map_contains) · [`map_get`](#map_get) · [`map_get_mut`](#map_get_mut) |
| [Change a map](#change-a-map) | [`map_insert`](#map_insert) · [`map_remove`](#map_remove) · [`map_remove_entry`](#map_remove_entry) · [`map_clear`](#map_clear) |
| [Traverse a map](#traverse-a-map) | [`map_iter`](#map_iter) · [`map_keys`](#map_keys) · [`map_values`](#map_values) · [`map_values_mut`](#map_values_mut) · [`map_into_iter`](#map_into_iter) |
| [Create a set](#sets) | [`Set`](#set-struct) · [`set`](#set) · [`set_from`](#set_from) · [`set_len`](#set_len) · [`set_is_empty`](#set_is_empty) |
| [Use a set](#use-a-set) | [`set_contains`](#set_contains) · [`set_insert`](#set_insert) · [`set_remove`](#set_remove) · [`set_take`](#set_take) · [`set_clear`](#set_clear) |
| [Traverse a set](#traverse-a-set) | [`set_iter`](#set_iter) · [`set_into_iter`](#set_into_iter) |

[Collections](README.md) · [Ownership](../../skills/some-lang/references/02-ownership.md) · [Interfaces](../../skills/some-lang/references/06-interfaces.md) · [Iteration](../../skills/some-lang/references/05-iteration.md)

## Keys

### `Key` interface

Supply hashing and equality for a stored key.

`interface Key = hash + key_eq`

The module supports `bool`, `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`,
`u64`, `usize`, `&[u8]`, `Array<u8>` and [`String`](../string/README.md).
Byte sequences compare by content, including zero bytes. String keys use
the stored UTF-8 bytes. Comparison is case-sensitive. A slice key borrows
its input. For a reusable input buffer, store owned keys and use
[byte slices for queries](#queries).

Keep hashing and equality stable while the collection owns a key. This
rule also applies when the key borrows data elsewhere. The collection
can miss a key if the data that determines equality changes.

### `hash`

Compute a hash code for a key.

`owned interface<K> fn hash(key: &K) -> u64`

**Args**
- `key` — Shared reference to a key.

**Returns** — A 64-bit code. Equal keys must produce equal codes.
Different keys may have the same code. Do not rely on a particular code
across library releases.

### `key_eq`

Test whether two keys represent the same entry.

`owned interface<K> fn key_eq(a: &K, b: &K) -> bool`

**Args**
- `a` — First key.
- `b` — Second key of the same type.

**Returns** — `true` for equal keys. The comparison must be reflexive,
symmetric and transitive.

**Example — identify devices by number and keep the first label**

```some-lang
import /fmt as fmt;
import /collections as c;
import /unwrap;

struct Device { number: u64; label: i64; }
struct Number { id: u64; }

impl c::hash(key: &Device) { (*key).number }
impl c::key_eq(a: &Device, b: &Device) { (*a).number == (*b).number }
impl c::hash(q: &Number) { (*q).id }
impl c::key_matches(q: Number, stored: &Device) { q.id == (*stored).number }

fn main() -> void {
    let @m = c::map::<Device, i64>();
    let first = Device { number: 5, label: 12 };
    let second = Device { number: 5, label: 91 };
    let _ = m.c::insert(first, 3);
    let old = m.c::insert(second, 8).unwrap();
    let (stored, latest) = m.c::remove_entry(Number { id: 5 }).unwrap();
    @(fmt::println) { "{} {} {}", stored.label, old, latest };
}
```

```output
12 3 8
```

## Queries

### `Lookup` interface

Use a copyable query to find a stored key of type `K`.

`interface Lookup<K> = Copy + hash + key_matches<K>`

Every key accepts a shared reference `&K` as a query. Copyable keys also
accept `K` by value. For example, `m.get(3)` searches an `i64` map. A
numeric literal in a query defaults to `i64`. Use `m.get(3 as usize)`
for a `usize` key. Both `Array<u8>` and `String` accept a byte slice as
a query, so a lookup can use a literal without allocating a key.

### `key_matches`

Compare a query with a stored key.

`owned interface<Q, K> fn key_matches(query: Q, stored: &K) -> bool`

**Args**
- `query` — Copyable search value.
- `stored` — Shared reference to a key in the collection.

**Returns** — `true` if `query` identifies `stored`. A matching query
must have the same [hash](#hash) as the stored key. A query must match
at most one class of equal keys.

**Example — own a string key and query it with a byte slice**

```some-lang
import /fmt as fmt;
import /collections;
import /string as str;
import /unwrap;

fn main() -> void {
    let @m = map::<str::String, i64>();
    let key = str::from("north").unwrap();
    let _ = m.insert(move key, 5);
    *m.get_mut("north").unwrap() += 1;
    @(fmt::println) { m.remove("north").unwrap() };
}
```

```output
6
```

**Example — borrow a key until the map leaves scope**

```some-lang
import /fmt as fmt;
import /collections;
import /unwrap;

fn main() -> void {
    let @data: Array<u8> = [97, 98, 99];
    {
        let @counts = map::<&[u8], i64>();
        let _ = counts.insert(&data[..], 3);
        @(fmt::println) { *counts.get("abc").unwrap() };
    }
    data[0] = 100;
    @(fmt::println) { &data[..] };
}
```

```output
3
dbc
```

## Maps

### `Map` struct

Own one value for each distinct key.

`struct Map<K, V>`

**Fields** — Private. The map stores entries in a dense array and keeps a
separate index of entry positions. A lookup probes consecutive slots
until the key matches or an empty slot ends the search. The index
doubles when an insertion would fill more than three quarters of its
slots. Deletion closes the gap in the probe sequence.

**Cost** — With well-distributed hashes, lookup and deletion take expected
constant time. Insertion takes amortized expected constant time. Include
the cost of hashing the key and comparing candidates. Many collisions can
make an operation take linear time. The hash function has no random seed.

**Ownership** — The map takes its keys and values by value. Neither type
needs to implement `Copy` or `Clone`. Each stored reference keeps its
lender borrowed. End live entry borrows before changing the map. Removing
an entry can move another entry and change iteration order.

When the checker cannot distinguish individual entries, it can keep
a lender borrowed until the map goes out of scope, even after the caller
removes the corresponding entry and drops the returned reference.

### `map`

Create an empty hash map.

`fn map<K: Key, V>() -> Map<K, V>`

**Returns** — An empty map with space in its index for six entries before
the first growth. Specify the types at the call site or on the binding.

### `map_from`

Build a map from an array of key and value pairs.

`fn map_from<K: Key, V>(items: Array<(K, V)>) -> Map<K, V>`

**Args**
- `items` — Owned pairs in insertion order. Move a named array.

**Returns** — A map with the first key and last value from each group
of equal keys. The map drops superseded values and duplicate keys.
An empty array creates an empty map.

### `map_len`

Count the entries.

`fn map_len<K, V>(m: &Map<K, V>) -> usize = .len`

**Args**
- `m` — Map to inspect.

**Returns** — Number of distinct keys.

### `map_is_empty`

Test whether a map contains no entries.

`fn map_is_empty<K, V>(m: &Map<K, V>) -> bool = .is_empty`

**Args**
- `m` — Map to inspect.

**Returns** — `true` when the entry count is zero.

## Search a map

### `map_contains`

Test whether a key has a value.

`fn map_contains<K, V, Q: Lookup<K>>(m: &Map<K, V>, query: Q) -> bool = .contains`

**Args**
- `m` — Map to search.
- `query` — [Search value](#queries) for the stored key.

**Returns** — `true` if the map has a matching entry.

### `map_get`

Borrow a value for reading.

`fn map_get<K, V, Q: Lookup<K>>(m: &Map<K, V>, query: Q) -> Option<&V> = .get`

**Args**
- `m` — Map that owns the value.
- `query` — [Search value](#queries) for the stored key.

**Returns** — `Some` with a shared reference to the value, or `None` if
the key is absent. The result borrows the map.

### `map_get_mut`

Borrow a value for modification.

`fn map_get_mut<K, V, Q: Lookup<K>>(m: &mut Map<K, V>, query: Q) -> Option<&mut V> = .get_mut`

**Args**
- `m` — Map that owns the value. Supply exclusive access.
- `query` — [Search value](#queries) for the stored key.

**Returns** — `Some` with an exclusive reference to the value, or `None`
if the key is absent. The key remains read-only.

## Change a map

### `map_insert`

Add a key and value or replace the value of an equal key.

`fn map_insert<K: Key, V>(m: &mut Map<K, V>, key: K, value: V) -> Option<V> = .insert`

**Args**
- `m` — Map to update.
- `key` — Incoming key. Move a named noncopyable key.
- `value` — Incoming value. Move a named noncopyable value.

**Returns** — `None` for a new entry. On replacement, the map returns
`Some` with the previous value and drops the incoming key. The original
stored key stays in the map. Discarding the result drops the old value.

### `map_remove`

Remove a matching entry and retrieve its value.

`fn map_remove<K, V, Q: Lookup<K>>(m: &mut Map<K, V>, query: Q) -> Option<V> = .remove`

**Args**
- `m` — Map to update.
- `query` — [Search value](#queries) for the stored key.

**Returns** — `Some` with the owned value, or `None` for an absent key.
The operation drops the stored key.

### `map_remove_entry`

Retrieve both parts of a matching entry.

`fn map_remove_entry<K, V, Q: Lookup<K>>(m: &mut Map<K, V>, query: Q) -> Option<(K, V)> = .remove_entry`

**Args**
- `m` — Map to update.
- `query` — [Search value](#queries) for the stored key.

**Returns** — `Some((stored_key, value))` with both owners, or `None` for
an absent key.

### `map_clear`

Remove all entries.

`fn map_clear<K: Key, V>(m: &mut Map<K, V>) -> void = .clear`

**Args**
- `m` — Map to empty.

**Effect** — Drops every stored key and value. The map releases the old
arrays and starts with the initial index size.

**Example — update a boxed value and transfer ownership to the caller**

```some-lang
import /fmt as fmt;
import /collections;
import /unwrap;

fn main() -> void {
    let @m = map::<i64, Box<i64>>();
    let key: i64 = 7;
    let _ = m.insert(key, boxed(3));
    { let p = m.get_mut(&key).unwrap(); **p += 4; }
    let updated = **m.get(&key).unwrap();
    let previous = m.insert(key, boxed(10)).unwrap();
    let removed = m.remove(&key).unwrap();
    if (m.contains(&key) || !m.is_empty()) { abort(); }
    @(fmt::println) { "{} {} {}", updated, unbox(move previous), unbox(move removed) };
}
```

```output
7 7 10
```

## Traverse a map

A borrowed iterator keeps the map borrowed while the iterator is live.
A retained item can extend this borrow. End the iterator and all its
items before mutating the map. Each complete traversal visits every
entry once. No ordering guarantee applies.

### `map_iter`

Borrow each key and value together.

`gen map_iter<K, V>(m: &Map<K, V>) -> (&K, &V) = .iter`

**Args**
- `m` — Map to traverse.

**Returns** — A generator that yields a pair of shared references per entry.

### `map_keys`

Borrow the stored keys.

`gen map_keys<K, V>(m: &Map<K, V>) -> &K = .keys`

**Args**
- `m` — Map to traverse.

**Returns** — A generator that yields one shared reference per key.

### `map_values`

Borrow the stored values.

`gen map_values<K, V>(m: &Map<K, V>) -> &V = .values`

**Args**
- `m` — Map to traverse.

**Returns** — A generator that yields one shared reference per value.

### `map_values_mut`

Borrow one value at a time for modification.

`gen map_values_mut<K, V>(m: &mut Map<K, V>) -> &mut V = .values_mut`

**Args**
- `m` — Map to traverse. Supply exclusive access.

**Returns** — A generator that yields an exclusive reference to each value.
End each item borrow before calling `next` again or dropping the generator.

**Example — load duplicate keys and update the surviving values**

```some-lang
import /fmt as fmt;
import /collections;
import /unwrap;

fn main() -> void {
    let @m = map_from([(1, 5), (2, 6), (1, 7)]);
    {
        let @values = m.values_mut();
        for (v in &mut values) { *v += 1; }
    }
    @(fmt::println) { "{} {}", *m.get(1).unwrap(), *m.get(2).unwrap() };
}
```

```output
8 7
```

### `map_into_iter`

Consume a map and take ownership of its entries.

`gen map_into_iter<K, V>(m: Map<K, V>) -> (K, V) = .into_iter`

**Args**
- `m` — Map to move into the generator.

**Returns** — A generator that yields an owned key and value for each
entry. Dropping the generator releases all entries still in the frame.

**Example — compute a sum, then consume the map**

```some-lang
import /fmt as fmt;
import /collections;

fn main() -> void {
    let @m = map::<i64, i64>();
    let _ = m.insert(2, 5);
    let _ = m.insert(3, 7);
    let @total: i64 = 0;
    {
        let @entries = m.iter();
        for ((k, v) in &mut entries) { total += *k * *v; }
    }
    let weighted_sum = total;
    let @owned = (move m).into_iter();
    for ((k, v) in &mut owned) { total -= k * v; }
    @(fmt::println) { "{} {}", weighted_sum, total };
}
```

```output
31 0
```

## Sets

### `Set` struct

Own at most one representative of each distinct key.

`struct Set<T>`

**Fields** — Private. A set stores the keys of a `Map<T, void>`. The
same hashing, cost, borrowing and iteration rules apply.

### `set`

Create an empty hash set.

`fn set<T: Key>() -> Set<T>`

**Returns** — A set with no members.

### `set_from`

Build a set from an array of members.

`fn set_from<T: Key>(members: Array<T>) -> Set<T>`

**Args**
- `members` — Owned members in insertion order. Move a named array.

**Returns** — A set that keeps the first occurrence of each distinct
member and drops duplicates. An empty array creates an empty set.

### `set_len`

Count the members.

`fn set_len<T>(s: &Set<T>) -> usize = .len`

**Args**
- `s` — Set to inspect.

**Returns** — Number of distinct members.

### `set_is_empty`

Test whether a set has no members.

`fn set_is_empty<T>(s: &Set<T>) -> bool = .is_empty`

**Args**
- `s` — Set to inspect.

**Returns** — `true` when the member count is zero.

## Use a set

### `set_contains`

Test for membership.

`fn set_contains<T, Q: Lookup<T>>(s: &Set<T>, query: Q) -> bool = .contains`

**Args**
- `s` — Set to search.
- `query` — [Search value](#queries) for the stored key.

**Returns** — `true` if the set contains an equal member.

### `set_insert`

Add one member.

`fn set_insert<T: Key>(s: &mut Set<T>, key: T) -> bool = .insert`

**Args**
- `s` — Set to update.
- `key` — Member to insert. Move a named noncopyable key.

**Returns** — `true` for a new member. If the set already has an equal
member, the operation drops the incoming key and returns `false`.

### `set_remove`

Remove a matching member.

`fn set_remove<T, Q: Lookup<T>>(s: &mut Set<T>, query: Q) -> bool = .remove`

**Args**
- `s` — Set to update.
- `query` — [Search value](#queries) for the stored key.

**Returns** — `true` if the set removed and dropped a matching member.
An absent key returns `false`.

### `set_take`

Remove and return the stored member.

`fn set_take<T, Q: Lookup<T>>(s: &mut Set<T>, query: Q) -> Option<T> = .take`

**Args**
- `s` — Set to update.
- `query` — [Search value](#queries) for the stored key.

**Returns** — `Some` with the owned member, or `None` for an absent key.

### `set_clear`

Remove all members.

`fn set_clear<T: Key>(s: &mut Set<T>) -> void = .clear`

**Args**
- `s` — Set to empty.

**Effect** — Drops every member and resets the index to its initial size.

## Traverse a set

### `set_iter`

Borrow the members of a set.

`gen set_iter<T>(s: &Set<T>) -> &T = .iter`

**Args**
- `s` — Set to traverse.

**Returns** — A generator that yields one shared reference per member.

### `set_into_iter`

Consume a set and take ownership of its members.

`gen set_into_iter<T>(s: Set<T>) -> T = .into_iter`

**Args**
- `s` — Set to move into the generator.

**Returns** — A generator that yields each owned member. Dropping the
generator releases all remaining members.

**Example — count distinct IDs and retrieve one member**

```some-lang
import /fmt as fmt;
import /collections;
import /unwrap;

fn main() -> void {
    let @s = set_from([5, 8, 5]);
    let _ = s.insert(9);
    let count = s.len();
    let key: i64 = 8;
    let removed = s.take(&key).unwrap();
    let @sum: i64 = 0;
    let @items = (move s).into_iter();
    for (id in &mut items) { sum += id; }
    @(fmt::println) { "{} {} {}", count, removed, sum };
}
```

```output
3 8 14
```
