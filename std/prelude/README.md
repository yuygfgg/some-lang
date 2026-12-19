# The prelude and `/clone`

Every module can use `Option`, `Result`, `Array`, `Box`, `next` and the other
[built-in declarations](builtins/README.md). The standard library also
provides `copy`, `clone`, `Clone` and the [operator interfaces](ops.md) without
an import. Use `import /clone as copying;` or `import /ops as ops;` when a
local declaration hides a prelude name.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Built-ins](builtins/README.md) | [Collections](builtins/README.md#arrays-and-boxes) · [Iterators](builtins/README.md#iteration) · [Matrices](builtins/README.md#matrix-ownership) · [Tasks](builtins/README.md#tasks-and-cancellation) |
| [Copy and clone](#copy-and-clone) | [`copy`](#copy) · [`Clone`](#clone-interface) · [`clone`](#clone) |
| [Operators](ops.md) | [Arithmetic](ops.md#arithmetic) · [Comparison](ops.md#comparison) · [Ordering](ops.md#ordering-and-equality) |

[Clone an array](#clone) · [Standard library](../README.md) · [Ownership and borrowing](../../skills/some-lang/references/02-ownership.md)

## Copy and clone

### `copy`

Create an owned value from a view.

`owned interface<View -> Owned> fn copy(value: View) -> Owned = .copy;`

**Method** — `view.copy()`.

**Args**
- `value` — Source view. For a slice `&[T]`, each element must implement
  [`Clone`](#clone-interface).

**Returns** — The owner type associated with the view. A slice produces a
new `Array<T>` in source order. An empty slice gives an empty array.

**Implementations** — The slice implementation copies `Copy` elements
directly and calls `clone` for other elements. The new array owns its
storage. An element that holds a shared reference still borrows the
original target. Calling `clone(&view)` on a shared slice copies the view
and preserves its borrow. [`/bytes`](../bytes/README.md#copy) also exports
`copy`.

**Example — keep elements after their source goes out of scope**

```some-lang
import /fmt as fmt;

fn duplicate<T: Clone>(items: &[T]) -> Array<T> { items.copy() }

fn main() -> void {
    let source = [boxed(2), boxed(7)];
    let saved = duplicate(&source[1..]);
    drop source;
    @(fmt::println) { *saved[0] };
}
```

```output
7
```

### `Clone` interface

Use `T: Clone` when a generic caller needs a second value while keeping the original. The
bound requires the `clone` operation. A clone can share the original storage.

`interface Clone = clone`

### `clone`

Construct another `T` using the implementation for its type.

`owned interface<T> fn clone(value: &T) -> T = .clone`

**Method** — `value.clone()`.

**Args**
- `value` — Borrow the original. For a container, each clonable element supplies its own
  copying policy.

**Returns** — A second `T`. The implementation determines which storage is shared.

**Implementations** — A `Copy` value has a default implementation. For a custom
type, implement `clone` in the package that defines the type.

| Value | Result of cloning |
| --- | --- |
| `T: Copy` | An ordinary copy. A copied shared reference still borrows its original target |
| `Array<T>` or `Box<T>` | A new allocation with cloned contents |
| `Option<T>` or `Result<T, E>` | The same variant with its active payload cloned |
| `Shared<T>` | Another handle to the same allocation |

**Example — modify a copy without changing the original**

```some-lang
import /fmt as fmt;
import /clone as copying;

fn main() -> void {
    let original: Array<i64> = [3, 5];
    let @copy = copying::clone(&original);
    copy[0] = 9;
    @(fmt::println) { "{} {}", original[0], copy[0] };
}
```

```output
3 9
```

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Ownership and borrowing](../../skills/some-lang/references/02-ownership.md)
