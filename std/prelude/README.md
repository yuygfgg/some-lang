# The prelude and `/clone`

Every module can use `Option`, `Result`, `Array`, `Box`, `next` and the other
[built-in declarations](builtins/README.md). The standard library also
provides `copy`, `clone`, `Clone`, `print` and `print_i64` without an import.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Built-ins](builtins/README.md) | [Collections](builtins/README.md#arrays-and-boxes) · [Iterators](builtins/README.md#iteration) · [Matrices](builtins/README.md#matrix-ownership) · [Tasks](builtins/README.md#tasks-and-cancellation) |
| [Copy and clone](#copy-and-clone) | [`copy`](#copy) · [`Clone`](#clone-interface) · [`clone`](#clone) |
| [Standard output](#standard-output) | [`print`](#print) · [`print_i64`](#print_i64) |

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
fn duplicate<T: Clone>(items: &[T]) -> Array<T> { items.copy() }

fn main() -> void {
    let source = [boxed(2), boxed(7)];
    let saved = duplicate(&source[1..]);
    drop source;
    print_i64(*saved[0]);
    print("\n");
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
import /clone as copying;

fn main() -> void {
    let original: Array<i64> = [3, 5];
    let @copy = copying::clone(&original);
    copy[0] = 9;
    print_i64(original[0]);
    print(" ");
    print_i64(copy[0]);
    print("\n");
}
```

```output
3 9
```

Use an alias for `/clone` if a local name hides `clone`.

## Standard output

### `print`

Write a byte slice to standard output in order.

`fn print(text: &[u8]) -> void`

**Args**
- `text` — All bytes to write, including embedded zeros. Include `"\n"` explicitly for a
  line ending.

**Effect** — Waits until the write completes. An empty slice produces no output.

**Failure** — A write error or a write that makes no progress aborts the program.

### `print_i64`

Write a signed integer in base ten.

`fn print_i64(value: i64) -> void`

**Args**
- `value` — The value to print, including the minimum `i64`.

**Effect** — Writes digits and a leading minus sign for negative values. Adds no padding,
separator or newline.

**Failure** — Aborts on a failed output operation. Use
[`try_println`](../fmt/README.md#try_println) for a recoverable line write.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Ownership and borrowing](../../skills/some-lang/references/02-ownership.md)
