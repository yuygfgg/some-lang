# Value replacement with `/mem`

Use `import /mem as mem;` to transfer a value out of an initialized
location and leave a new value there. Both operations work on fields
of a complete record with a destructor.

## Quick lookup

| Task | Reference |
| --- | --- |
| Supply a replacement | [`replace`](#replace) |
| Leave an empty option | [`take`](#take) |

[Ownership and borrowing](../../skills/some-lang/references/02-ownership.md#29-replacing-the-value-an-exclusive-reference-points-to) · [Option methods](../unwrap/README.md#option-methods) · [Shared storage](../prelude/builtins/README.md)

## `replace`

Store a new value and return the previous value.

`fn replace<T>(slot: &mut T, incoming: T) -> T`

**Args**
- `slot` — Exclusive access to an initialized value.
- `incoming` — New value of the same type. Use `move` for a named
  noncopyable value.

**Returns** — The previous value, including its borrows and cleanup
obligations. The location now owns `incoming`. The operation runs
neither value's destructor. Discarding the result can run its destructor.

**Failure** — The checker rejects a conflicting borrow, a move that
would invalidate a live reference, or replacement of the active
destructor receiver. The caller evaluates both arguments before the
first move. If evaluation of `incoming` returns early with `?`, the
slot keeps its value.

**Example — retrieve a field before its owner runs cleanup**

```some-lang
import /fmt as fmt;
import /mem as mem;

struct Entry { value: Box<i64>; }
drop(entry: &mut Entry) {
    @(fmt::println) { *(*entry).value };
}

fn main() -> void {
    let @entry = Entry { value: boxed(4) };
    let next = boxed(9);
    let old = mem::replace(&mut entry.value, move next);
    @(fmt::println) { unbox(move old) };
    drop entry;
}
```

```output
4
9
```

## `take`

Replace an option with `Option::None` and return the previous option.

`fn take<T>(slot: &mut Option<T>) -> Option<T> = .take`

**Method** — With `import /mem;`, use `slot.take()`. If you also import
[`/iter`](../iter/README.md#take), use `import /mem as mem;` and
`mem::take(&mut slot)` to select this operation.

**Args**
- `slot` — Exclusive access to an initialized option.

**Returns** — `Option::Some(value)` transfers the previous payload to
the caller. An empty option returns `Option::None`. The same move and
borrow checks apply as for [`replace`](#replace).

**Example — publish a claim when a guard leaves scope**

```some-lang
import /fmt as fmt;
import /mem;
import /unwrap;

struct Guard<T> { held: Option<Claim<T>>; }

drop<T>(guard: &mut Guard<T>) {
    match ((*guard).held.take()) {
        Option::Some(claim) => publish(move claim),
        Option::None => {},
    }
}

fn main() -> void {
    let store = shared(7);
    {
        let guard = Guard { held: try_claim(&store) };
    }
    let @reader = try_claim(&store).unwrap();
    @(fmt::println) { *claim_mut(&mut reader) };
    publish(move reader);
}
```

```output
7
```
