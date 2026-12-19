# Task batches and scopes with `/task`

Collect results from a batch of children or wait for a group of children that return
`void`. Import with `import /task as task;`. The [built-in task operations](../prelude/builtins/README.md#tasks-and-cancellation)
are available without an import.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Individual results](../prelude/builtins/README.md#tasks-and-cancellation) | [`Task`](../prelude/builtins/README.md#task-struct) · [`spawn`](../prelude/builtins/README.md#spawn) · [`join`](../prelude/builtins/README.md#join) |
| [Ordered results](#ordered-results) | [`join_all`](#join_all) · [Handle child errors](#handle-child-errors) |
| [Group lifetime](#group-lifetime) | [`scope`](#scope) · [`TaskGroup`](../prelude/builtins/README.md#taskgroup-struct) · [`spawn_in`](../prelude/builtins/README.md#spawn_in) · [Return early](#return-early) |

[Standard library](../README.md) · [Asynchronous waiting and concurrency](../../skills/some-lang/references/10-tasks.md)

## Ordered results

### `join_all`

Join each child in an array and collect its result at the same index.

`fn join_all<R>(tasks: Array<Task<R>>) -> Array<R>`

**Args**
- `tasks` — Owned array of handles from [`spawn`](../prelude/builtins/README.md#spawn).
  The children can use different functions and captures. They must return the same type `R`.

**Returns** — An array with one result for each handle. The result at index `i` belongs to
the child at input index `i`, regardless of completion order. An empty input gives an empty
array.

**Ownership** — The call consumes the array and joins each child exactly once. If a result
contains a reference, keep its lender alive until the result releases that reference.

**Waiting** — The children can run concurrently. The caller waits for each unfinished child
in input order. The call returns after all children finish their work and cleanup.

**Errors** — If each child returns `Result<T, E>`, the output is `Array<Result<T, E>>`.
An `Err` occupies its original position. The other children continue to run.

**Example — collect results from two different closures**

```some-lang
import /fmt as fmt;
import /task as task;

fn main() -> void {
    let @children = array::<Task<i64>>();
    let first = boxed(12);
    push(&mut children, spawn(|| with (n = move first) unbox(move n)));
    for (i in 1..4) {
        push(&mut children, spawn(|| with (n = i as i64) n * n));
    }
    let values = task::join_all(move children);
    @(fmt::println) { "{} {}", values[0], values[3] };
}
```

```output
12 9
```

### Handle child errors

Apply `?` to the collected results. Applying `?` to an individual `join` inside a consuming
loop can leave the remaining handles unjoined. The checker rejects that early return.

**Example — report a parse error after all children finish**

```some-lang
import /fmt as fmt;
import /task as task;

fn total() -> Result<i64, ParseError> {
    let @children = array::<Task<Result<i64, ParseError>>>();
    push(&mut children, spawn(|| parse_i64("bad")));
    push(&mut children, spawn(|| parse_i64("42")));
    let results = task::join_all(move children);
    let @sum: i64 = 0;
    for (result in move results) {
        sum += result?;
    }
    Result::Ok(sum)
}

fn main() -> void {
    match (total()) {
        Result::Ok(n) => { @(fmt::println) { n }; },
        Result::Err(_) => { @(fmt::println) { "bad number" }; },
    }
}
```

```output
bad number
```

[Quick lookup](#quick-lookup)

## Group lifetime

### `scope`

Call a function with a new task group and wait for its children before returning.

`fn scope<R>(@body: fn(&mut TaskGroup) -> R) -> R`

**Args**
- `body` — Callback to run once in the calling task. Pass the borrowed group to
  [`spawn_in`](../prelude/builtins/README.md#spawn_in) to add a child. Each child must return
  `void`. Helpers in the calling task can add more children through the same borrow.

**Returns** — The value `R` from `body`. If the callback adds no children, the call returns
as soon as the callback finishes.

**Ownership** — Each child owns its captures. Move a resource such as an accepted socket
into the child. Keep borrowed data alive through the group wait. A local variable in
`body` can go out of scope before the wait starts. Create shared lenders outside `body`.

**Waiting** — The group releases each child after that child finishes its cleanup. The
callback can keep adding work without storing handles for completed children. When `body`
returns, `scope` waits for the remaining children. A child that waits indefinitely can keep
the scope open indefinitely. Set I/O deadlines when shutdown must finish within a time limit.

**Errors** — An early `Err` from `body` follows the same wait as a successful return.
The group does not cancel its children. Use [`join_all`](#join_all) to collect a separate
error from each child.

**Example — share a counter with a variable number of children**

```some-lang
import /fmt as fmt;
import /task as task;

fn main() -> void {
    let total: Atomic<i64> = atomic(0);
    task::scope(|group: &mut TaskGroup| with (counter = &total) {
        for (i in 0..6) {
            spawn_in(group, || with (n = i as i64, p = counter) {
                let _ = atomic_fetch_add(p, n);
            });
        }
    });
    @(fmt::println) { atomic_load(&total) };
}
```

```output
15
```

### Return early

Use the callback's return value for errors that stop the parent from adding work.
The parent can inspect shared results after `scope` returns, even on the error path.

**Example — observe the child's update after the callback returns an error**

```some-lang
import /fmt as fmt;
import /task as task;

fn main() -> void {
    let done: Atomic<bool> = atomic(false);
    let result = task::scope(|group: &mut TaskGroup| with (flag = &done) {
        spawn_in(group, || with (p = flag) atomic_store(p, true));
        let n = parse_i64("bad")?;
        Result::Ok(n)
    });
    match (result) {
        Result::Ok(_) => { abort(); },
        Result::Err(_) => {
            if (atomic_load(&done)) { @(fmt::println) { "child finished" }; }
        },
    }
}
```

```output
child finished
```

[Quick lookup](#quick-lookup)
