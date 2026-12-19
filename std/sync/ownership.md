# Shared ownership for Rust users

A handle keeps storage alive. A claim grants access to the value in that
storage. In some-lang, even a reader needs a claim to inspect a `Shared<T>`
payload. Use [`Mutex<T>`](README.md#mutex-struct) from `import /sync;` when
a task should wait its turn and release access on scope exit.

## Quick lookup

| Goal | Use in some-lang |
| --- | --- |
| Give one task the value | [Move the value into the task](../../skills/some-lang/references/09-tasks.md#passing-data-between-tasks). |
| Let several tasks read the same data | Lend `&T` to each task. Keep the owner alive until all tasks finish. Sharing the reference between workers requires `T: Sync`. |
| Update a single integer or flag | Use an [atomic cell](../prelude/builtins/README.md#atomic-cells). |
| Update several fields together | Clone a [mutex handle](README.md#clone-a-mutex) or lend `&Mutex<T>`. |
| Decide what to do when the value is busy | Call [`try_lock`](README.md#try_lock) for scope-based cleanup or [`try_claim`](../prelude/builtins/README.md#try_claim) for explicit publication. |
| Serialize operations on an external resource | Use `mutex(())`. All participants must acquire the same lock. The guard grants no access to other variables. |

## What a clone gives you

| Type | What the new handle owns | How to read or change the value |
| --- | --- | --- |
| Rust [`Rc<T>`](https://doc.rust-lang.org/std/rc/struct.Rc.html) | Another owner of one allocation. The count is non-atomic and stays on one thread. | Dereference for shared reads. Mutation requires unique access or interior mutability. |
| Rust [`Arc<T>`](https://doc.rust-lang.org/std/sync/struct.Arc.html) | Another owner with an atomic reference count. Sending or sharing an `Arc<T>` across threads requires `T: Send + Sync`. | Dereference for shared reads. The atomic count protects the allocation's lifetime. Concurrent writes need their own synchronization. |
| some-lang [`Shared<T>`](../prelude/builtins/README.md#shared-struct) | Another handle to the same storage. `retain(&h)` and `h.clone()` have the same effect. | Acquire one exclusive `Claim<T>` with `try_claim(&h)`. Read or write through `claim_mut(&mut owner)`. Call `publish(move owner)` when finished. |
| some-lang [`Mutex<T>`](README.md#mutex-struct) | Another handle to the same storage and lock. | Acquire a guard with `m.lock()` or `m.try_lock()`. Access the value through `guard.value()`. Dropping the guard publishes the value and unlocks the mutex. |

The some-lang standard library has no `Rc` or `Arc` type. For the common
Rust [`Arc<Mutex<T>>`](https://doc.rust-lang.org/std/sync/struct.Mutex.html)
pattern, use a single `Mutex<T>`. Cloning either some-lang handle leaves
`T` in place and requires no clone operation on `T`. Sharing a handle across
workers and publishing a payload both require `T: Send`. Exclusive access
lets a task work with a payload that lacks `Sync`.

A single remaining `Shared<T>` handle still needs a claim. The public API
has no weak handle, reference count query or way to extract `T` by proving
that a handle is unique. Keep a single owner and lend references when the
owner must recover the original value after all readers finish.

## Lifetime and access end separately

`release(move h)` gives up one handle. Ordinary scope cleanup has the same
effect. A live claim keeps the data alive even after the last handle goes
away. `publish(move owner)` ends exclusive access. The next claimant sees
the published changes. The payload is destroyed once both the last handle
and the last claim are gone.

**Example — release both handles while a claim is active**

```some-lang
import /fmt as fmt;
import /unwrap;

fn main() -> void {
    let first = shared(10);
    let second = retain(&first);
    let @owner = try_claim(&first).unwrap();
    *claim_mut(&mut owner) += 5;
    release(move first);
    match (try_claim(&second)) {
        Option::Some(unexpected) => abort(),
        Option::None => { @(fmt::println) { "busy" }; },
    }
    publish(move owner);
    let @next = try_claim(&second).unwrap();
    release(move second);
    @(fmt::println) { *claim_mut(&mut next) };
    publish(move next);
}
```

```output
busy
15
```

Every normal path that acquires a raw claim must publish it, including
paths that return `Err`. The checker requires the payload to be complete
and its reborrows to have ended. Use a [guard](README.md#mutexguard-struct)
when a function can return early through `?`. The guard publishes changes
made before the error. It provides no rollback or poisoning. `abort()`
stops execution without running scope cleanup.

An unlocked `Mutex<&mut T>` still stores a reference. The original owner
can use the value directly only after all handles, guards and derived
borrows have ended. See the [borrowed counter example](README.md#mutex).
Keep the critical section short. Joining a child that needs the same lock
while holding the guard can deadlock.
