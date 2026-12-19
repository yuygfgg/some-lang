# Mutexes, semaphores and barriers with `/sync`

Use `import /sync;` to protect a value with a mutex, limit concurrent
work with a semaphore or coordinate phases of work with a barrier.
Leaving a guard's scope releases the lock or permit, including on an
early return through `?`. Use `drop` to release it earlier.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Protect a value](#protect-a-value) | [`Mutex<T>`](#mutex-struct) · [`mutex`](#mutex) · [`clone`](#clone-a-mutex) |
| [Access a locked value](#access-a-locked-value) | [`MutexGuard<T>`](#mutexguard-struct) · [`lock`](#lock) · [`try_lock`](#try_lock) · [`value`](#value) |
| [Limit concurrent work](#limit-concurrent-work) | [`Semaphore`](#semaphore-struct) · [`semaphore`](#semaphore) · [`clone`](#clone-a-semaphore) · [`Permit`](#permit-struct) · [`acquire`](#acquire) · [`try_acquire`](#try_acquire) |
| [Coordinate phases](#coordinate-phases) | [`Barrier`](#barrier-struct) · [`barrier`](#barrier) · [`clone`](#clone-a-barrier) · [`barrier_wait`](#barrier_wait) |
| [Waiting and cancellation](#waiting-and-cancellation) | [Task scheduling](../../skills/some-lang/references/10-tasks.md#108-runtime-scheduling) · [Cancellation requests](../prelude/builtins/README.md#request_cancel) |

[Ownership for Rust users](ownership.md) · [Shared storage and claims](../prelude/builtins/README.md#shared-storage-and-claims) · [Task scopes](../task/README.md#scope) · [Standard library](../README.md)

## Protect a value

### `Mutex` struct

Own one handle to a value that tasks can access in turn.

`struct Mutex<T>`

**Ownership** — The private state holds the shared value and its lock.
Each handle uses the same lock. The value stays alive until the last
handle and guard both leave scope. The protected value must support `Send`
when a guard publishes it, even if one task uses the lock. The value can
exclude `Sync` because only one guard can access it at a time.

### `mutex`

Create an unlocked mutex.

`fn mutex<T>(value: T) -> Mutex<T>`

**Args**
- `value` — Initial contents. Use `move` for a named noncopyable owner.
  Supply `&mut data` to protect existing storage or `()` to serialize
  actions with no stored data.

**Returns** — The first handle to a new mutex.

**Ownership** — A mutex that stores `&mut data` keeps that exclusive
borrow even when the mutex is unlocked. All handles and guards must
release the borrow before the caller uses `data` directly. A
`Mutex<void>` grants no access to other storage.

A mutex also protects the state of a stored callback. For example, a
[shared priority queue](../collections/queues.md#heap_pop) keeps the
items and the comparator under the same lock. A reference captured by
the comparator keeps its lender borrowed across calls to `lock`.

**Example — share one borrowed counter through two handles**

```some-lang
import /fmt as fmt;
import /sync;

fn increment(counter: &Mutex<&mut i64>) -> void {
    let @guard = counter.lock();
    **guard.value() += 1;
}

fn main() -> void {
    let @n: i64 = 4;
    {
        let counter = mutex(&mut n);
        let child = spawn(|| with (peer = counter.clone()) increment(&peer));
        increment(&counter);
        join(move child);
    }
    @(fmt::println) { n };
}
```

```output
6
```

### Clone a mutex

Create another owner of the same lock and value.

`impl<T> clone(m: &Mutex<T>) -> Mutex<T>`

**Method** — `m.clone()`.

**Args**
- `m` — Handle to retain. Another task can hold the lock.

**Returns** — A new handle to the same mutex. The handles share one
lock and one value. Cloning a handle does not copy `T` or acquire the
lock. The operation requires no `Clone` implementation on `T`.

## Access a locked value

### `MutexGuard` struct

Hold exclusive access until cleanup.

`struct MutexGuard<T>`

**Ownership** — The private guard state holds a claim and a permit.
Moving the guard transfers the release obligation. The guard cannot be
copied or cloned. Its destructor publishes changes before returning
the permit. A return with `Err` still publishes changes. Use a temporary
value if an operation must succeed before the protected value changes.

### `lock`

Wait for exclusive access.

`fn lock<T>(m: &Mutex<T>) -> MutexGuard<T> = .lock`

**Method** — `m.lock()`.

**Args**
- `m` — Mutex handle. The caller can borrow the handle through a shared
  reference.

**Returns** — A guard for the protected value. Bind the guard with
`let @guard` to call [`value`](#value).

**Waiting** — The caller can park until the previous guard releases the
lock. The mutex is nonrecursive. Calling `lock` while holding a guard
on the same mutex can deadlock, including through a cloned handle.

**Example — update two fields together**

```some-lang
import /fmt as fmt;
import /sync;

struct Stats { count: i64; total: i64; }

fn record(stats: &Mutex<Stats>, x: i64) -> void {
    let @guard = stats.lock();
    let p = guard.value();
    (*p).count += 1;
    (*p).total += x;
}

fn main() -> void {
    let stats = mutex(Stats { count: 0, total: 0 });
    let child = spawn(|| with (peer = stats.clone()) record(&peer, 12));
    record(&stats, 7);
    join(move child);
    let @guard = stats.lock();
    let p = guard.value();
    @(fmt::println) { "{} {}", (*p).count, (*p).total };
}
```

```output
2 19
```

### `try_lock`

Attempt to acquire a guard immediately.

`fn try_lock<T>(m: &Mutex<T>) -> Option<MutexGuard<T>> = .try_lock`

**Method** — `m.try_lock()`.

**Args**
- `m` — Mutex handle to check.

**Returns** — `Some(guard)` grants access. `None` means the lock is held
or reserved for a waiting task. The caller does not join the wait queue.

**Example — skip an action while another guard is active**

```some-lang
import /fmt as fmt;
import /sync;

fn report(gate: &Mutex<void>) -> void {
    match (gate.try_lock()) {
        Option::Some(guard) => { @(fmt::println) { "ready" }; },
        Option::None => { @(fmt::println) { "busy" }; },
    }
}

fn main() -> void {
    let gate = mutex(());
    let guard = gate.lock();
    report(&gate);
    drop guard;
    report(&gate);
}
```

```output
busy
ready
```

### `value`

Borrow the protected value through its guard.

`fn value<T>(g: &mut MutexGuard<T>) -> &mut T = .value`

**Method** — `guard.value()`.

**Args**
- `g` — Exclusive borrow of the active guard.

**Returns** — Exclusive access to the current value. End this borrow
and any dependent references before releasing the guard. Use
[`mem::replace`](../mem/README.md#replace) to take an owned value and
install a replacement while holding the lock.

**Example — process the previous value after unlocking**

```some-lang
import /fmt as fmt;
import /sync;
import /mem as mem;

fn main() -> void {
    let m = mutex(boxed(3));
    let old = {
        let @guard = m.lock();
        mem::replace(guard.value(), boxed(5))
    };
    @(fmt::println) { unbox(move old) };
}
```

```output
3
```

## Limit concurrent work

### `Semaphore` struct

Own a handle to a pool with a fixed number of permits.

`struct Semaphore`

**Ownership** — The pool is private. Clones use the same capacity.
Each permit keeps its pool alive.

### `semaphore`

Create a semaphore with all permits available.

`fn semaphore(limit: usize) -> Semaphore`

**Args**
- `limit` — Maximum number of outstanding permits. Must be positive.

**Returns** — The first handle to a new pool.

**Failure** — A zero limit aborts the program.

### Clone a semaphore

Create another handle to the same permit pool.

`impl clone(s: &Semaphore) -> Semaphore`

**Method** — `s.clone()`.

**Args**
- `s` — Semaphore handle to retain.

**Returns** — A new handle. Cloning leaves the available count unchanged.

### `Permit` struct

Reserve one unit of capacity until cleanup.

`struct Permit`

**Ownership** — The permit holds a private reference to its pool.
Moving a permit transfers its reservation. A permit cannot be copied
or cloned. Its destructor returns exactly one unit of capacity.

### `acquire`

Wait for a permit.

`fn acquire(s: &Semaphore) -> Permit = .acquire`

**Method** — `s.acquire()`.

**Args**
- `s` — Semaphore handle to use.

**Returns** — One owned permit. Keep the permit in scope while the
operation uses the reserved capacity.

**Waiting** — If all permits are in use, the caller can park until an
owner releases a permit.

**Example — transfer a permit to a child**

```some-lang
import /fmt as fmt;
import /sync;

fn main() -> void {
    let slots = semaphore(1);
    let first = slots.acquire();
    let child = spawn(|| with (p = move first) {
        @(fmt::println) { "child" };
        drop p;
    });
    let second = slots.acquire();
    @(fmt::println) { "parent" };
    join(move child);
}
```

```output
child
parent
```

### `try_acquire`

Attempt to reserve one permit immediately.

`fn try_acquire(s: &Semaphore) -> Option<Permit> = .try_acquire`

**Method** — `s.try_acquire()`.

**Args**
- `s` — Semaphore handle to check.

**Returns** — `Some(permit)` reserves one unit of capacity. `None`
leaves the caller outside the queue and the available count unchanged.

**Example — check capacity through two handles**

```some-lang
import /fmt as fmt;
import /sync;
import /unwrap;

fn main() -> void {
    let slots = semaphore(2);
    let peer = slots.clone();
    let first = slots.acquire();
    let second = peer.try_acquire().unwrap();
    match (slots.try_acquire()) {
        Option::Some(unexpected) => abort(),
        Option::None => { @(fmt::println) { "full" }; },
    }
    drop first;
    let third = peer.try_acquire().unwrap();
    @(fmt::println) { "reserved" };
}
```

```output
full
reserved
```

## Coordinate phases

### `Barrier` struct

Share a reusable meeting point among tasks.

`struct Barrier`

**Ownership** — Each handle shares the participant count and the
current round. The barrier counts calls to `wait`. Cloning or dropping
a handle leaves the required number of arrivals unchanged.

### `barrier`

Create a barrier with a fixed number of arrivals per round.

`fn barrier(parties: usize) -> Barrier`

**Args**
- `parties` — Number of tasks that must reach the barrier in each
  round. Must be positive. Include the parent if it also calls `wait`.

**Returns** — The first handle to a new barrier.

**Failure** — A zero count aborts the program.

### Clone a barrier

Give another task a handle to the same barrier.

`impl clone(b: &Barrier) -> Barrier`

**Method** — `b.clone()`.

**Args**
- `b` — Barrier handle to retain.

**Returns** — A new handle that participates in the same rounds.

### `barrier_wait`

Record one arrival and wait for the current round to complete.

`fn barrier_wait(b: &Barrier) -> bool = .wait`

**Method** — `b.wait()`.

**Args**
- `b` — Barrier for the current phase of work.

**Returns** — `true` for the last arrival and `false` for every other
arrival in that round. With one participant, each call returns `true`
immediately.

**Waiting** — The last arrival starts the next round and wakes all
waiters from the completed round. A task can start its next wait before
its peers resume. To let one task finish an action after a round, have
all tasks wait again after that action.

**Failure** — If a task exits before its required arrival, other tasks
can wait indefinitely. A cancellation request does not count as an
arrival or remove a participant.

**Example — read a result before a worker overwrites it**

```some-lang
import /fmt as fmt;
import /sync;

fn main() -> void {
    let gate = barrier(2);
    let count: Atomic<i64> = atomic(0);
    let child = spawn(|| with (peer = gate.clone(), p = &count) {
        atomic_store(p, 7);
        let last = peer.wait();
        let _ = peer.wait();
        atomic_store(p, 9);
        last
    });
    let last = gate.wait();
    let first = atomic_load(&count);
    let _ = gate.wait();
    if (join(move child) == last) { abort(); }
    @(fmt::println) { "{} {}", first, atomic_load(&count) };
}
```

```output
7 9
```

## Waiting and cancellation

Mutexes and semaphores queue blocked tasks in registration order. Each release
reserves the permit for the first waiter before waking that task. A
new caller cannot take the reserved permit. Workers can resume tasks
in a different order.

Waiting releases the worker. A cancellation request sets a flag and
leaves the wait in place. After acquisition, check `cancel_requested()`
and return early if the task should stop. Use the immediate operations
when the task must keep doing other work while a resource is busy.

Avoid waiting for a task that needs a resource you hold. For example,
release the guard before joining a child that must lock the same mutex.
`abort()` terminates the program without running destructors.

[Quick lookup](#quick-lookup)
