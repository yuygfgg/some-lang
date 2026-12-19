# 10 Asynchronous Waiting and Concurrency

Two sensors send data through two pipes. The first will not emit its next reading for another minute, while the second already has data available. If the program reads them one at a time in a fixed order, it must wait a minute before processing the second sensor's data.

By scheduling the two reads in different tasks, the program can process the second sensor's data while waiting for the first. Advancing multiple pieces of work during the same interval is called **concurrency**. Even with a single processor, the program can use the waiting time as long as a read operation allows the task to suspend.

If both devices have already finished transmitting data, the next job is to calibrate one million readings each. There is now almost no waiting time to exploit. To shorten the computation time, both processors can perform calibration simultaneously. Executing multiple pieces of work at the same instant is called **parallelism**. some-lang uses the same task interface to organize both kinds of work.

## 10.1 Creating Tasks and Waiting for Results

The following program schedules two computations in a parent task and a child task. After starting the child, the parent continues computing until it needs the sum, at which point it waits for the child's result.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let pending = spawn(|| 6 * 7);
    let local = 10 + 1;
    let remote = join(move pending);
    @(fmt::println) { local + remote };
}
```

```output
53
```

Writing `6 * 7` directly would perform the multiplication in the current task. The parameterless closure `|| 6 * 7` introduced in Chapter 5 defers the computation until the closure is called, so it can be passed to `spawn`.

`spawn` starts a child task and returns a **task handle** of type `Task<i64>`. The parent stores the handle in `pending` and continues computing `10 + 1`. When execution reaches `join(move pending)`, `join` returns 42 directly if the child has already finished; otherwise the parent waits there. `join` consumes the handle, and the same handle can be used to obtain a result only once.

```text
parent    spawn ─── compute 10 + 1 ─── join ─── add and print
            │                          ↑
child       └───── compute 6 × 7 ──────┘
```

The diagram shows only the ordering of operations. Either computation may finish first. The parent prints the total only after both results are available, so the output is always 53. For such a simple computation, the overhead of creating a task far exceeds the computation itself.

### Lifetime of a Task Handle

The following program is expected to fail checking. `main` creates a task but returns without calling `join`.

```some-lang error=C014
import /fmt as fmt;

fn main() -> void {
    let pending = spawn(|| 6 * 7);
    @(fmt::println) { "started" };
}
```

The checker reports `C014`. This rule is related to borrow lifetimes. If a child task borrows a local array from the parent and the parent can return directly, the array could be released while the child is still writing to it.

Therefore, a function that creates a task must complete `join` on every normal exit path. The same rule applies even when the child in this example borrows no data. If the result is not needed, add `let _ = join(move pending);` at the end of the function.

### Suspending and Resuming Tasks

How can the parent wait for the child if both run on one thread? A **task** owns the state of a computation. A **worker** is an operating system thread that runs ready tasks. Trace the program that prints 53 with a single native worker.

1. `spawn` queues the child. The parent keeps running and computes 11.
2. At `join` the child has yet to run. The runtime **parks** the parent, saving its place in the call and freeing the worker to run the child. The parent keeps its local value 11.
3. The child returns 42. The runtime **wakes** the parent by putting it back in the ready queue. When the worker runs the parent again, `join` returns 42 and the parent adds 11.

With two workers the child might finish before the parent reaches `join`. Then the parent takes the result immediately. In both cases the type of `join(move pending)` is `i64`.

An ordinary function call stays in the current task. If a helper calls `join`, waits for an event, or reads from a pipe, the whole task can park inside that helper. You write an ordinary `fn` and call it directly, without `async`, `await`, or an explicit event loop. [Section 10.8](#108-runtime-scheduling) shows how the compiler follows these calls.

## 10.2 Concurrently Modifying Different Ranges of an Array

Suppose the first half of an array of readings must be increased by 10 and the second half decreased by 1. The two calibrations modify non-overlapping ranges, so the `split_at` function from Chapter 3 can divide the array into two writable slices, each handled by a separate task.

Each task computes the sum of its range while calibrating. The parent adds the two results afterward, so the two child tasks do not need to share an accumulator.

```some-lang
import /fmt as fmt;

fn calibrate(xs: &mut [i64], bias: i64) -> i64 {
    let @sum = 0;
    for (x in &mut xs[..]) {
        *x += bias;
        sum += *x;
    }
    sum
}

fn main() -> void {
    let @data = [1, 2, 3, 4];
    let (a, b) = split_at(&mut data[..], 2);
    let left = spawn(|| with (xs = move a) calibrate(move xs, 10));
    let right = spawn(|| with (xs = move b) calibrate(move xs, -1));
    let x = join(move left);
    let y = join(move right);
    @(fmt::println) { "{} {}", x + y, data[2] };
}
```

```output
28 2
```

Taking the left half as an example, `a` returned by `split_at` exclusively borrows the first two array elements. When the closure is created, `move a` moves the slice into the closure under the name `xs`. When the child task calls `calibrate`, `move xs` moves the slice into the function. The right half is processed in the same way.

After calibration, the left and right halves are `[11, 12]` and `[2, 3]`, with sums 23 and 5. Because the two modifications do not affect each other, their completion order does not change the result.

If the left `join` is moved before the right `spawn`, the total is still 28, but the right task starts only after the left task finishes, so the two calibrations execute sequentially.

If the read of `data[2]` is moved before both `join` calls, the parent accesses an element exclusively borrowed by the right task. Even if the right task happens to finish early in one run, the program cannot rely on that. Only after `join(move right)` returns can the parent be certain that the borrow has ended.

### Passing Data Between Tasks

- `spawn` accepts a callable with no parameters and returns `Task<R>`. `join(move t)` consumes the handle and returns a result of type `R`.
- `join` may be completed in a helper function. Data borrowed by the child task must remain alive at least until `join` returns. If the return value itself contains a borrow, that borrow's lifetime requirements must also be satisfied.
- `Send` means that ownership of a value can be transferred across threads, including destruction on the target thread. `Sync` means that a read-only reference can be shared across threads. Transferring `&mut T` also transfers exclusive access. These properties are usually inferred from member types, and the checker also considers the values a closure actually captures and the enum's current variant. External handles are thread-restricted by default.

## 10.3 Error Propagation and Task Reclamation

Now have two tasks each parse a piece of text, with each task returning a `Result`. Following Chapter 4's error-handling approach, one might try to apply `?` directly to each parse result.

```text
let x = join(move left)?;
let y = join(move right)?;
```

Expanding the first `?` into `match` reveals the problem. If the left task returns `Err`, the current function returns immediately, and the right task's handle `right` never gets a chance to be passed to `join`. The solution is to obtain both `Result` values first and then handle the errors separately.

```some-lang
import /fmt as fmt;

fn sum(a: &[u8], b: &[u8]) -> Result<i64, ParseError> {
    let left = spawn(|| parse_i64(a));
    let right = spawn(|| parse_i64(b));
    let x = join(move left);
    let y = join(move right);
    Result::Ok(x? + y?)
}

fn main() -> void {
    match (sum("oops", "9")) {
        Result::Ok(n) => { @(fmt::println) { n }; },
        Result::Err(_) => { @(fmt::println) { "bad number" }; },
    }
}
```

```output
bad number
```

The parent itself may encounter an error before waiting for its children. The principle is the same: save the `Result` values first, complete all necessary `join` calls, and only then decide which error to return. If a success value contains an array that must be moved, `(move result)?` can extract it. `abort()` terminates the entire program and cannot be used to end only a failed child task.

### Collecting a batch of results

Use [`/task`](../../../std/task/README.md) when the number of children
depends on the input. In this example each child owns one reading. The
closures can finish in any order. The result at index 2 still comes from
reading 7.

```some-lang
import /fmt as fmt;
import /task as task;

fn main() -> void {
    let @children = array::<Task<i64>>();
    for (n in [12, -2, 7, 0, 9]) {
        push(&mut children, spawn(|| with (x = n) x * x));
    }
    let squares = task::join_all(move children);
    @(fmt::println) { squares[2] };
}
```

```output
49
```

`join_all` uses a consuming loop. Each iteration moves one handle out
of the array and joins that child. An early `break`, `return` or `?` can
leave unvisited handles. For fallible work, collect the entire array of
results before propagating an error. If a result borrows a value, the
borrow remains active while the result holds it.

### Waiting for children without storing handles

Use `task::scope` when the children return `void`. The scope waits for
every child before it returns the callback result, even if the callback
returns an error. The runtime releases each finished child immediately.
Move the work item into the child. Keep shared data outside the callback
so that the data outlives the wait.

```some-lang
import /fmt as fmt;
import /task as task;

fn main() -> void {
    let total: Atomic<i64> = atomic(0);
    task::scope(|group: &mut TaskGroup| with (counter = &total) {
        for (n in [12, -2, 7, 0, 9]) {
            spawn_in(group, || with (value = n, p = counter) {
                if (value >= 0) { let _ = atomic_fetch_add(p, value); }
            });
        }
    });
    @(fmt::println) { atomic_load(&total) };
}
```

```output
28
```

Section 10.5 explains why the children use an atomic counter.

## 10.4 Events, Timeouts, and Cancellation

If a child task must receive a cancellation request when it has not completed after three milliseconds, the parent must wait for two conditions at once. Calling `join` directly makes the parent wait until the child finishes and therefore prevents it from sending the request at the timeout.

`/wait` uses **events** to represent whether a condition has been satisfied. Here one event indicates that the work is done and another indicates that the timer has expired. After registering both with the same selector, `select` returns the index of the ready event, and the parent decides whether to request cancellation.

The child task below runs at most five rounds and checks the cancellation flag before each round. Regardless of why the loop ends, the child signals completion and the parent calls `join`.

```some-lang
import /fmt as fmt;
import /wait as w;

fn work(done: w::Event) -> i64 {
    let @count = 0;
    for (i in 0..5) {
        if (cancel_requested()) { break; }
        w::sleep_ms(1);
        count += 1;
    }
    w::signal(&done);
    count
}

fn main() -> void {
    let done = w::event();
    let timer = w::after_ms(3);
    let s = w::selector();
    let _ = w::add(&s, &done);
    let _ = w::add(&s, &timer);
    let child = spawn(|| with (e = w::retain_event(&done)) work(move e));
    match (w::select(&s)) {
        Option::Some(0) => {},
        _ => { request_cancel(&child); },
    }
    let count = join(move child);
    w::wait(&done);
    if (count < 0 || count > 5) { abort(); }
    @(fmt::println) { "joined" };
}
```

```output
joined
```

Depending on `select`'s return value, the program has two execution paths.

| Selected event | Parent action | How the child ends |
| --- | --- | --- |
| `done` ready | Call `join` directly | Signals, then returns `count` |
| `timer` ready | Request cancellation, then call `join` | Exits the loop at the next check, or completes the loop normally. Then signals and returns `count` |

Both paths output `joined`. When the timer becomes ready first, `count` is not necessarily 3. After `sleep_ms(1)` ends, the task must still wait to be scheduled before continuing, and a cancellation request takes effect only at the next check.

### Behavior of the Wait Interface

The event created by `w::event()` is initially not ready. `w::signal(&e)` makes prior writes visible to waiters and leaves the event permanently ready. Multiple tasks can wait on the same event, and `wait` does not clear the ready state. In this example, the child has already called `signal` when `join` returns, so the final `w::wait(&done)` returns immediately.

`w::add` returns `Option<usize>`, with entries in the new selector numbered from 0 in registration order. If multiple events are ready at the same time, `select` chooses the earliest registered one. Repeated calls may still select the same event. An empty selector returns `None`. `retain_selector` can preserve a selector handle. `w::cancel(&s)` wakes waiters, after which both `select` and `add` return `None`.

`after_ms(delay: u32)` returns a timer event. A delay of zero makes it ready immediately. `sleep_ms(delay)` creates this event and calls `wait` on it. If the timer is still pending, `wait` parks the caller and the timer wakes it when it fires.

`request_cancel(&child)` only sets the cancellation flag. It cannot interrupt I/O or blocking external calls that have already started. Consequently, `join` may still need to wait after a timeout. The child must have an opportunity to check the flag and exit.

**Exercise** Change the delay in `after_ms(3)` to 0 and then to 100. Verify that the program terminates normally in both settings. Then replace `let count = join(move child);` with `let count = 0;` and run `check`. Why does waiting for `done` still leave an outstanding task handle?

## 10.5 Atomic Counters

If the program must display the amount of completed work while running, multiple tasks may need to update the same counter. Suppose the counter starts at 0, the parent must add 3, and the child must add 2. Splitting each update into a read, an addition, and a write-back can produce the following execution order.

```text
parent reads 0                 child also reads 0
parent computes 0 + 3          child computes 0 + 2
parent writes 3                child writes 2
```

The final result is 2, and the parent's update is lost. Even if each individual read and write is atomic, another task can still write a new value between them. `atomic_fetch_add` combines reading the old value and adding the new value into one indivisible operation.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let count: Atomic<i64> = atomic(0);
    let t = spawn(|| with (p = &count) { let _ = atomic_fetch_add(p, 2); });
    let _ = atomic_fetch_add(&count, 3);
    join(move t);
    @(fmt::println) { atomic_load(&count) };
}
```

```output
5
```

`Atomic<T>` for integer and boolean types supports sequentially consistent `atomic_load(&a)`, `atomic_store(&a, v)`, and `atomic_exchange(&a, v)`, where `exchange` returns the old value. `atomic_compare_exchange(&a, expected, desired)` returns `Ok(old)` on success and `Err(actual)` on failure. Integers also support `atomic_fetch_add` and `atomic_fetch_sub`, both returning the old value; overflow terminates the program.

## 10.6 Keeping Multiple Fields Consistent

Computing an average requires reading a count and a total together. Suppose the initial state is one measurement with a total of 12. After adding reading 7, the new average should be 9.5. If the two fields are stored in separate atomic integers, a writer might have just updated the count to 2 when a reader reads the not-yet-updated total of 12 and computes an average of 6. Although each read is individually valid, the combined data does not belong to the same set of measurements.

### Waiting for a guard

A `Mutex<Stats>` gives each task a turn. A clone keeps the same data and
lock alive. The guard publishes both fields and unlocks the mutex when
`record` returns. This also works on an early return through `?`.

```some-lang
import /fmt as fmt;
import /sync;

struct Stats { n: i64; total: i64; }

fn record(stats: &Mutex<Stats>, value: i64) -> void {
    let @guard = stats.lock();
    let p = guard.value();
    (*p).n += 1;
    (*p).total += value;
}

fn main() -> void {
    let stats = mutex(Stats { n: 0, total: 0 });
    let child = spawn(|| with (peer = stats.clone()) record(&peer, 12));
    record(&stats, 7);
    join(move child);
    let (n, total) = {
        let @guard = stats.lock();
        let p = guard.value();
        ((*p).n, (*p).total)
    };
    @(fmt::println) { "{} {}", n, total };
}
```

```output
2 19
```

Either task can acquire the lock first. After the join, the parent copies
both fields under one lock. Leaving the block releases the guard before
the parent writes the line. A task that already holds a guard must release it
before waiting for another task that needs the same lock. Use
`stats.try_lock()` to return `None` immediately when the lock is busy.

Use `semaphore(n)` to limit a group to `n` concurrent operations. Each
successful acquisition returns a permit that releases its place on drop.
Use `barrier(n)` when all `n` tasks must finish one phase before any task
can start the next. See `std/sync/README.md` for runnable examples and
`std/sync/ownership.md` for a comparison with Rust's `Rc` and `Arc`.

### Publishing an explicit claim

The two fields of `Stats` must therefore be treated as a unit when reading and writing. Multiple tasks can each hold a `Shared<Stats>` handle. Before accessing the contents, a task calls `try_claim` to attempt to obtain exclusive access. On success, the returned `Claim` is held by that task until it calls `publish` to publish the update. During that period, other tasks cannot obtain a `Claim` and therefore cannot read a half-updated state.

In the following program, the child records 12 first and the parent records 7 afterward. Both updates use the same `add` function.

```some-lang
import /fmt as fmt;
import /unwrap;

struct Stats { n: i64; total: i64; }

fn add(g: &Shared<Stats>, x: i64) -> bool {
    match (try_claim(g)) {
        Option::None => false,
        Option::Some(@c) => {
            {
                let p = claim_mut(&mut c);
                (*p).n += 1;
                (*p).total += x;
            }
            publish(move c);
            true
        },
    }
}

fn main() -> void {
    let group = shared(Stats { n: 0, total: 0 });
    let t = spawn(|| with (g = retain(&group)) add(&g, 12));
    if (!join(move t)) { abort(); }
    if (!add(&group, 7)) { abort(); }
    let @c = try_claim(&group).unwrap();
    let total = { let p = claim_mut(&mut c); (*p).total };
    publish(move c);
    @(fmt::println) { total };
    release(move group);
}
```

```output
19
```

The parent calls `add` only after `join(move t)` returns, when the child has already published its update. If the parent's `add` were moved before `join`, the two operations could race. When `try_claim` returns `None`, `add` returns `false`, and that reading has not yet been included in the statistics. The caller can retry later or coordinate update order through events.

`retain(&group)` or `clone(&group)` only extends the storage's lifetime. As long as `T` satisfies `Send`, tasks holding `Shared<T>` can take turns accessing the data exclusively. The example uses an inner block to limit the borrow of `p`, ensuring that it ends before `publish(move c)`. After obtaining a `Claim`, every normal exit path must call `publish`. If another task also needs this data, waiting for it to finish while holding the `Claim` may deadlock. Handles can be released with `release` or cleaned up automatically by the system.

### Lending existing storage

The shared slot can hold an exclusive reference to an existing value.
The parent in this example keeps the integer in a local variable. The
child receives access to the integer through the claim.

```some-lang
import /fmt as fmt;
import /unwrap;

fn increment(store: &Shared<&mut i64>) -> void {
    let @owner = try_claim(store).unwrap();
    {
        let p = claim_mut(&mut owner);
        **p += 1;
    }
    publish(move owner);
}

fn main() -> void {
    let @count: i64 = 0;
    {
        let store = shared(&mut count);
        let worker = spawn(|| with (s = &store) increment(s));
        join(move worker);
        increment(&store);
    }
    @(fmt::println) { count };
}
```

```output
2
```

`p` has type `&mut &mut i64`. The first dereference reaches the stored
reference. The second reaches the integer. End both the borrow of the
claim and any reborrows of the integer before publication. The parent
can use `count` directly after the last handle and claim leave scope.
Acquiring a claim on an unrelated slot grants no access to `count`.

## 10.7 Dividing Work in the Statistics Program

If the average is output only at the end of the program, each task can return a `(count, total)` pair. The parent accumulates the counts and totals separately and performs one division. Two batches may have different numbers of valid readings, so taking the arithmetic mean of two averages is usually incorrect. If progress must be displayed while running, a single counter value can be updated atomically, while multiple fields that must remain consistent can be managed together with `Shared<Stats>`.

## 10.8 Runtime Scheduling

The interpreter can interleave tasks between instructions. Native workers
take runnable tasks from a shared queue. A waiting task releases its worker.
Any worker can resume that task unless an external call requires the original
thread. The task keeps its local values and their addresses through the wait.

The scheduler checks for other work at calls that can park the current
task. A call can complete immediately, for example when a socket already
has data. After a sequence of such calls the scheduler gives another
ready task a turn. The program needs no explicit scheduling calls.

A busy loop with no such calls can occupy the worker indefinitely. A
blocking C call also occupies a worker. Use an [event](#104-events-timeouts-and-cancellation)
to wait for a notification or `join` to wait for a child result. Polling
an atomic flag in a busy loop cannot guarantee progress on one worker.

A native task that can park has a **segmented stack**. A deep call can add
a segment while earlier frames stay at their original addresses. The
suspended task keeps those frames, including live references and pending
cleanup. A child that can finish its body and cleanup without parking
can run directly on a worker stack.

### How the Compiler Analyzes Parking

At each ordinary call site, the compiler asks whether the call can park the current task. If it can rule out parking (**NoPark**), the call can borrow the worker stack. Otherwise the compiler keeps the call on the task stack (**MayPark**). A MayPark call can still return immediately, as `w::wait(&done)` does after `join` in [Section 10.4](#104-events-timeouts-and-cancellation).

```some-lang
import /fmt as fmt;

fn apply(f: fn(i64) -> i64, n: i64) -> i64 { f(n) }

fn main() -> void {
    let a = apply(|n: i64| n + 1, 20);
    let b = apply(|n: i64| {
        let child = spawn(|| n + 1);
        join(move child)
    }, 20);
    @(fmt::println) { a + b };
}
```

```output
42
```

Both callbacks have type `fn(i64) -> i64` and both return 21. The compiler follows the callback passed at each call site.

| Call site | What can run there | Native stack choice |
| --- | --- | --- |
| First `apply` in `main` | The callback adds one | NoPark, worker stack |
| Second `apply` in `main` | `spawn` queues separate work. The callback's `join` can park the caller | MayPark, task stack |
| `f(n)` inside `apply` | One compiled body serves both calls. This instruction can invoke either callback | MayPark, so the instruction must allow for suspension |

A call site qualifies as NoPark only if the compiler can rule out parking for every possible target in every reachable calling context. This includes implicit cleanup. For example, `clear(&mut guards)` can run a destructor that calls `join`. The compiler conservatively treats unknown targets and [generator resumes](05-iteration.md#51-generator-execution-order) as MayPark. [Synchronous C callbacks](11-ffi.md#113-calling-a-closure-from-c) require a NoPark proof even for cleanup.

### Observing a Park

Save the example as `main.lang` and compare two native runs. The default is two workers, configurable from 1 to 256.

```sh
some-lang build main.lang -o app
SOME_WORKERS=1 SOME_SCHEDULER_STATS=1 ./app
SOME_WORKERS=2 SOME_SCHEDULER_STATS=1 ./app
```

Look for `join_parks=1` on standard error with one worker. With two workers the count can be 0 or 1, depending on whether the child finishes before the parent calls `join`. Both runs use the same compiled code. The counters measure actual suspensions. Printing can also wait for I/O, so `parks = join_parks + event_parks`.

[Previous chapter](09-matrix.md) · [Next chapter · C Interoperability](11-ffi.md) · [Contents](../SKILL.md)
