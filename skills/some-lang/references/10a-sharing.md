# 10A Sharing Data Between Tasks

A parent and a child each read one sample from the same array. The parent
then appends their sum. Who must keep the array alive? When can the parent
change it?

If the parent owns the array until both reads finish, the child can borrow
a slice. If either reader can outlive the other, give each reader an
owning **handle**. A handle keeps the array alive. Each reader still
needs permission to access the elements.

| What the program needs | How to share the data |
| --- | --- |
| Only the child needs the value | [Move it into the child](10-tasks.md#passing-data-between-tasks). |
| Several tasks read at once | [Lend each task a shared reference](#10a1-reading-in-parallel). |
| Tasks write to separate regions | [Split the writable slice](10-tasks.md#102-concurrently-modifying-different-ranges-of-an-array). |
| Two callers must each keep the data alive | [Clone a handle](#10a2-returning-two-handles-to-one-array). |
| Tasks update one counter or flag | Use an [atomic cell](10-tasks.md#105-atomic-counters). |
| Each update must run | [Wait for a mutex guard](10-tasks.md#waiting-for-a-guard). |
| A task can defer an operation | [Try a callback once](#10a3-taking-turns-through-cloned-handles) or use [`try_lock`](../../../std/sync/README.md#try_lock) for a guard. |
| Only one task at a time can use an external resource | Have every task acquire the same [`mutex(())`](../../../std/sync/README.md#mutex). |
| The caller must choose when to make changes visible | [Publish a claim explicitly](#10a4-publishing-a-change). |

[Section 10A.5](#10a5-for-rust-users) compares the examples with Rust's
`Rc`, `Arc`, `RefCell` and `Mutex`.

## 10A.1 Reading in Parallel

The parent owns `samples`. The child reads 12 through a copy of `view`.
The parent can read 7 through the original slice while the child runs.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let @samples = [12, 7];
    let view = &samples[..];
    let child = spawn(|| with (p = view) p[0]);
    let local = view[1];
    let total = join(move child) + local;
    push(&mut samples, total);
    @(fmt::println) { samples[2] };
}
```

```output
19
```

The parent makes its last read through `view` at `view[1]`. The
[child's copy keeps the borrow live](02-ownership.md#26-what-keeps-a-borrow-live),
so the compiler would reject a call to `push` before `join`. Here the
child returns an integer. After `join`, neither task needs the slice,
so `push` can grow the array.

What if the child returns its slice? The following program fails with
C008 even though the parent joins the child before the call to `push`.

```some-lang error=C008
import /fmt as fmt;

fn main() -> void {
    let @samples = [12, 7];
    let view = &samples[..];
    let child = spawn(|| with (p = view) p);
    let returned = join(move child);
    push(&mut samples, 19);
    @(fmt::println) { returned[0] };
}
```

The final read through `returned` still needs the original buffer.
`push` could move that buffer. Copy the integer out of `returned` before
the append, or return the integer from the child as in the first program.

## 10A.2 Returning Two Handles to One Array

Now a helper creates the array. Both readers must keep using it after
the helper returns. A slice would borrow a local array that the helper
destroys on return. Instead, `shared` moves the array into shared storage.

```some-lang
import /fmt as fmt;
import /sync;
import /unwrap;

fn readers() -> (Shared<Array<i64>>, Shared<Array<i64>>) {
    let samples = shared([12, 7]);
    (samples.clone(), move samples)
}

fn main() -> void {
    let (a, b) = readers();
    let first = a.try_with(|xs| (*xs)[0]).unwrap();
    drop a;
    let second = b.try_with(|xs| (*xs)[1]).unwrap();
    @(fmt::println) { "{} {}", first, second };
}
```

```output
12 7
```

`samples.clone()` creates a second handle to the same array.
[Cloning the array itself](02-ownership.md#21-moving-and-cloning-an-array)
would copy its elements. Here `drop a;` releases one handle. The other
handle, `b`, keeps the array alive for the second read.

Even the last handle must request access. Both calls to
[`try_with`](../../../std/sync/README.md#try_with) succeed because the
reads run in sequence. Each callback copies out an integer. A reference
into the array cannot survive the callback.

`Shared<T>` has no weak handles, reference count query or operation to
extract `T` from a unique handle. If the parent needs the original array
back, keep the array in the parent and lend slices as in Section 10A.1.

## 10A.3 Taking Turns Through Cloned Handles

The next program appends a sample through one handle and reads the new
element through the other.

```some-lang
import /fmt as fmt;
import /sync;
import /unwrap;

fn main() -> void {
    let samples = shared([12]);
    let peer = samples.clone();
    samples.try_with_mut(|xs| push(xs, 7)).unwrap();
    let second = peer.try_with(|xs| (*xs)[1]).unwrap();
    @(fmt::println) { second };
}
```

```output
7
```

Both methods acquire an exclusive **claim** on the array.
[`try_with_mut`](../../../std/sync/README.md#try_with_mut) lends
`&mut Array<i64>` to the writer. When the callback returns, the method
**publishes** the array. Publication ends the claim and makes the change
visible to the next caller. The reader then gets `&Array<i64>` through
`try_with`.

If another caller holds the claim, either method returns `None` without
running the callback. Even two calls to `try_with` must take turns.
To read in parallel during one callback, [lend a slice to a child](../../../std/sync/README.md#try_with_mut).

The calls above run in sequence, so each `.unwrap()` gets a result.
For concurrent calls, handle `None`. If every update must run,
[wait for a mutex guard](10-tasks.md#waiting-for-a-guard).

A guard publishes the value and unlocks the mutex on `drop` or scope
exit, including a return through `?`. The last use of `guard.value()`
leaves the guard in place. Release the guard before joining a child that
needs the same lock.

The [task transfer rules](10-tasks.md#passing-data-between-tasks) depend
on what crosses the worker boundary.

| What the tasks share | Requirement on `T` |
| --- | --- |
| A reference `&T` | `T: Sync` permits concurrent reads. |
| A `Shared<T>` or `Mutex<T>` handle | `T: Send` lets successive tasks take exclusive access. The value can lack `Sync`. |

Cloning either handle requires no `Clone` implementation on `T`.
Publishing the value requires `T: Send` even on a single worker.

## 10A.4 Publishing a Change

`try_with` and `try_with_mut` publish automatically. To see when another
handle can read an update, use [`try_claim`](../../../std/prelude/builtins/README.md#try_claim)
to acquire a `Claim<i64>` directly. The writer adds 5 to a counter, then
releases its handle. The reader tries once before publication and once
after it.

```some-lang
import /fmt as fmt;
import /sync;
import /unwrap;

fn main() -> void {
    let h = shared(10);
    let peer = h.clone();
    let @owner = try_claim(&h).unwrap();
    let p = claim_mut(&mut owner);
    *p += 5;
    drop h;
    match (peer.try_with(|n| *n)) {
        Option::None => { @(fmt::println) { "busy" }; },
        Option::Some(_) => abort(),
    }
    publish(move owner);
    @(fmt::println) { peer.try_with(|n| *n).unwrap() };
}
```

```output
busy
15
```

Three events determine what the reader can do.

| Statement | What ends | What remains |
| --- | --- | --- |
| `*p += 5;` | The last use of `p` ends its borrow of the claim. | `owner` still holds the claim. |
| `drop h;` | The writer releases one handle, just as with `release(move h);`. | The active claim still excludes `peer`, so the first read returns `None`. |
| [`publish(move owner);`](../../../std/prelude/builtins/README.md#publish) | The writer gives up exclusive access. | `peer` keeps the counter alive and can now read 15. |

Every normal exit path after a successful `try_claim` must publish a
complete value. Using `p` after publication would keep the borrow live
and prevent the move of `owner`. A claim can outlive all handles. The
runtime destroys the value when the last handle and claim are gone.

### Storing a Borrow

What if the shared value is itself a reference? Here the parent lends
a local counter to the shared storage. The child increments the counter
first. The parent waits for the child before it tries to claim the value.

```some-lang
import /fmt as fmt;
import /unwrap;

fn increment(store: &Shared<&mut i64>) -> void {
    let @owner = try_claim(store).unwrap();
    let p = claim_mut(&mut owner);
    **p += 1;
    publish(move owner);
}

fn main() -> void {
    let @count: i64 = 0;
    let store = shared(&mut count);
    let worker = spawn(|| with (s = &store) increment(s));
    join(move worker);
    increment(&store);
    drop store;
    @(fmt::println) { count };
}
```

```output
2
```

`p` has type `&mut &mut i64`. The first dereference reaches the stored
reference. The second reaches the integer. After `**p += 1;`, the
function can publish the claim. The shared storage still holds
`&mut count` between calls. Only `drop store;` releases the last handle
and lets the parent read `count` directly.

**Exercise** Move `drop store;` below the print statement. Run
`some-lang check main.lang`. In diagnostic C008, which line starts the
borrow that still prevents the parent from reading `count`?

## 10A.5 For Rust Users

Each Rust program prints the same output as the linked some-lang example.
Save one Rust program as `main.rs`. Compile it with `rustc main.rs`.
Run `./main` to compare the results.

### Reading in parallel with `Arc`

The [slice example](#10a1-reading-in-parallel) prints `19`. Here the child
owns an `Arc` until it finishes. After `join`, the parent is the only
owner, so `Arc::get_mut` succeeds. Rust's `thread::scope` also lets a
child borrow the array.

```rust
use std::sync::Arc;
use std::thread;

fn main() {
    let mut samples = Arc::new(vec![12, 7]);
    let peer = Arc::clone(&samples);
    let child = thread::spawn(move || peer[0]);
    let local = samples[1];
    let total = child.join().unwrap() + local;
    Arc::get_mut(&mut samples).unwrap().push(total);
    println!("{}", samples[2]);
}
```

### Returning two owners with `Rc`

The [two-handle example](#10a2-returning-two-handles-to-one-array) prints `12 7`.
Each Rust owner can read directly on the same thread. Dropping `a`
leaves `b` as the only owner.

```rust
use std::rc::Rc;

fn readers() -> (Rc<Vec<i64>>, Rc<Vec<i64>>) {
    let samples = Rc::new(vec![12, 7]);
    (Rc::clone(&samples), samples)
}

fn main() {
    let (a, b) = readers();
    let first = a[0];
    drop(a);
    println!("{} {}", first, b[1]);
}
```

### Updating through `RefCell`

The [callback example](#10a3-taking-turns-through-cloned-handles) prints
`7`. Rust drops the temporary write guard at the end of the `push`
statement. A `RefCell` permits multiple readers. Each some-lang callback
takes an exclusive claim, even for a read.

```rust
use std::cell::RefCell;
use std::rc::Rc;

fn main() {
    let samples = Rc::new(RefCell::new(vec![12]));
    let peer = Rc::clone(&samples);
    samples.try_borrow_mut().unwrap().push(7);
    let second = peer.try_borrow().unwrap()[1];
    println!("{second}");
}
```

### Updating two fields with `Arc<Mutex<Stats>>`

The [statistics program in Section 10.6](10-tasks.md#waiting-for-a-guard)
prints `2 19`. Rust uses `Arc` to share ownership and `Mutex` to serialize
updates. In some-lang, [`stats.clone()`](../../../std/sync/README.md#clone-a-mutex)
shares both the lock and the data. In both programs, returning from
`record` drops the guard.

```rust
use std::sync::{Arc, Mutex};
use std::thread;

struct Stats {
    count: i64,
    total: i64,
}

fn record(stats: &Mutex<Stats>, value: i64) {
    let mut s = stats.lock().unwrap();
    s.count += 1;
    s.total += value;
}

fn main() {
    let stats = Arc::new(Mutex::new(Stats { count: 0, total: 0 }));
    let peer = Arc::clone(&stats);
    let child = thread::spawn(move || record(&peer, 12));
    record(&stats, 7);
    child.join().unwrap();
    let s = stats.lock().unwrap();
    println!("{} {}", s.count, s.total);
}
```

### Detecting a busy value with `try_lock`

The [claim example](#10a4-publishing-a-change) prints `busy` and then
`15`. The Rust guard borrows the mutex through `h`, so `drop(guard)`
must come before `drop(h)`. A some-lang claim keeps the value alive
independently of the handle that acquired it.

```rust
use std::sync::{Arc, Mutex, TryLockError};

fn main() {
    let h = Arc::new(Mutex::new(10));
    let peer = Arc::clone(&h);
    let mut guard = h.lock().unwrap();
    *guard += 5;
    match peer.try_lock() {
        Err(TryLockError::WouldBlock) => println!("busy"),
        _ => unreachable!(),
    }
    drop(guard);
    drop(h);
    println!("{}", *peer.try_lock().unwrap());
}
```

[Previous chapter](10-tasks.md) · [Next chapter · C Interoperability](11-ffi.md) · [Contents](../SKILL.md)
