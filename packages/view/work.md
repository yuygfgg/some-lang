# Background work and subscriptions

Use `import view;` to return work from an [application update](README.md#application).
A command starts one job. A subscription selects one recurring source.
The runtime moves each result to the UI task. Only the UI task updates the model.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Start a job | [`Command`](#command) · [`none`](#none) · [`perform`](#perform) · [`cancellable`](#cancellable) |
| Stop a job | [`Cancellation`](#cancellation-struct) · [`cancellation`](#cancellation) · [`stopped`](#stopped) · [`wait_cancelled`](#wait_cancelled) |
| Select a source | [`Subscription`](#subscription) · [`no_subscription`](#no_subscription) · [`every`](#every) · [`watch`](#watch) |
| Runtime | [`.subscription`](README.md#subscription) · [`.subscriptions`](README.md#subscriptions) · [Tasks](../../skills/some-lang/references/10-tasks.md) · [Wait events](../../std/wait/README.md) |

The examples use `import /wait as wait;`. The runtime owns a task group
on the UI worker. A job owns its inputs. Do not retain a borrow of the
model in a job. Use a document ID or a request ID in the result if the
model can change before delivery.

## Single requests

### `Command`

Describe the work for one update.

`enum Command<M> { None, Perform(fn(&Cancellation) -> M) }`

- `None` — Start no work.
- `Perform(job)` — Run the owned callback once on the worker pool.

The runtime starts the job after the update returns. It queues the result
and wakes the UI task. A platform event can arrive before the result.
Closing the application retires outstanding delivery and requests cancellation.
The UI task waits for its children before it releases the backend.

### `none`

Finish an update without starting a task.

`fn none<M>() -> Command<M>`

**Returns** — `Command::None`. An application that never starts work can
give its update function the result type `void`.

### `perform`

Load a value on a worker and convert the result to a message.

`fn perform<A, M>(load: fn() -> A, convert: fn(A) -> M) -> Command<M>`

**Args**
- `load` — Owned work function. Give blocking operations finite timeouts.
- `convert` — Consume the result on the same worker.

**Returns** — A command that sends one message. Return a `Result` from
`load` to make failures visible to the model. Completion order can differ
from request order.

### `cancellable`

Give a worker access to the application's shutdown event.

`fn cancellable<A, M>(load: fn(&Cancellation) -> A, convert: fn(A) -> M) -> Command<M>`

**Args**
- `load` — Owned worker function. Observe the borrowed token between steps or waits.
- `convert` — Convert the worker result to the application message.

**Returns** — A command. The runtime ignores results that arrive after
the queue closes. Cancellation cannot interrupt an external call that
is already blocking.

### Example — Test an update without a window

The test runs the job directly to verify its message conversion.
The [Qt integration test](../../examples/gui/tests/jobs.lang) runs the
same pattern on a worker and waits for the completed frame.

```some-lang
import view;
import /wait as wait;
import /fmt/raw as out;

enum Msg { Start, Done(Box<i64>) }
fn load() -> Box<i64> { boxed(42) }
fn done(n: Box<i64>) -> Msg { Msg::Done(move n) }

fn update(value: &mut i64, msg: Msg) -> Command<Msg> {
    match (move msg) {
        Msg::Start => perform(load, done),
        Msg::Done(n) => { *value = unbox(move n); none() },
    }
}

fn main() -> void {
    let @value = 0;
    match (update(&mut value, Msg::Start)) {
        Command::Perform(@job) => {
            let token = cancellation(wait::event());
            let result = job(&token);
            let _ = update(&mut value, move result);
        },
        _ => abort(),
    }
    out::write_i64(value);
    out::write_bytes("\n");
}
```

```output
42
```

## Cancellation

### `Cancellation` struct

Own a reference to a one-shot stop event.

`struct Cancellation { private stop: wait::Event; }`

The worker borrows its token. Only the source owner should signal the event.

### `cancellation`

Wrap an event for a worker or a test.

`fn cancellation(stop: wait::Event) -> Cancellation`

**Args** — `stop` is the owned event. Retain another handle before the call
if the test needs to signal it.

**Returns** — A token that keeps the event alive.

### `stopped`

Borrow the event to combine cancellation with other waits.

`fn stopped(cancel: &Cancellation) -> &wait::Event`

**Args** — `cancel` is the worker's token.

**Returns** — The event for use with [`wait::add`](../../std/wait/README.md#add).

### `wait_cancelled`

Wait for cancellation or a timeout.

`fn wait_cancelled(cancel: &Cancellation, delay_ms: u32) -> bool`

**Args**
- `cancel` — Token to observe.
- `delay_ms` — Maximum wait in milliseconds.

**Returns** — `true` if the stop event wins, `false` if the timer wins.
An already signalled stop event has priority.

### Example — Interrupt a delay

```some-lang
import view;
import /wait as wait;
import /fmt/raw as out;

fn main() -> void {
    let stop = wait::event();
    let token = cancellation(clone(&stop));
    wait::signal(&stop);
    if (wait_cancelled(&token, 1000)) { out::write_bytes("stopped\n"); }
}
```

```output
stopped
```

## Recurring input

### `Subscription`

Describe one application event source.

`enum Subscription<M> { None, Timer(i64, u32, fn(u64) -> M), Reader(i64, fn(&Cancellation) -> Option<M>) }`

- `None` — No source. The runtime ignores this entry.
- `Timer(id, period, tick)` — A stable ID, a positive period in milliseconds
  and a callback that maps monotonic time to a message.
- `Reader(id, read)` — A stable ID and a stateful worker callback.

Use [`.subscription`](README.md#subscription) for one description.
Use [`.subscriptions`](README.md#subscriptions) for an array. The runtime
evaluates the function at startup and after each message. Timers and
readers share one ID space. An ID can be any `i64`, including zero.
Replacing a timer with a reader of the same ID retires the timer.

### `no_subscription`

Return an inactive description.

`fn no_subscription<M>() -> Subscription<M>`

**Returns** — An inactive description. A pending platform wake can still
arrive. The removed subscription produces no further messages.

### `every`

Request periodic messages on the UI task.

`fn every<M>(id: i64, period_ms: u32, tick: fn(u64) -> M) -> Subscription<M>`

**Args**
- `id` — Stable timer ID.
- `period_ms` — Positive period in milliseconds.
- `tick` — A short callback. It receives the actual monotonic time in milliseconds.

**Returns** — A timer description. The first tick follows one full period.
Keeping the ID and period preserves the schedule and refreshes the callback.
A late wake produces one message and skips missed periods.

**Failure** — A zero period aborts construction. Use `no_subscription()`
to stop the timer.

### Example — Advance a simulated clock

```some-lang
import view;
import view/headless as h;
import view/platform as p;
import /fmt/raw as out;
import /unwrap;

fn boot() -> i64 { 0 }
fn tick(now: u64) -> i64 { 1 }
fn source(n: &i64) -> Subscription<i64> { every(7, 100, tick) }
fn update(n: &mut i64, step: i64) -> void { *n += step; }
fn screen(n: &i64) -> View<i64> { text("Timer").into_view() }

fn main() -> void {
    let @close = p::event(13);
    close.input.time_ms = 250;
    let b = h::backend([move close]);
    let n = application(boot, update, screen).subscription(source).run_model(&b).unwrap();
    out::write_i64(n);
    out::write_bytes("\n");
}
```

```output
2
```

### Example — Combine timers

The runtime serves the earliest due timer. Equal deadlines use the current
declaration order. After each message the runtime evaluates the source
function again. A removed timer cannot fire during the same wake.

```some-lang
import view;
import view/headless as h;
import view/platform as p;
import /fmt/raw as out;
import /unwrap;

fn boot() -> i64 { 0 }
fn one(now: u64) -> i64 { 1 }
fn two(now: u64) -> i64 { 2 }
fn sources(n: &i64) -> Array<Subscription<i64>> {
    [every(7, 100, one), every(8, 200, two)]
}
fn update(n: &mut i64, digit: i64) -> void { *n = *n * 10 + digit; }
fn screen(n: &i64) -> View<i64> { text("Timers").into_view() }

fn main() -> void {
    let @close = p::event(13);
    close.input.time_ms = 250;
    let b = h::backend([move close]);
    let n = application(boot, update, screen).subscriptions(sources).run_model(&b).unwrap();
    out::write_i64(n);
    out::write_bytes("\n");
}
```

```output
112
```

### `watch`

Run a stateful reader until it ends, its identity changes or the application closes.

`fn watch<M>(id: i64, read: fn(&Cancellation) -> Option<M>) -> Subscription<M>`

**Args**
- `id` — Source identity. Include the document or directory identity if it
  affects the reader. Change the ID to restart a completed source.
- `read` — Return `Some(message)` for the next event or `None` at end of
  input. Observe cancellation during blocking waits.

**Returns** — A reader description. The runtime keeps the original
callback and its captured state while the ID remains active. The reader
waits for the UI task to take each queued message before producing the
next one. A replacement signals the previous reader and rejects its late
messages, even if the application reuses the previous ID.

### Example — Keep a cursor in the reader

The [window test](../../examples/gui/tests/subscription.lang) verifies
that a rebuild preserves this cursor.

```some-lang
import view;
import /fmt/raw as out;
import /wait as wait;

fn source() -> Subscription<i64> {
    watch(7, |cancel| with (n = 0) {
        if (n == 2) { return Option::None; }
        n += 1;
        Option::Some(n)
    })
}

fn main() -> void {
    let reader = source();
    let token = cancellation(wait::event());
    match (move reader) {
        Subscription::Reader(id, @next) => {
            while (true) {
                match (next(&token)) {
                    Option::Some(n) => out::write_i64(n),
                    Option::None => { break; },
                }
            }
        },
        _ => abort(),
    }
    out::write_bytes("\n");
}
```

```output
12
```
