# Events and timers with `/wait`

Use an `Event` for one completion, a `Selector` for several possible
completions, or `sleep_ms` for a delay. Import with `import /wait as w;`.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Event lifetime](#event-lifetime) | [`Event`](#event-struct) · [`event`](#event) · [`retain_event`](#retain_event) · [`signal`](#signal) · [`wait`](#wait) |
| [Timers](#timers) | [`after_ms`](#after_ms) · [`sleep_ms`](#sleep_ms) |
| [Select among events](#select-among-events) | [`Selector`](#selector-struct) · [`selector`](#selector) · [`retain_selector`](#retain_selector) · [`add`](#add) · [`select`](#select) · [`cancel`](#cancel) |
| [C interoperability](#c-interoperability) | [`Handle`](#handle-type) · [`with_event_handle`](#with_event_handle) |

[Signal from a child](#wait) · [Standard library](../README.md) · [Asynchronous waiting and concurrency](../../skills/some-lang/references/09-tasks.md)

## Event lifetime

### `Event` struct

One owned reference to a thread-safe completion event. The event moves from pending to ready
once. It stays ready for all future waiters.

**Ownership** — `Event` supports `Send` and `Sync`. `clone(&e)` uses `retain_event`.
Dropping the owner releases one reference.

### `event`

Create a manual completion event.

`fn event() -> Event`

**Returns** — A new pending `Event`. Arrange for a producer to call `signal` before waiting
indefinitely.

### `retain_event`

Give another task independent ownership of the same notification.

`fn retain_event(e: &Event) -> Event`

**Args**
- `e` — A live manual or timer event. All handles observe the same readiness state.

**Returns** — A new owner that observes the same readiness state. Signaling either handle
wakes waiters on both.

### `signal`

Mark completion through any owner.

`fn signal(e: &Event) -> void`

**Args** — Same as [`retain_event`](#retain_event).

**Effect** — Wakes its waiters. Repeated signals keep it ready. Signals do not accumulate a
count.

### `wait`

Wait for one completion.

`fn wait(e: &Event) -> void`

**Args** — Same as [`retain_event`](#retain_event).

**Effect** — Returns immediately for a ready event. Otherwise the task can park until a
signal. Waiting leaves the event ready and yields no child result.

**Example — receive a notification and collect the task result**

```some-lang
import /fmt as fmt;
import /wait as w;

fn main() -> void {
    let done = w::event();
    let sender = clone(&done);
    let child = spawn(|| with (e = move sender) {
        w::signal(&e);
        42
    });
    w::wait(&done);
    let result = join(move child);
    @(fmt::println) { result };
}
```

```output
42
```

The signal wakes the parent. Only [`join`](../prelude/builtins/README.md#join) collects `42`.
A timeout still leaves the obligation to join.

## Timers

### `after_ms`

Create an event that signals after a delay.

`fn after_ms(delay: u32) -> Event`

**Args**
- `delay` — Relative delay in unsigned milliseconds, starting at timer creation.

**Returns** — An `Event` suitable for `wait` or `add`. Zero gives an immediately ready
event. The caller can do other work before waiting.

### `sleep_ms`

Delay the current task with a private timer.

`fn sleep_ms(delay: u32) -> void`

**Args** — Same as [`after_ms`](#after_ms).

**Effect** — Waits for the timer and releases the temporary event. Scheduling can delay
resumption beyond the requested interval.

## Select among events

### `Selector` struct

A shared list of event registrations with a permanent cancellation state. Register all
candidates before a wait. A pending selection observes the events registered when it began.

**Ownership** — `Send` and `Sync` allow cross-task use. Cloning retains the same list.
Dropping a handle releases its reference.

### `selector`

Start a selection list.

`fn selector() -> Selector`

**Returns** — An empty, active selector. An immediate `select` returns `None` until an event
is added.

### `retain_selector`

Share a selector with another owner.

`fn retain_selector(s: &Selector) -> Selector`

**Args**
- `s` — A live selector. All handles share its registrations and cancellation state.

**Returns** — Another handle with the same registration indices and cancellation state.
Equivalent to `clone(s)`.

### `add`

Register an event for future selections.

`fn add(s: &Selector, e: &Event) -> Option<usize>`

**Args**
- `s` — The destination selector.
- `e` — The event to retain. A timer or an already signaled event is valid.

**Returns** — `Some(index)` in registration order starting at zero, or `None` if cancelled.
Each successful call adds a slot, even for a repeated event.

### `select`

Find one ready registration.

`fn select(s: &Selector) -> Option<usize>`

**Args** — Same as [`retain_selector`](#retain_selector).

**Returns** — `Some(index)` using the index from `add`. If several events are already ready,
the earliest registration wins. An empty or cancelled selector yields `None`.

**Repetition** — The winning event remains registered and ready. To await only the others,
build another selector.

### `cancel`

Stop selection through every handle.

`fn cancel(s: &Selector) -> void`

**Args** — Same as [`retain_selector`](#retain_selector).

**Effect** — Wakes pending selectors and makes future `add` and `select` calls return
`None`. Registered events retain their state. Child tasks still require `join`.

To request that a child stop, use [`request_cancel`](../prelude/builtins/README.md#request_cancel).
The request cannot interrupt a pending socket read or write. To bound
that wait, set an [I/O deadline](../io/README.md#io-deadlines) before
the transfer starts.

## C interoperability

### `Handle` type

An opaque C handle for passing a borrowed event across the language boundary. Copying the
handle alone does not extend the event lifetime.

`extern "C" type Handle`

### `with_event_handle`

Lend the native event reference for one synchronous call.

`fn with_event_handle(e: &Event, use_handle: fn(Handle) -> void) -> void`

**Args**
- `e` — The event owner to borrow.
- `use_handle` — A callback invoked once with the underlying `Handle`. It returns `void`.

**Effect** — Calls `use_handle` and ends the loan on return. The event remains owned by the
caller.

**Lifetime** — For deferred notification, retain a native reference during the callback.
Signal it after writing the result. Release it on completion or startup failure.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Asynchronous waiting and concurrency](../../skills/some-lang/references/09-tasks.md)
