# Events and timers with `/wait`

An `Event` starts pending. Calling `signal` makes it permanently ready.
Several tasks can wait on the same event. A signal sent before the wait
is still visible when the waiter arrives.

```some-lang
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
    print_i64(result);
    print("\n");
}
```

```output
42
```

Cloning an event retains the same underlying object. The parent waits for
the signal, then joins the child to collect its return value. Every normal
exit still has to join the task, even after a timeout.

## Waiting for several events

Create a selector with `w::selector()` and register events with
`w::add(&selector, &event)` before waiting. Successful registrations
return `Option::Some(index)` in order, starting at zero.

| Call | Behavior |
| --- | --- |
| `w::select(&selector)` | Wait for a ready event and return its index. An empty or cancelled selector returns `Option::None` |
| `w::cancel(&selector)` | Wake waiters and make future `add` and `select` calls return `Option::None` |
| `w::after_ms(delay)` | Create a timer event. A delay of zero makes it ready immediately |
| `w::sleep_ms(delay)` | Wait for a timer directly. Both delays use `u32` milliseconds |

If several events are already ready, selection favors the earliest
registration. Selection leaves the event ready, so another call may
return the same index. Cancelling a selector affects all its clones.
To ask a child task to stop, use `request_cancel(&child)` and have the
child check `cancel_requested()`.

For a C callback, `w::with_event_handle` lends the handle for the duration
of the callback. A producer that signals later must retain its own
reference before the callback returns and release it after signaling.

[Standard library](../README.md) · [Asynchronous waiting and concurrency](../../skills/some-lang/references/09-tasks.md)
