# Wall time and elapsed time with `/time`

Use `import /time as time;` for Unix timestamps and interval measurements.
Use [`/wait`](../wait/README.md#timers) to delay a task.
Use [`/io`](../io/README.md#io-deadlines) to limit a socket wait.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Unix timestamps](#unix-timestamps) | [`unix_seconds`](#unix_seconds) · [`unix_ms`](#unix_ms) |
| [Elapsed time](#elapsed-time) | [`Instant`](#instant-struct) · [`now`](#now) · [`elapsed_ns`](#elapsed_ns) |

[Standard library](../README.md) · [Asynchronous waiting and concurrency](../../skills/some-lang/references/10-tasks.md)

## Unix timestamps

The system clock can move forward or backward. Use a Unix timestamp to
record when an event occurred. Use an [`Instant`](#instant-struct) to time work.

### `unix_seconds`

Read the system clock in whole seconds.

`fn unix_seconds() -> i64`

**Returns** — Seconds since 1970-01-01 00:00:00 UTC, rounded down.

### `unix_ms`

Read the system clock in milliseconds.

`fn unix_ms() -> i64`

**Returns** — Milliseconds since 1970-01-01 00:00:00 UTC, rounded down.
Times before the epoch have negative values.

**Example — compare an expiration time in seconds with a timestamp in milliseconds**

```some-lang
import /fmt as fmt;
import /time as time;

fn main() -> void {
    let expires = time::unix_seconds() + 3600;
    if (time::unix_ms() < expires * 1000) { @(fmt::println) { "valid" }; }
}
```

```output
valid
```

[Quick lookup](#quick-lookup)

## Elapsed time

### `Instant` struct

A copyable reading of the monotonic clock with a private origin.
Use [`now`](#now) to create one. Do not store an instant in a file or
send it to another machine.

### `now`

Record a starting point for a measurement.

`fn now() -> Instant`

**Returns** — The current monotonic clock reading. Changes to the wall
clock do not change this measurement. The clock excludes system sleep.

### `elapsed_ns`

Measure the time since a starting point.

`fn elapsed_ns(start: Instant) -> u64`

**Args**
- `start` — A reading from [`now`](#now) in this process.

**Returns** — Elapsed nanoseconds, including time spent waiting for
other tasks. Two readings within one clock tick can give zero.

**Example — measure a timer wait**

```some-lang
import /fmt as fmt;
import /time as time;
import /wait as wait;

fn main() -> void {
    let started = time::now();
    wait::sleep_ms(10);
    if (time::elapsed_ns(started) > 0) { @(fmt::println) { "timer completed" }; }
}
```

```output
timer completed
```

[Quick lookup](#quick-lookup)
