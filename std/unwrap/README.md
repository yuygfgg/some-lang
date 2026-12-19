# Extracting values with `/unwrap`

Import `/unwrap` to consume an `Option` or `Result` and extract its payload.
Use `?` when the caller should receive a recoverable error. A named
noncopyable receiver requires `move`. A copyable receiver can omit it.

## Quick lookup

| Method | [`Option<T>`](#option-methods) | [`Result<T, E>`](#result-methods) |
| --- | --- | --- |
| `.unwrap()` | [`option_unwrap`](#option_unwrap) | [`result_unwrap`](#result_unwrap) |
| `.unwrap_or(value)` | [`option_unwrap_or`](#option_unwrap_or) | [`result_unwrap_or`](#result_unwrap_or) |
| `.unwrap_or_else(f)` | [`option_unwrap_or_else`](#option_unwrap_or_else) | [`result_unwrap_or_else`](#result_unwrap_or_else) |
| `.unwrap_err()` | Unavailable | [`result_unwrap_err`](#result_unwrap_err) |

[Move a payload](#option_unwrap) · [Choose a fallback](#result_unwrap_or_else) · [Standard library](../README.md) · [Error handling](../../skills/some-lang/references/04-results.md)

## Option methods

### `option_unwrap`

Require a present value.

`fn option_unwrap<T>(value: Option<T>) -> T = .unwrap`

**Method** — `(move value).unwrap()`.

**Args**
- `value` — The optional value to consume.

**Returns** — The payload `T` of `Some`.

**Failure** — `None` aborts the entire program.

**Example — transfer a box without cloning it**

```some-lang
import /fmt as fmt;
import /unwrap;

fn main() -> void {
    let pending = Option::Some(boxed(7));
    let item = (move pending).unwrap();
    @(fmt::println) { unbox(move item) };
}
```

```output
7
```

### `option_unwrap_or`

Supply an eager default.

`fn option_unwrap_or<T>(value: Option<T>, fallback: T) -> T = .unwrap_or`

**Method** — `(move value).unwrap_or(fallback)`.

**Args**
- `value` — The optional value to consume.
- `fallback` — A replacement `T` evaluated before the call, even for `Some`.

**Returns** — The payload of `Some`, or `fallback` for `None`. A successful extraction drops
the unused fallback.

`Option::None.unwrap_or(0)` infers the payload type from `0`. Give the receiver a type when the fallback alone is ambiguous.

### `option_unwrap_or_else`

Compute a missing value.

`fn option_unwrap_or_else<T>(value: Option<T>, @fallback: fn() -> T) -> T = .unwrap_or_else`

**Method** — `(move value).unwrap_or_else(fallback)`.

**Args**
- `value` — The optional value to consume.
- `fallback` — A zero-argument callable that constructs a `T`. Its captures are established
  even for `Some`.

**Returns** — The payload of `Some`, or the result of one call to `fallback()` for `None`.

## Result methods

### `result_unwrap`

Require success.

`fn result_unwrap<T, E>(value: Result<T, E>) -> T = .unwrap`

**Method** — `(move value).unwrap()`.

**Args**
- `value` — The result to consume, including its error if present.

**Returns** — The payload `T` of `Ok`. For `Ok(())` this is `()`.

**Failure** — `Err` aborts the program. Use `?` when the caller can handle the error.

### `result_unwrap_err`

Require failure.

`fn result_unwrap_err<T, E>(value: Result<T, E>) -> E = .unwrap_err`

**Method** — `(move value).unwrap_err()`.

**Args** — Same as [`result_unwrap`](#result_unwrap).

**Returns** — The error payload `E` of `Err`.

**Failure** — `Ok` aborts the program, even if its payload is `()`.

### `result_unwrap_or`

Replace any failure with an already evaluated value.

`fn result_unwrap_or<T, E>(value: Result<T, E>, fallback: T) -> T = .unwrap_or`

**Method** — `(move value).unwrap_or(fallback)`.

**Args**
- `value` — The result to consume. The error payload is discarded on failure.
- `fallback` — An eager `T`. The caller evaluates it even when `value` is `Ok`.

**Returns** — The `Ok` payload, or `fallback` for `Err`. The call drops an unused fallback.

### `result_unwrap_or_else`

Recover from a specific error.

`fn result_unwrap_or_else<T, E>(value: Result<T, E>, @fallback: fn(E) -> T) -> T = .unwrap_or_else`

**Method** — `(move value).unwrap_or_else(fallback)`.

**Args**
- `value` — The result to consume.
- `fallback` — A callable that takes ownership of the error `E` and returns a replacement `T`.

**Returns** — The `Ok` payload on success. For `Err(e)`, calls `fallback` once with `e` and
returns its result.

**Example — use a fixed limit and recover from a parse error**

```some-lang
import /fmt as fmt;
import /unwrap;

fn main() -> void {
    let limit: Option<i64> = Option::None;
    let valid = parse_i64("42").unwrap();
    let fallback = parse_i64("bad").unwrap_or_else(|err| -1);
    @(fmt::println) { "{} {} {}", limit.unwrap_or(10), valid, fallback };
}
```

```output
10 42 -1
```

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Error handling](../../skills/some-lang/references/04-results.md)
