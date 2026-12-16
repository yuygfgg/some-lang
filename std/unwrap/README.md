# Extracting values with `/unwrap`

Use `import /unwrap;` to call these methods on `Option<T>` and `Result<T, E>`.
Use `unwrap()` only when an absent value or an error must stop the program.
Use `?` to propagate a recoverable error to the caller.

```some-lang
import /unwrap;

fn main() -> void {
    let limit: Option<i64> = Option::None;
    print_i64(limit.unwrap_or(10));
    print(" ");
    print_i64(parse_i64("42").unwrap());
    print(" ");
    print_i64(parse_i64("bad").unwrap_or_else(|err| -1));
    print("\n");
}
```

```output
10 42 -1
```

| Method | `Option<T>` | `Result<T, E>` |
| --- | --- | --- |
| `unwrap()` | Return the `Some` value or abort on `None` | Return the `Ok` value or abort on `Err` |
| `unwrap_or(value)` | Return the `Some` value or `value` | Return the `Ok` value or `value` |
| `unwrap_or_else(f)` | Call `f()` only on `None` | Call `f(error)` only on `Err` |
| `unwrap_err()` | Unavailable | Return the `Err` value or abort on `Ok` |

`unwrap_or` evaluates the fallback even when the receiver contains a value.
`unwrap_or_else` creates the closure at the call site and calls it at most
once. On success it returns the original value. For `Result<void, E>`,
`unwrap()` returns `()` on success.

Each method takes its receiver by value. Use `move` to transfer an existing
noncopyable receiver. A successful call transfers the payload without
cloning it.

```some-lang
import /unwrap;

fn main() -> void {
    let pending = Option::Some(boxed(7));
    let item = (move pending).unwrap();
    print_i64(unbox(move item));
    print("\n");
}
```

```output
7
```

The default can determine a missing payload type. For example,
`Option::None.unwrap_or(0)` and `Result::Err(1).unwrap_or(0)` both return
the integer `0`. If a type parameter remains unknown, use a typed binding
or supply the type arguments on the constructor.

[Standard library](../README.md) · [Error handling](../../skills/some-lang/references/04-results.md)
