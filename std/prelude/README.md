# The prelude and `/clone`

Every module can use `Option`, `Result`, `Array`, `Box`, `next` and the other
[built-in declarations](builtins/README.md). The standard library also
provides `clone`, `Clone`, `print` and `print_i64` without an import.

## Cloning an owned value

Use `clone(&value)` or `value.clone()` to keep the original available.
If a local function has the same name, import `/clone` under an alias.

```some-lang
import /clone as copying;

fn main() -> void {
    let original: Array<i64> = [3, 5];
    let @copy = copying::clone(&original);
    copy[0] = 9;
    print_i64(original[0]);
    print(" ");
    print_i64(copy[0]);
    print("\n");
}
```

```output
3 9
```

What the clone shares depends on the value.

| Value | Result of cloning |
| --- | --- |
| `T: Copy` | An ordinary copy. A copied shared reference still borrows its original target |
| `Array<T>` or `Box<T>` | A new allocation with cloned contents |
| `Option<T>` or `Result<T, E>` | The same variant with its active payload cloned |
| `Shared<T>` | Another handle to the same allocation |

The container implementations require the component types to support
`Clone`. A generic function that needs an independent value can use
`T: Clone` and call `clone`. For a user-defined type, implement the
[clone operation](clone.lang) in the package that defines the type.

## Printing

[`print(data)` and `print_i64(n)`](output.lang) write bytes or a decimal
integer to standard output. Neither adds a newline. A write failure aborts
the program. Use [`/io`](../io/README.md) to handle write errors or
[`/fmt`](../fmt/README.md) to format several values in one call.

[Standard library](../README.md) · [Ownership and borrowing](../../skills/some-lang/references/02-ownership.md)
