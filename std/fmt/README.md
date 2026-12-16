# Formatted output with `/fmt`

Pass a single value directly, as in `@(fmt::println) { count }`. To specify
a layout, use a string literal followed by one expression for each placeholder.
The compiler checks the braces and the argument count during
[expansion](../meta/README.md). It then checks the formatting implementation
for each value.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let station = "north";
    let count: usize = 3;
    @(fmt::println) { "{{{} readings={}}}", station, count };
}
```

```output
{north readings=3}
```

## Values and format strings

All five transformations use the same format rules. For `write_fmt`, pass
the destination first. A leading string literal always selects formatted output.
A single expression of any other kind prints its value. For example,
`@(fmt::write_fmt) { &mut out, count + 1 }?` writes one number and propagates
any write error.

- Write `{}` to insert the next value. Write `{{` and `}}` to print literal braces.
- Use an ordinary or raw string literal for the format.
- Pass runtime text directly, as in `@(fmt::println) { text }`.
  Braces in `text` print unchanged.
- Omit the values for a line of fixed text, as in `@(fmt::println) { "ready" }`.

Run `some-lang check main.lang` to locate an invalid brace, a placeholder
without a value, or an unused argument. For example, the following call
reports `expected 2, got 1` at the second placeholder.

```some-lang error=S001
import /fmt as fmt;

fn main() -> void {
    @(fmt::println) { "{} {}", 7 };
}
```

The generated code evaluates expressions once, from left to right, before
the first write. It borrows variables, fields, indexed elements and
dereferenced values. It stores other results in local variables. You can
pass an owned `String` directly and use it again after the call.

## Choosing a destination and handling errors

| Expression | Destination | Return type |
| --- | --- | --- |
| `@(fmt::println) { "n={}", n }` | Standard output with a newline | `void` |
| `@(fmt::eprintln) { "n={}", n }` | Standard error with a newline | `void` |
| `@(fmt::try_println) { "n={}", n }` | Standard output with a newline | `Result<void, io::IoError>` |
| `@(fmt::try_eprintln) { "n={}", n }` | Standard error with a newline | `Result<void, io::IoError>` |
| `@(fmt::write_fmt) { &mut out, "n={}", n }` | An existing formatter without a newline | `Result<void, io::IoError>` |

`println` and `eprintln` abort the program if a write fails. Use
`try_println` or `try_eprintln` to handle the error. For example, a consumer
can close a pipe before the producer finishes. The following program returns
the first error to `main` and reports it on standard error.

```some-lang
import /fmt as fmt;
import /io as io;

fn report(n: i64) -> Result<void, io::IoError> {
    @(fmt::try_println) { "count={}", n }?;
    @(fmt::try_println) { "done" }
}

fn main() -> void {
    match (report(3)) {
        Result::Ok(()) => {},
        Result::Err(_) => { let _ = @(fmt::try_eprintln) { "output failed" }; },
    }
}
```

```output
count=3
done
```

Here `let _ =` explicitly ignores a failure to write the diagnostic.

Create a formatter with `fmt::formatter(fd)` using a descriptor from
[`/io`](../io/README.md).
The formatter retains the first write error and skips later writes. After
writing raw bytes with `fmt::write_bytes(&mut out, data)`, check
`fmt::status(&out)`.

## Formatting a type

The library supports integers, `f32`, `f64`, `bool`, `void`, byte slices
and [`String`](../string/README.md). To add a type, implement
`fmt::format(value: &T, out: &mut fmt::Formatter)`. Write to the supplied
formatter so nested output uses the same destination and error state.
The [point example](../../examples/println.lang) formats two coordinates
inside one placeholder. Its `format` implementation uses `let _ =` on the
nested `write_fmt` call. The outer operation still sees the first error
because both operations share the formatter.

[Standard library](../README.md) · [Input, output and pipelines](../../skills/some-lang/references/07-io.md)
