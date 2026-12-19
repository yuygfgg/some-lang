# Formatted output with `/fmt`

Use `import /fmt as fmt;`. Choose a destination and decide whether the caller
needs to handle write errors. All four line writers accept [the same inputs](#println).

| Expression | Destination | Return type |
| --- | --- | --- |
| `@(fmt::println) { "n={}", n }` | Standard output with a newline | `void` |
| `@(fmt::eprintln) { "n={}", n }` | Standard error with a newline | `void` |
| `@(fmt::try_println) { "n={}", n }` | Standard output with a newline | `Result<void, io::IoError>` |
| `@(fmt::try_eprintln) { "n={}", n }` | Standard error with a newline | `Result<void, io::IoError>` |
| `@(fmt::write_fmt) { &mut out, "n={}", n }` | An existing formatter without a newline | `Result<void, io::IoError>` |

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Formatting expressions](#formatting-expressions) | [`println`](#println) · [`eprintln`](#eprintln) · [`try_println`](#try_println) · [`try_eprintln`](#try_eprintln) · [`write_fmt`](#write_fmt) |
| [Format implementations](#format-implementations) | [`Format`](#format-interface) · [`format`](#format) |
| [Descriptor output](#descriptor-output) | [`Formatter`](#formatter-struct) · [`formatter`](#formatter) · [`write_bytes`](#write_bytes) · [`status`](#status) · [`try_finish_line`](#try_finish_line) · [`finish_line`](#finish_line) |
| [Raw standard output](#raw-standard-output) | [`out::write_bytes`](#outwrite_bytes) · [`out::write_i64`](#outwrite_i64) |
| [Decimal sinks](#decimal-sinks) | [`bytes`](#bytes) · [`write_unsigned`](#write_unsigned) · [`write_signed`](#write_signed) · [`write_decimal`](#write_decimal) |
| [Digit buffers](#digit-buffers) | [`unsigned`](#unsigned) · [`signed`](#signed) |
| [Floating point output](#floating-point-output) | [`write_float`](#write_float) |

[Input forms and examples](#println) · [Handle write errors](#try_println) · [Standard library](../README.md) · [Input, output and pipelines](../../skills/some-lang/references/07-io.md)

## Formatting expressions

The compiler passes the source inside `{ ... }` as `f` to each transformation.
Here `m` refers to [`/meta`](../meta/README.md). Each transformation returns
`Ok(expansion)` or a compile-time `Err(m::Error)`. The results below describe
what the expanded expression does when the program runs.

### `println`

Write to standard output and append one newline.

`fn println(f: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args**

Choose one form for `f`. A leading string literal always selects the format
grammar, even if the call has no other arguments.

| Input | Example inside the braces | Meaning |
| --- | --- | --- |
| Single expression | `count + 1` | Format its value with [`format`](#format) |
| Runtime byte slice | `message` | Write its contents, including braces, literally |
| Fixed string | `"ready"` | Write text without substitutions |
| Empty string | `""` | Write only the newline |
| Format and values | `"{} = {}", name, count` | Insert one value per `{}` in order |
| Escaped braces | `"{{{}}}", count` | Print the value between literal braces |
| Raw format string | `r#"path\{}"#, name` | Preserve backslashes and expand placeholders |

**Returns** — `void` after the line is written. A failed write, including
a failed newline, aborts the program. Use [`try_println`](#try_println) to
handle the error.

**Examples**

```some-lang
import /fmt as fmt;

fn main() -> void {
    let name = "north";
    let count: usize = 3;
    let message = "keep {} as written";
    @(fmt::println) { count + 1 };
    @(fmt::println) { message };
    @(fmt::println) { "ready" };
    @(fmt::println) { "" };
    @(fmt::println) { "{} = {}", name, count };
    @(fmt::println) { "{{{}}}", count };
    @(fmt::println) { r#"path\{}"#, name };
    @(fmt::println) { "{{{} readings={}}}", name, count };
}
```

```output
4
keep {} as written
ready

north = 3
{3}
path\north
{north readings=3}
```

**Checks and evaluation**

Supply at least one expression. Multiple arguments require a literal format
string. Use `{{` and `}}` to write a literal brace in that string. Each `{}`
requires exactly one value with a `Format` implementation.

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

### `eprintln`

Write to standard error and append one newline.

`fn eprintln(f: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args** — Same as [`println`](#println).

**Returns** — `void` on success. A write failure aborts the program.

### `try_println`

Write to standard output and append one newline.

`fn try_println(f: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args** — Same as [`println`](#println).

**Returns** — `Ok(())` on success or `Err(io::IoError)` for the first failed write,
including the newline.

**Example — propagate a write error and send diagnostics to standard error**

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

### `try_eprintln`

Write to standard error and append one newline.

`fn try_eprintln(f: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args** — Same as [`println`](#println).

**Returns** — `Ok(())` on success or `Err(io::IoError)` for the first failed write,
including the newline.

### `write_fmt`

Write through an existing formatter without adding a newline.

`fn write_fmt(f: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args** — Start `f` with the destination of type `&mut Formatter`.
The remaining arguments follow [`println`](#println) exactly.
For example, `@(fmt::write_fmt) { &mut out, "n={}", n }?` writes a label and a number.

**Returns** — The formatter's [`status`](#status), including any earlier failure.
The caller can continue to use the formatter after this call.

## Format implementations

### `Format` interface

A bound for types that implement `format`. Use `T: Format` for a generic value or
`&dyn Format` for a borrowed value with dynamic dispatch.

`interface Format = format`

### `format`

Render one value using its type's formatting implementation.

`interface<T> fn format(value: &T, out: &mut Formatter) -> void`

**Args**
- `value` — Borrow the value to render. Shared references use the target's formatter.
  Integers use decimal. `f32` and `f64` use [floating-point output](#write_float).
  Booleans give `true` or `false`, and `void` gives `()`. A `String` or `&[u8]`
  writes its contents without quotes.
- `out` — Exclusive access to the destination and its accumulated error state.

**Effect** — Appends the representation without a separator or newline. A custom
implementation can call `write_bytes` or nest `write_fmt` on the same formatter.

**Errors** — The operation returns `void`. Read `status` on the destination to retrieve a
write failure.

The [point example](../../examples/println.lang) renders two coordinates in one
placeholder. The outer call can still observe the first error even when a
nested `write_fmt` result is discarded.

[Quick lookup](#quick-lookup)

## Descriptor output

### `Formatter` struct

A writer that holds an `io::Fd` and remembers its first write failure. All nested operations
share that state. It keeps the underlying file borrowed while the descriptor is live.

### `formatter`

Start a formatting session.

`fn formatter(fd: io::Fd) -> Formatter`

**Args**
- `fd` — The target descriptor, for example `io::stdout()` or `io::descriptor(&file)`.

**Returns** — A `Formatter` whose initial `status` is `Ok(())`. Construction sends no bytes.

### `write_bytes`

Write an unformatted byte sequence.

`fn write_bytes(out: &mut Formatter, text: &[u8]) -> void`

**Args**
- `out` — Formatter to update. If it already holds an error, this call skips the write.
- `text` — The exact bytes, including any braces, zeros and line breaks.

**Effect** — Attempts a complete transfer. Stores the first failure in `out`. A prefix may
have reached the stream.

### `status`

Check all writes so far without ending the session.

`fn status(out: &Formatter) -> Result<void, io::IoError>`

**Args**
- `out` — Borrow the formatter whose status to inspect.

**Returns** — `Ok(())` if no error occurred, otherwise `Err(e)` with the first write error.
Reading it does not reset it.

### `try_finish_line`

Append one newline and end the session.

`fn try_finish_line(@out: Formatter) -> Result<void, io::IoError>`

**Args**
- `out` — Formatter to consume, including any stored failure.

**Returns** — `Ok(())` if the line completed. Returns the prior error without writing again,
or the newline write error.

### `finish_line`

End a line when output failure is fatal.

`fn finish_line(out: Formatter) -> void`

**Args** — Same as [`try_finish_line`](#try_finish_line).

**Effect** — Appends one newline if earlier writes succeeded. Releases the formatter.

**Failure** — Aborts on a stored error or a failed newline.

[Quick lookup](#quick-lookup)

## Raw standard output

Use `import /fmt/raw as out;` to write a record in parts. Each call writes
to standard output without adding a separator or a newline. For a complete
line, use [`@(fmt::println)`](#println). For recoverable byte writes, use
[`io::write_all`](../io/README.md#write_all).

### `out::write_bytes`

Write a byte slice to standard output.

`fn write_bytes(text: &[u8]) -> void`

**Args**
- `text` — Bytes to write in order, including any embedded zero bytes.

**Effect** — Waits until all bytes have been written. An empty slice produces
no output. The function borrows the slice for the duration of the call.

**Failure** — A write error or a write that makes no progress aborts the program.

### `out::write_i64`

Write a signed integer to standard output in base ten.

`fn write_i64(value: i64) -> void`

**Args**
- `value` — Integer to write. The full `i64` range is valid.

**Effect** — Writes the decimal digits without padding. A negative value
starts with a minus sign.

**Failure** — A write error or a write that makes no progress aborts the program.

**Example — write a label and a signed reading as one record**

```some-lang
import /fmt/raw as out;

fn main() -> void {
    out::write_bytes("temp=");
    out::write_i64(-7);
    out::write_bytes(" C\n");
}
```

```output
temp=-7 C
```

[Quick lookup](#quick-lookup)

## Decimal sinks

Import `/fmt/decimal` for these operations. They accept a `Formatter` or `Array<u8>`. A
formatter records write errors. An array grows at its end.

### `bytes`

Implement the destination operation for decimal output.

`interface<T> fn bytes(out: &mut T, data: &[u8]) -> void`

**Args**
- `out` — Writable sink of type `T`.
- `data` — The next bytes of the representation to append, in order.

**Effect** — Writes one chunk without adding punctuation. A conversion can send several chunks.

### `write_unsigned`

Append a base-ten unsigned integer.

`fn write_unsigned<T: bytes>(out: &mut T, value: u64) -> void`

**Args**
- `out` — Destination implementing `bytes`.
- `value` — Magnitude from zero through the largest `u64`.

**Effect** — Writes at least one digit without a sign or leading padding.

### `write_signed`

Append a base-ten signed integer.

`fn write_signed<T: bytes>(out: &mut T, value: i64) -> void`

**Args**
- `out` — Destination implementing `bytes`.
- `value` — Any `i64`, including the minimum value.

**Effect** — Writes the magnitude with a minus sign only for negative values.

### `write_decimal`

Format a nonnegative magnitude from decimal components.

`fn write_decimal<T: bytes>(out: &mut T, coefficient: u64, power: i64) -> void`

**Args**
- `out` — Destination implementing `bytes`.
- `coefficient` — Unsigned significand. Supplied trailing zeros participate in the digit count.
- `power` — Decimal exponent. The represented value is `coefficient * 10^power`. Its sum
  with the digit count must fit in `i64`.

**Effect** — Writes fixed notation when the digit count plus `power` is between -4 and 16
inclusive. Other values use a lowercase `e`. Integral fixed output ends in `.0`.

**Example** — `(125, -2)` writes `1.25`. `(1, 2)` writes `100.0`.

[Quick lookup](#quick-lookup)

## Digit buffers

Import `/fmt/digits` for these conversions. Each function fills the buffer from right to
left. A 20-byte slice handles the entire input range. A buffer too small for the actual
spelling causes a runtime failure.

### `unsigned`

Place unsigned decimal digits at the end of a buffer.

`fn unsigned(value: u64, digits: &mut [u8]) -> usize`

**Args**
- `value` — The number to convert. Use `unsigned` for `u64` and `signed` for `i64`.
- `digits` — Writable slice with room for the digits and any sign. Its last byte receives
  the least significant digit.

**Returns** — Start offset of the written suffix. Use `digits[start..]`. Zero occupies one
byte. No terminator is added.

### `signed`

Place signed decimal text at the end of a buffer.

`fn signed(value: i64, digits: &mut [u8]) -> usize`

**Args** — Same as [`unsigned`](#unsigned).

**Returns** — Start offset including the sign. For `-42` in 20 bytes, the result is `17` and
the last three bytes spell `-42`.

[Quick lookup](#quick-lookup)

## Floating point output

Import `/fmt/float` for this entry. The `decimal` qualifier refers to `/fmt/decimal`.

### `write_float`

Write an IEEE floating-point bit pattern in decimal form.

```text
fn write_float<T: decimal::bytes>(
    out: &mut T,
    bits: u64,
    fraction_width: u64,
    exponent_width: u64
) -> void
```

**Args**
- `out` — Sink implementing `decimal::bytes`.
- `bits` — Raw bits from `bit_cast`. For `f32`, widen the resulting `u32` to `u64` with
  zeros in the high bits.
- `fraction_width` — Number of stored fraction bits. Use 23 for `f32` or 52 for `f64`.
- `exponent_width` — Number of exponent bits. Pair 8 with 23, or 11 with 52.

**Effect** — Writes a short round-tripping decimal for finite values. Special spellings
include `0.0`, `-0.0`, `inf`, `-inf` and `NaN`. The function adds no newline.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Input, output and pipelines](../../skills/some-lang/references/07-io.md)
