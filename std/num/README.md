# Numbers with `/num`

Read decimal values and convert integers between bases. Use `import /num as n;`.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Decimal input](#decimal-input) | [`parse`](#parse) · [`from_decimal`](#from_decimal) · [`Error`](#error-enum) |
| [Integer bases](#integer-bases) | [`parse_radix`](#parse_radix) · [`from_radix`](#from_radix) · [`format_radix`](#format_radix) |
| [Type ranges](#type-ranges) | [`limits`](#limits) |

[Standard library](../README.md) · [Generic functions](../../skills/some-lang/references/06-interfaces.md) · [Decimal output](../fmt/README.md#decimal-sinks) · [JSON numbers](../json/README.md#wire-representation)

## Decimal input

### `Error` enum

Identify the cause of a failed number conversion.

`enum Error { Invalid, InvalidRadix, OutOfRange }`

**Variants**
- `Invalid` — The text is empty, lacks digits or contains a byte outside the accepted syntax.
- `InvalidRadix` — The base is below 2 or above 36.
- `OutOfRange` — The magnitude exceeds the integer limit or rounds to a floating-point infinity.

### `parse`

Parse a complete decimal byte slice as the specified type.

`fn parse<T: from_decimal>(text: &[u8]) -> Result<T, Error>`

**Args**
- `text` — ASCII decimal digits with an optional leading `+`. Signed integers
  and floats also accept `-`. Floats permit one decimal point and an optional
  `e` or `E` exponent with a sign and at least one digit. The mantissa needs
  at least one digit. Both `.25` and `1.` are valid.

**Returns** — The value in `T`. Standard implementations cover `i8` through
`i64`, `u8` through `u64`, `usize`, `f32` and `f64`. Floating-point conversion
rounds to the nearest representable value in the target precision. A tie
selects the even significand. Underflow can produce a signed zero.

**Errors** — [`Invalid`](#error-enum) for invalid syntax, including spaces,
separators, `NaN` and `inf`. Unsigned integers reject `-0`.
`OutOfRange` for overflow.

**Example — read a count and a measurement**

```some-lang
import /fmt as fmt;
import /num as n;
import /unwrap;

fn main() -> void {
    let count = n::parse::<u16>("+004").unwrap();
    let value = n::parse::<f32>(".25e2").unwrap();
    @(fmt::println) { (count as f32) * value };
}
```

```output
100.0
```

### `from_decimal`

Select the decimal parser from the expected result type.

`interface<T> fn from_decimal(text: &[u8]) -> Result<T, Error>;`

**Args**
- `text` — A complete decimal token as in [`parse`](#parse).

**Returns** — The same result as `parse::<T>(text)`.
Types with [`from_radix`](#from_radix) use base 10 automatically.

**Errors** — [`Invalid` or `OutOfRange`](#error-enum) for standard numeric types.

## Integer bases

### `parse_radix`

Read an integer in a chosen base.

`fn parse_radix<T: from_radix>(text: &[u8], radix: u8) -> Result<T, Error>`

**Args**
- `text` — An optional sign and at least one digit. Letters `a` through `z`
  and `A` through `Z` represent 10 through 35. Omit base prefixes.
- `radix` — Base from 2 through 36.

**Returns** — The integer in `T`. Signed types accept either sign.
Unsigned types accept only a leading `+`.

**Errors** — `InvalidRadix` for an unsupported base. `Invalid` for a malformed
integer or a digit outside the base. `OutOfRange` for integer overflow.

### `from_radix`

Select the integer parser from the expected result type.

`interface<T> fn from_radix(text: &[u8], radix: u8) -> Result<T, Error>;`

**Args**
- `text` — Integer bytes as in [`parse_radix`](#parse_radix).
- `radix` — Base from 2 through 36.

**Returns** — The same result as `parse_radix::<T>(text, radix)`.

**Errors** — Same as [`parse_radix`](#parse_radix).

### `format_radix`

Write the shortest digit sequence for an integer in a chosen base.

`interface<T> fn format_radix(value: T, radix: u8) -> Result<Array<u8>, Error>;`

**Args**
- `value` — Any standard signed or unsigned integer, including `usize`.
- `radix` — Base from 2 through 36.

**Returns** — An owned ASCII array. Letters use lowercase.
Negative values have a leading `-`. Zero produces `"0"`.

**Errors** — `InvalidRadix` for an unsupported base.

**Example — convert hexadecimal to binary**

```some-lang
import /fmt as fmt;
import /num as n;
import /unwrap;

fn main() -> void {
    let x = n::parse_radix::<i16>("-2A", 16).unwrap();
    let digits = n::format_radix(x, 2).unwrap();
    @(fmt::println) { &digits[..] };
}
```

```output
-101010
```

## Type ranges

### `limits`

Get the inclusive finite bounds of the expected numeric type.

`interface<T> fn limits() -> (T, T);`

**Returns** — The lowest and highest finite values of `T`. The standard
implementations cover the same types as [`parse`](#parse).

**Example — check a wider input before narrowing**

```some-lang
import /fmt as fmt;
import /num as n;
import /unwrap;

fn main() -> void {
    let bounds: (u8, u8) = n::limits();
    let input: Result<u16, n::Error> = n::from_decimal("256");
    if (input.unwrap() > (bounds.1 as u16)) { @(fmt::println) { "too large" }; }
}
```

```output
too large
```

[Quick lookup](#quick-lookup)
