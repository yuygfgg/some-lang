# Bounds and floating-point mathematics with `/math`

Use `import /math as m;` for scalar calculations. [`clamp`](#clamp) accepts
integers, floating-point values and types that implement [`PartialOrd`](../prelude/ops.md#partialord).
The floating-point functions accept `f32` and `f64`. Use the same type for
all operands of a call. Constants return `f64`.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Bounds and roots](#bounds-and-roots) | [`abs`](#abs) · [`min`](#min) · [`max`](#max) · [`clamp`](#clamp) · [`sqrt`](#sqrt) · [`cbrt`](#cbrt) · [`hypot`](#hypot) |
| [Powers and logarithms](#powers-and-logarithms) | [`pow`](#pow) · [`exp`](#exp) · [`exp2`](#exp2) · [`ln`](#ln) · [`log2`](#log2) · [`log10`](#log10) |
| [Angles](#angles) | [`sin`](#sin) · [`cos`](#cos) · [`tan`](#tan) · [`asin`](#asin) · [`acos`](#acos) · [`atan`](#atan) · [`atan2`](#atan2) |
| [Rounding](#rounding) | [`floor`](#floor) · [`ceil`](#ceil) · [`round`](#round) · [`trunc`](#trunc) |
| [Classification](#classification) | [`is_nan`](#is_nan) · [`is_finite`](#is_finite) · [`is_infinite`](#is_infinite) · [`signbit`](#signbit) |
| [Constants](#constants) | [`pi`](#pi) · [`tau`](#tau) · [`e`](#e) · [`infinity`](#infinity) · [`nan`](#nan) |

[Standard library](../README.md) · [Interfaces](../../skills/some-lang/references/06-interfaces.md) · [Number conversion](../num/README.md) · [Floating-point output](../fmt/README.md#floating-point-output)

The system math library supplies the floating-point functions. Results can
differ in the last few bits across platforms. Check [`is_finite`](#is_finite)
before converting an untrusted result to an integer. Check that the value
fits the integer type as well.

## Bounds and roots

### `abs`

Get the magnitude of a floating-point value.

`interface<T> fn abs(x: T) -> T;`

**Args**
- `x` — Any floating-point value.

**Returns** — The magnitude. Negative zero becomes positive zero.

### `min`

Choose the smaller operand.

`interface<T> fn min(x: T, y: T) -> T;`

**Args**
- `x` — First value.
- `y` — Second value.

**Returns** — The smaller number. One NaN yields the other operand. Two NaNs yield NaN.

### `max`

Choose the larger operand.

`interface<T> fn max(x: T, y: T) -> T;`

**Args**
- `x` — First value.
- `y` — Second value.

**Returns** — The larger number. One NaN yields the other operand. Two NaNs yield NaN.

### `clamp`

Restrict a value to an inclusive interval.

`fn clamp<T: PartialOrd>(x: T, low: T, high: T) -> T`

**Args**
- `x` — Value to restrict.
- `low` — Inclusive lower bound.
- `high` — Inclusive upper bound.

**Returns** — `low` if `x` is strictly below it, or `high` if `x` is strictly
above it. Otherwise returns `x`. This preserves NaN and the sign of zero.
The function takes ownership of all three values and drops the two it does
not return.

**Failure** — Aborts if `low <= high` is false. The bounds must be in order.
Neither bound can be NaN.

**Example — limit a percentage**

```some-lang
import /fmt as fmt;
import /math as m;

fn main() -> void {
    @(fmt::println) { m::clamp(120, 0, 100) };
}
```

```output
100
```

**Example — compare temperatures for `clamp`**

```some-lang
import /fmt as fmt;
import /math as m;

struct Temperature { celsius: i64; }
impl cmp(a: &Temperature, b: &Temperature) {
    cmp(&(*a).celsius, &(*b).celsius)
}

fn main() -> void {
    let room = Temperature { celsius: 14 };
    let low = Temperature { celsius: 18 };
    let high = Temperature { celsius: 24 };
    let target = m::clamp(room, low, high);
    @(fmt::println) { target.celsius };
}
```

```output
18
```

### `sqrt`

Compute the principal square root.

`interface<T> fn sqrt(x: T) -> T;`

**Args**
- `x` — Value to root.

**Returns** — The square root. Negative inputs yield NaN. Negative zero stays negative.

### `cbrt`

Compute a real cube root.

`interface<T> fn cbrt(x: T) -> T;`

**Args**
- `x` — Any real value.

**Returns** — The cube root with the sign of `x`.

### `hypot`

Compute the length of a two-dimensional vector.

`interface<T> fn hypot(x: T, y: T) -> T;`

**Args**
- `x` — Horizontal component.
- `y` — Vertical component in the same units.

**Returns** — The Euclidean length. The system function avoids undue overflow or underflow in the intermediate squares.

**Example — limit the length of a vector**

```some-lang
import /fmt as fmt;
import /math as m;

fn main() -> void {
    let x: f32 = 3.0;
    let length = m::hypot(x, 4.0);
    @(fmt::println) { m::clamp(length, 0.0, 4.0) };
}
```

```output
4.0
```

## Powers and logarithms

### `pow`

Raise one value to a power.

`interface<T> fn pow(x: T, y: T) -> T;`

**Args**
- `x` — Base.
- `y` — Exponent.

**Returns** — `x` raised to `y`. A finite negative base and a finite noninteger exponent yield NaN.

### `exp`

Compute a natural exponential.

`interface<T> fn exp(x: T) -> T;`

**Args**
- `x` — Exponent.

**Returns** — The value of e raised to `x`.

### `exp2`

Compute a binary exponential.

`interface<T> fn exp2(x: T) -> T;`

**Args**
- `x` — Exponent.

**Returns** — The value of 2 raised to `x`.

### `ln`

Compute a natural logarithm.

`interface<T> fn ln(x: T) -> T;`

**Args**
- `x` — Value in linear units.

**Returns** — The logarithm to base e. Zero yields negative infinity. Negative inputs yield NaN.

### `log2`

Compute a binary logarithm.

`interface<T> fn log2(x: T) -> T;`

**Args**
- `x` — Value in linear units.

**Returns** — The logarithm to base 2. Zero yields negative infinity. Negative inputs yield NaN.

### `log10`

Compute a decimal logarithm.

`interface<T> fn log10(x: T) -> T;`

**Args**
- `x` — Value in linear units.

**Returns** — The logarithm to base 10. Zero yields negative infinity. Negative inputs yield NaN.

**Example — double a quantity five times**

```some-lang
import /fmt as fmt;
import /math as m;

fn main() -> void {
    let amount = 3.0 * m::exp2(5.0);
    @(fmt::println) { amount };
}
```

```output
96.0
```

## Angles

### `sin`

Compute the sine of an angle.

`interface<T> fn sin(x: T) -> T;`

**Args**
- `x` — Angle in radians.

**Returns** — The sine in `[-1, 1]` for finite angles. Infinite angles yield NaN.

### `cos`

Compute the cosine of an angle.

`interface<T> fn cos(x: T) -> T;`

**Args**
- `x` — Angle in radians.

**Returns** — The cosine in `[-1, 1]` for finite angles. Infinite angles yield NaN.

### `tan`

Compute the tangent of an angle.

`interface<T> fn tan(x: T) -> T;`

**Args**
- `x` — Angle in radians.

**Returns** — The tangent. Infinite angles yield NaN.

### `asin`

Compute the principal inverse sine.

`interface<T> fn asin(x: T) -> T;`

**Args**
- `x` — Sine between −1 and 1 inclusive.

**Returns** — An angle from −π/2 to π/2 radians. Inputs outside the interval yield NaN.

### `acos`

Compute the principal inverse cosine.

`interface<T> fn acos(x: T) -> T;`

**Args**
- `x` — Cosine between −1 and 1 inclusive.

**Returns** — An angle from 0 to π radians. Inputs outside the interval yield NaN.

### `atan`

Compute the principal inverse tangent.

`interface<T> fn atan(x: T) -> T;`

**Args**
- `x` — Tangent of an angle.

**Returns** — An angle from −π/2 to π/2 radians.

### `atan2`

Compute the direction of a two-dimensional vector.

`interface<T> fn atan2(y: T, x: T) -> T;`

**Args**
- `y` — Vertical component.
- `x` — Horizontal component in the same units.

**Returns** — An angle from −π to π radians. Both signs determine the quadrant, including the signs of zero.

**Example — find the direction in degrees**

```some-lang
import /fmt as fmt;
import /math as m;

fn main() -> void {
    let radians = m::atan2(1.0, -1.0);
    let degrees = m::round(radians * 180.0 / m::pi());
    @(fmt::println) { degrees };
}
```

```output
135.0
```

## Rounding

### `floor`

Round toward negative infinity.

`interface<T> fn floor(x: T) -> T;`

**Args**
- `x` — Value to round.

**Returns** — The greatest integral value less than or equal to `x`.

### `ceil`

Round toward positive infinity.

`interface<T> fn ceil(x: T) -> T;`

**Args**
- `x` — Value to round.

**Returns** — The least integral value greater than or equal to `x`.

### `round`

Round to the nearest integral value.

`interface<T> fn round(x: T) -> T;`

**Args**
- `x` — Value to round.

**Returns** — The nearest integral value. Ties round away from zero.

### `trunc`

Round toward zero.

`interface<T> fn trunc(x: T) -> T;`

**Args**
- `x` — Value to truncate.

**Returns** — The integral part of `x` with the same sign.

**Example — compare rounding directions**

```some-lang
import /fmt as fmt;
import /math as m;

fn main() -> void {
    @(fmt::println) { "{} {}", m::round(-1.5), m::trunc(-1.5) };
}
```

```output
-2.0 -1.0
```

## Classification

### `is_nan`

Test for a NaN.

`interface<T> fn is_nan(x: T) -> bool;`

**Args**
- `x` — Value to inspect.

**Returns** — `true` for a NaN of either sign.

### `is_finite`

Test for a finite value.

`interface<T> fn is_finite(x: T) -> bool;`

**Args**
- `x` — Value to inspect.

**Returns** — `true` for zero, a subnormal number or a normal number.

### `is_infinite`

Test for an infinity.

`interface<T> fn is_infinite(x: T) -> bool;`

**Args**
- `x` — Value to inspect.

**Returns** — `true` for either infinity.

### `signbit`

Read the sign bit.

`interface<T> fn signbit(x: T) -> bool;`

**Args**
- `x` — Value to inspect.

**Returns** — `true` for a set sign bit, including negative zero and negative NaNs.

**Example — detect an invalid square root**

```some-lang
import /fmt as fmt;
import /math as m;

fn main() -> void {
    if (m::is_nan(m::sqrt(-1.0))) { @(fmt::println) { "outside domain" }; }
}
```

```output
outside domain
```

## Constants

### `pi`

Get the circular constant π.

`fn pi() -> f64`

**Returns** — The nearest `f64` to the ratio of a circle's circumference to its diameter.

### `tau`

Get the angle of one full turn.

`fn tau() -> f64`

**Returns** — The nearest `f64` to 2π radians.

### `e`

Get the base of natural logarithms.

`fn e() -> f64`

**Returns** — The nearest `f64` to Euler's number.

### `infinity`

Get positive infinity.

`fn infinity() -> f64`

**Returns** — The positive `f64` infinity. Apply unary minus for negative infinity.

### `nan`

Get a quiet NaN.

`fn nan() -> f64`

**Returns** — A quiet `f64` NaN. Use [`is_nan`](#is_nan) to test it.

[Quick lookup](#quick-lookup)
