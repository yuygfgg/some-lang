# Bounds and floating-point mathematics with `/math`

Use `import /math as m;` for scalar calculations. [`clamp`](#clamp) accepts
integers, floating-point values and types that implement [`PartialOrd`](../prelude/ops.md#partialord).
The floating-point interfaces accept `f32` and `f64`. Use the same type for
all operands of a call. Constants return `f64`. Use [intervals and steps](#intervals-and-steps)
to convert a measurement into a fraction or select an integer setting.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Bounds and roots](#bounds-and-roots) | [`abs`](#abs) · [`min`](#min) · [`max`](#max) · [`clamp`](#clamp) · [`sqrt`](#sqrt) · [`cbrt`](#cbrt) · [`hypot`](#hypot) |
| [Intervals and steps](#intervals-and-steps) | [`unit_fraction`](#unit_fraction) · [`StepRange`](#steprange) · [`nearest_step`](#nearest_step) · [`advance_steps`](#advance_steps) |
| [Powers and logarithms](#powers-and-logarithms) | [`pow`](#pow) · [`exp`](#exp) · [`exp2`](#exp2) · [`ln`](#ln) · [`log2`](#log2) · [`log10`](#log10) |
| [Angles](#angles) | [`sin`](#sin) · [`cos`](#cos) · [`tan`](#tan) · [`asin`](#asin) · [`acos`](#acos) · [`atan`](#atan) · [`atan2`](#atan2) |
| [Rounding](#rounding) | [`floor`](#floor) · [`ceil`](#ceil) · [`round`](#round) · [`trunc`](#trunc) |
| [Classification](#classification) | [`is_nan`](#is_nan) · [`is_finite`](#is_finite) · [`is_infinite`](#is_infinite) · [`signbit`](#signbit) |
| [Constants](#constants) | [`pi`](#pi) · [`tau`](#tau) · [`e`](#e) · [`infinity`](#infinity) · [`nan`](#nan) |

[Standard library](../README.md) · [Numeric types](../../skills/some-lang/references/01-start.md#18-numeric-types-and-conversions) · [Interfaces](../../skills/some-lang/references/06-interfaces.md) · [Number conversion](../num/README.md) · [Floating-point output](../fmt/README.md#floating-point-output)

The floating-point interfaces call the system math library. Results can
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

## Intervals and steps

### `unit_fraction`

Map an interval to the range from zero to one.

`fn unit_fraction(x: f64, low: f64, high: f64) -> f64`

**Args**
- `x` — Position in the same units as the bounds.
- `low` — Finite lower bound.
- `high` — Finite upper bound.

**Returns** — Zero at or below `low` and one at or above `high`.
Between the bounds, the result increases linearly. A NaN position gives
NaN. Equal bounds give zero for every position, including NaN.

**Failure** — Reversed or nonfinite bounds abort the program.

**Example — measure progress from an offset**

```some-lang
import /fmt as fmt;
import /math as m;

fn main() -> void {
    let progress = m::unit_fraction(15.0, 10.0, 30.0);
    @(fmt::println) { (100.0 * progress) as i64 };
}
```

```output
25
```

### `StepRange`

Define integer stops in a closed interval.

`struct StepRange { minimum: i64; maximum: i64; origin: i64; step: i64; }`

- `minimum` — First stop.
- `maximum` — Last stop. Use the same value as `minimum` for a single stop.
- `origin` — Reference point for the evenly spaced stops. Use `minimum`
  to start at the lower bound. The origin can lie outside the interval.
- `step` — Positive distance between successive grid points.

The stops include both endpoints and every value of the form
`origin + k * step` inside the interval for any integer `k`.
The first and last intervals can be shorter than `step`. For example,
the stops from 23 through 78 with origin 0 and step 10 are
23, 30, 40, 50, 60, 70 and 78. Both operations accept the full `i64` range.

### `nearest_step`

Choose the stop closest to a floating-point measurement.

`fn nearest_step(r: StepRange, x: f64) -> Option<i64>`

**Args**
- `r` — [Interval and stops](#steprange) to use.
- `x` — Measurement in the same units as the stops.

**Returns** — `Some(stop)` for a finite measurement. A tie selects the
larger stop. A measurement outside the interval selects the closer endpoint.
NaN and both infinities give `None`.

**Failure** — Reversed bounds or a nonpositive step abort the program.

**Example — round a reading near the first stop**

```some-lang
import /fmt as fmt;
import /math as m;
import /unwrap;

fn main() -> void {
    let r = m::StepRange { minimum: 23, maximum: 78, origin: 0, step: 10 };
    @(fmt::println) { m::nearest_step(r, 26.5).unwrap() };
}
```

```output
30
```

### `advance_steps`

Move a signed number of stops without passing the endpoints.

`fn advance_steps(r: StepRange, x: i64, count: i64) -> i64`

**Args**
- `r` — [Interval and stops](#steprange) to use.
- `x` — Initial value. The function first clamps it to the interval.
- `count` — Positive to move up, negative to move down, or zero to keep
  the clamped value.

**Returns** — The final stop for a nonzero count. From a value between
stops, the first step reaches the next stop in the requested direction.
The result stays at the endpoint when the requested count exceeds the
available steps.

**Failure** — Reversed bounds or a nonpositive step abort the program.

**Example — move down from a short last interval**

```some-lang
import /fmt as fmt;
import /math as m;

fn main() -> void {
    let r = m::StepRange { minimum: 0, maximum: 95, origin: 0, step: 10 };
    @(fmt::println) { m::advance_steps(r, 95, -2) };
}
```

```output
80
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
