# Reproducible samples with `/random`

Create a seeded stream for simulation, tests or shuffling. Use
`import /random as r;`. These samples are predictable. Use
[`/crypto`](../crypto/README.md#random_bytes) for keys and secrets.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [State](#state) | [`Random`](#random-struct) · [`seed`](#seed) |
| [Samples](#samples) | [`next_u32`](#next_u32) · [`next_u64`](#next_u64) · [`unit`](#unit) · [`range`](#range) |
| [Shuffling](#shuffling) | [`shuffle`](#shuffle) |

[Standard library](../README.md) · [Exclusive borrows](../../skills/some-lang/references/02-ownership.md) · [Array operations](../algorithm/README.md)

## State

### `Random` struct

Hold four private 64-bit words for one [xoshiro256++ 1.0](https://prng.di.unimi.it/xoshiro256plusplus.c) stream.

Copying the state creates an independent stream at the same position.
Pass `&mut rng` to advance the original stream. The module has no shared
generator.

### `seed`

Start a reproducible stream.

`fn seed(value: u64) -> Random`

**Args**
- `value` — Any 64-bit unsigned integer, including zero.

**Returns** — A new state initialized with four consecutive SplitMix64
outputs. Equal seeds and equal sequences of calls give equal results.
This version changes the sequence produced by the earlier `xoshiro128**`
implementation. Record the generator version with any saved seed.

## Samples

### `next_u32`

Draw one 32-bit unsigned integer.

`fn next_u32(rng: &mut Random) -> u32`

**Args**
- `rng` — State to advance by one step.

**Returns** — The high 32 bits of the next 64-bit output. The stream discards the low 32 bits.

### `next_u64`

Draw one 64-bit unsigned integer.

`fn next_u64(rng: &mut Random) -> u64`

**Args**
- `rng` — State to advance by one step.

**Returns** — The full 64-bit output for one step, in the range 0 through 2⁶⁴ − 1.

### `unit`

Draw a floating-point sample from the half-open interval `[0, 1)`.

`fn unit(rng: &mut Random) -> f64`

**Args**
- `rng` — State to advance by one step.

**Returns** — A multiple of 2⁻⁵³. Zero is possible. One is excluded.

**Example — replay a sample**

```some-lang
import /fmt as fmt;
import /random as r;

fn main() -> void {
    let @first = r::seed(42);
    let @second = first;
    if (r::unit(&mut first) == r::unit(&mut second)) {
        @(fmt::println) { "same sample" };
    }
}
```

```output
same sample
```

### `range`

Draw an integer in a half-open interval without modulo bias.

`fn range(rng: &mut Random, low: u64, high: u64) -> Option<u64>`

**Args**
- `rng` — State to advance. Rejection sampling can use multiple draws.
- `low` — Inclusive lower bound.
- `high` — Exclusive upper bound.

**Returns** — `Some(value)` with `low <= value < high`. If `low >= high`,
returns `None` and leaves the stream unchanged.

**Example — roll a six-sided die**

```some-lang
import /fmt as fmt;
import /random as r;
import /unwrap;

fn main() -> void {
    let @rng = r::seed(42);
    let roll = r::range(&mut rng, 1, 7).unwrap();
    @(fmt::println) { roll };
}
```

```output
2
```

## Shuffling

### `shuffle`

Apply a Fisher–Yates shuffle to a writable slice.

`fn shuffle<T: algorithm::swap>(rng: &mut Random, data: &mut [T]) -> void`

**Args**
- `rng` — State for the index draws.
- `data` — Slice of elements that [`swap`](../algorithm/README.md#swap)
  can exchange. The caller keeps the storage. Elements can own values such
  as `Box<i64>`. The checker can reject noncopyable elements with
  references or task completion obligations.

**Effect** — Reorders elements in place. Empty and one-element slices
leave the stream unchanged.

**Example — shuffle four letters**

```some-lang
import /fmt as fmt;
import /random as r;

fn main() -> void {
    let @rng = r::seed(42);
    let @letters: [u8; 4] = [97, 98, 99, 100];
    r::shuffle(&mut rng, &mut letters[..]);
    @(fmt::println) { &letters[..] };
}
```

```output
bacd
```

[Quick lookup](#quick-lookup)
