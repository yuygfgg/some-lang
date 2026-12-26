# Image filters and masks

Use `import view/effects as fx;` to build a one-dimensional filter kernel,
a two-dimensional opacity mask, or a kernel with a mask that controls its
strength. Add `import view;` to apply an effect to a [view](builders.md).

## Quick lookup

| Topic | Reference |
| --- | --- |
| Own an effect | [`Effect`](#effect-struct) · [`clone`](#clone) · [`has_kernel`](#has_kernel) |
| Choose a blur | [`gaussian`](#gaussian) · [`box_blur`](#box_blur) · [`triangle`](#triangle) |
| Define a kernel | [`separable`](#separable) · [`profile`](#profile) · [Device sampling](#device-sampling) |
| Vary filter strength | [`mask`](#mask) · [`mask_grid`](#mask_grid) · [Mask coordinates](#mask-coordinates) |
| Fade a group | [`opacity`](#opacity) · [`opacity_grid`](#opacity_grid) |
| Draw a scene | [`record`](#record) · [Drawing operations](platform/README.md#drawing-operations) |

Use [`.backdrop_filter(...)`](builders.md#backdrop_filter) to filter earlier
pixels behind a control. Use [`.filter(...)`](builders.md#filter) to process
the control and its children as one group. See the
[Qt renderer](qt/README.md#scene-submission) and the
[closure tutorial](../../skills/some-lang/references/05-iteration.md).
Run [Frost](../../examples/gui_carousel/README.md#compare-filters-in-frost)
to compare the profiles and vary the filter strength.

## Ownership

### `Effect` struct

Own the sampled data for one effect.

`struct Effect`

All fields are private. The value stores a logical radius, kernel weights,
mask dimensions and opacity samples. The constructors call the supplied
functions on the calling task before they return. The functions can borrow
local data during sampling. The effect retains only numbers.

A builder takes ownership of each effect. The UI task records the samples
in the scene. The Qt window thread uses the CPU to filter pixels. The
window thread never calls the sampling functions. The [headless backend](headless/README.md)
records the scene for inspection.

### `clone`

Copy an effect and its sample arrays.

`impl clone(e: &Effect) -> Effect`

**Args**
- `e` — Effect to borrow.

**Returns** — An independent copy. Use the [prelude operation](../../std/prelude/README.md#clone)
`clone(&effect)` to reuse a profile with different masks. Cloning does
not repeat the sampling calls.

### `has_kernel`

Check whether an effect contains a convolution kernel.

`fn has_kernel(effect: &Effect) -> bool`

**Args**
- `effect` — Effect to inspect.

**Returns** — True for a kernel with or without a mask. False for an
opacity mask alone. A backdrop requires a kernel. The backdrop builder
aborts if the effect has none.

## Blur profiles

### `gaussian`

Create a Gaussian blur with a radius of three standard deviations.

`fn gaussian(sigma: f64) -> Effect`

**Args**
- `sigma` — Positive finite standard deviation in logical units.

**Returns** — A [separable kernel](#separable) with 129 samples. At
normalized distance `d`, the weight is `exp(-4.5 * d * d)`.

**Failure** — The constructor aborts if `3 * sigma` is nonpositive or
nonfinite. The [device limit](#device-sampling) applies to this radius.

**Example — Fade a backdrop from top to bottom**

The mask varies the blur behind the label. The label stays sharp.
The program builds the panel and prints the number of backdrop filters.

```some-lang
import /fmt as fmt;
import view;
import view/effects as fx;

fn fade(x: f64, y: f64) -> f64 { 1.0 - y }

fn main() -> void {
    let label: View<i64> = text("Notes").into_view();
    let panel = container(move label)
        .backdrop_filter(fx::gaussian(3.0).mask(fade))
        .fill(0x44ffffff).into_view();
    @(fmt::println) { len(&panel.root.settings.backdrops[..]) };
}
```

```output
1
```

### `box_blur`

Give every sample in the kernel the same weight.

`fn box_blur(radius: f64) -> Effect`

**Args**
- `radius` — Positive finite distance from the center in logical units.

**Returns** — A profile with two equal endpoint weights.

**Failure** — An invalid radius aborts construction. See [device sampling](#device-sampling).

### `triangle`

Decrease the weight linearly from the center to the edge.

`fn triangle(radius: f64) -> Effect`

**Args**
- `radius` — Positive finite distance from the center in logical units.

**Returns** — A two-sample profile with center weight 1 and edge weight 0.

**Failure** — An invalid radius aborts construction. See [device sampling](#device-sampling).

## Custom kernels

### `separable`

Sample a custom weight function at the default resolution.

`fn separable(radius: f64, weight: fn(f64) -> f64) -> Effect`

**Args**
- `radius` — Positive finite distance from the center in logical units.
- `weight` — Owned function of normalized distance from 0 through 1.
  Return finite nonnegative weights with at least one positive sample.

**Returns** — The same effect as [`profile`](#profile) with 129 samples.
Qt applies the same symmetric kernel horizontally and vertically.

**Failure** — The same construction and rendering limits as [`profile`](#profile) apply.

### `profile`

Sample a custom weight function at a specified resolution.

`fn profile(radius: f64, count: usize, @weight: fn(f64) -> f64) -> Effect`

**Args**
- `radius` — Positive finite distance from the center in logical units.
- `count` — Number of samples, from 2 through 513.
- `weight` — Owned function. The constructor calls it in order at
  `i / (count - 1)` for each index `i`. Zero is the center. One is the edge.

**Returns** — A kernel with each sample divided by the largest weight.
The stored peak is 1. A larger `count` gives the renderer more points
for interpolation. The radius determines how many pixels the filter reads.

**Failure** — The constructor aborts for an invalid radius or count,
a negative or nonfinite weight, or an all-zero profile. Qt also checks
the weights at the actual [device sampling](#device-sampling) positions.

### Device sampling

Qt multiplies the logical radius by the device scale to get the extent
`r` in physical pixels. For each integer distance `d` from 0 through
`ceil(r)`, Qt linearly interpolates the profile at `min(d / r, 1)`.
Each pass uses the center once and each positive distance on both sides.
Qt divides the weights by their sum across all these positions. It
filters the premultiplied color channels and alpha together.

Qt rejects the frame if `r` is outside `0 < r <= 512` or the sampled
weights sum to zero. A narrow peak can fall between all device samples.
At scale 2, a logical radius of 256 reaches the limit.

## Masks

### Mask coordinates

The mask covers the local rectangle of the control or drawing command.
Coordinates run from 0 through 1. The top left is `(0, 0)`. The bottom
right is `(1, 1)`. A grid axis with two or more samples includes both
endpoints at equal intervals. A single sample uses coordinate 0.5.

Qt maps each device pixel center back into the local rectangle and
interpolates the grid bilinearly. The mask value is zero outside the
rectangle. A transform moves the mask with the control.

| Effect | Mask value 0 | Mask value 1 | Intermediate value |
| --- | --- | --- | --- |
| Kernel with mask | Original pixel | Filtered pixel | Blend the original and filtered pixels |
| Opacity mask alone | Transparent pixel | Original group pixel | Multiply the group's premultiplied channels and alpha by the value |

### `mask`

Attach a 33 × 33 mask to an effect.

`fn mask(effect: Effect, alpha: fn(f64, f64) -> f64) -> Effect`

**Args**
- `effect` — Owned effect. A new mask replaces the previous mask.
- `alpha` — Owned function of [horizontal and vertical position](#mask-coordinates).
  Return a finite value from 0 through 1.

**Returns** — The effect with its original kernel, if any, and the new mask.
With `import view;`, `fx::gaussian(3.0).mask(fade)` controls filter strength.
Calling [`.mask(fade)` on a builder](builders.md#mask) fades the entire group.

**Failure** — An invalid mask value aborts construction.

### `mask_grid`

Attach a mask with an explicit number of columns and rows.

`fn mask_grid(@effect: Effect, columns: usize, rows: usize, @alpha: fn(f64, f64) -> f64) -> Effect`

**Args**
- `effect` — Owned effect. The function keeps its kernel, if any.
- `columns` — Horizontal sample count, from 1 through 257.
- `rows` — Vertical sample count, from 1 through 257.
- `alpha` — Owned function of `(x, y)`. Return a finite value from 0 through 1.

**Returns** — The effect with a replacement mask. The constructor samples
each row from left to right, starting at the top. Use one column for
a vertical fade. Use one row for a horizontal fade.

**Failure** — An invalid dimension or mask value aborts construction.

**Example — Reuse a three-sample profile**

The scene stores three weights for the original effect. The second
effect starts at sample 3 and adds three weights and four mask values.

```some-lang
import /fmt as fmt;
import view/effects as fx;
import view/platform as p;

fn weight(d: f64) -> f64 { 4.0 * (1.0 - d) }
fn fade(x: f64, y: f64) -> f64 { x * (1.0 - y) }

fn main() -> void {
    let kernel = fx::profile(4.0, 3, weight);
    let masked = fx::mask_grid(clone(&kernel), 2, 2, fade);
    let @scene = p::scene(1);
    let a = fx::record(&mut scene, &kernel);
    let b = fx::record(&mut scene, &masked);
    if (scene.samples[1] != 0.5) { abort(); }
    @(fmt::println) { "{} {} {}", scene.effects[a].length,
        scene.effects[b].offset, len(&scene.samples[..]) };
}
```

```output
3 3 10
```

### `opacity`

Create a 33 × 33 opacity mask for a content group.

`fn opacity(alpha: fn(f64, f64) -> f64) -> Effect`

**Args**
- `alpha` — Owned function of `(x, y)`. Return a finite value from 0 through 1.

**Returns** — An effect without a kernel. Qt applies the mask once
after composing all children in the group.

**Failure** — An invalid mask value aborts construction.

### `opacity_grid`

Create an opacity mask at a specified resolution.

`fn opacity_grid(columns: usize, rows: usize, alpha: fn(f64, f64) -> f64) -> Effect`

**Args**
- `columns` — Horizontal sample count, from 1 through 257.
- `rows` — Vertical sample count, from 1 through 257.
- `alpha` — Owned function of `(x, y)`. Return a finite value from 0 through 1.

**Returns** — An effect without a kernel. A 1 × 1 grid applies one
opacity value to the entire rectangle.

**Failure** — An invalid dimension or mask value aborts construction.

## Scene recording

### `record`

Copy an effect into a [scene](platform/README.md#scene-struct).

`fn record(scene: &mut p::Scene, effect: &Effect) -> usize`

**Args**
- `scene` — Exclusive borrow of the destination scene.
- `effect` — Effect to borrow. The caller can reuse it after the call.

**Returns** — The new index in `scene.effects`. Store it in the
[drawing command](platform/README.md#draw-struct)'s `offset` field.
Each call appends a descriptor and its samples. The descriptor's
`offset` counts `f64` values in `scene.samples`. Its `length` counts
kernel weights. The row-major mask follows the weights. Both grid
dimensions are zero for an unmasked kernel. An opacity mask alone
has zero radius and zero kernel length.

Use operation 6 for a backdrop. Use operations 12 and 13 to open and
close a content group. Recording an effect adds no commands.

**Example — Record a vertical fade**

A single column and two rows specify an opaque top and a transparent
bottom. The program prints the kernel length and the command count.

```some-lang
import /fmt as fmt;
import view/effects as fx;
import view/platform as p;

fn main() -> void {
    let fade = fx::opacity_grid(1, 2, |x, y| 1.0 - y);
    if (fx::has_kernel(&fade)) { abort(); }
    let @scene = p::scene(1);
    let area = p::rect(0.0, 0.0, 80.0, 40.0);
    let @begin = p::draw(12, area, 0);
    begin.offset = fx::record(&mut scene, &fade);
    push(&mut scene.commands, begin);
    push(&mut scene.commands, p::draw(1, area, 0xff335588));
    push(&mut scene.commands, p::draw(13, area, 0));
    @(fmt::println) { "{} {}", scene.effects[0].length, len(&scene.commands[..]) };
}
```

```output
0 3
```
