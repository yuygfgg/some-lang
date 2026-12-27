# Vector drawing

Use `import view/platform/vector as v;` with `import view/platform as p;`
to draw paths and gradients in a [scene](README.md#scene-struct). A
[canvas](../builders.md#canvas) or custom widget can use this module.
[Fieldnotes](../../../examples/gui_carousel/prints.lang) uses one closed contour
per ridge and maps the artboard into the page.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Path data | [`Segment`](#segment-enum) · [Fill and stroke example](#example--fill-and-outline-a-curve) |
| Paint | [`fill`](#fill) · [`stroke`](#stroke) |
| Gradients | [`GradientAxis`](#gradientaxis-enum) · [`linear_gradient`](#linear_gradient) |
| Clip | [`push_clip`](#push_clip) · [`pop_clip`](#pop_clip) |
| Coordinates | [`Affine`](#affine-struct) · [`point`](#point) · [`push_transform`](#push_transform) · [`pop_transform`](#pop_transform) |

Supply finite coordinates in logical units. Each drawing function appends
commands to the scene. The scene owns its copy of the coordinates. The
caller can reuse or drop the path after the call.

## `Segment` enum

Describe one step of a contour.

```text
enum Segment {
    Move(f64, f64),
    Line(f64, f64),
    Quad(f64, f64, f64, f64),
    Cubic(f64, f64, f64, f64, f64, f64),
    Close,
}
```

- `Move(x, y)` — Start a new contour.
- `Line(x, y)` — Draw a line from the current point to the endpoint.
- `Quad(cx, cy, x, y)` — Use one control point and the given endpoint.
- `Cubic(ax, ay, bx, by, x, y)` — Use two control points and the given endpoint.
- `Close` — Connect the current point to the start of the contour.

Each path starts with `Move`. Only `Move` can follow `Close`. Qt rejects
an empty path, a missing initial move or a nonfinite coordinate during
rendering. The [headless backend](../headless/README.md) retains
the commands for inspection.

## `fill`

Fill the interior of a path with the even-odd rule.

`fn fill(scene: &mut p::Scene, parts: &[Segment], color: u32) -> void`

**Args**
- `scene` — Destination scene.
- `parts` — Borrowed contours. The fill closes open contours implicitly.
- `color` — Straight-alpha color in `0xAARRGGBB` form.

**Effect** — Records the fill. An inner contour cuts a hole regardless
of the order of its points.

## `stroke`

Draw a centered outline with round caps and joins.

`fn stroke(scene: &mut p::Scene, parts: &[Segment], color: u32, width: f64) -> void`

**Args**
- `scene` — Destination scene.
- `parts` — Borrowed contours. Use `Close` to connect the ends.
- `color` — Straight-alpha color in `0xAARRGGBB` form.
- `width` — Positive finite pen width in logical units.

**Effect** — Records the outline under the current transform.

**Failure** — Qt rejects a nonpositive or nonfinite width during rendering.

### Example — Fill and outline a curve

```some-lang
import view/platform as p;
import view/platform/vector as v;
import /fmt/raw as out;

fn main() -> void {
    let @frame = p::scene(1);
    let shape = [
        v::Segment::Move(0.0, 12.0),
        v::Segment::Cubic(0.0, 2.0, 20.0, 2.0, 20.0, 12.0),
        v::Segment::Line(0.0, 12.0), v::Segment::Close,
    ];
    v::fill(&mut frame, &shape[..], 0xfff0aa66);
    v::stroke(&mut frame, &shape[..], 0xff192f34, 2.0);
    out::write_i64(len(&frame.commands[..]) as i64);
    out::write_bytes("\n");
}
```

```output
10
```

## `GradientAxis` enum

Select the direction of a gradient in local coordinates.

`enum GradientAxis { Horizontal, Vertical }`

- `Horizontal` — Start at the left edge and end at the right edge.
- `Vertical` — Start at the top edge and end at the bottom edge.

## `linear_gradient`

Fill a rectangle with a linear gradient between equally spaced colors.

`fn linear_gradient(scene: &mut p::Scene, bounds: p::Rect, axis: GradientAxis, colors: &[u32]) -> void`

**Args**
- `scene` — Destination scene.
- `bounds` — Rectangle in logical units. Use nonnegative dimensions.
- `axis` — Direction before applying the current transform.
- `colors` — Two or more straight-alpha colors in `0xAARRGGBB` order.
  The first and last colors set the endpoints.

**Effect** — Records one fill and copies the color stops into the scene.
The renderer interpolates premultiplied colors. The current clip and
transform apply to the fill.

**Failure** — Qt rejects a gradient with fewer than two stops, a missing
stop or an invalid direction during rendering.

### Example — Fade a color to transparency

```some-lang
import view/platform as p;
import view/platform/vector as v;
import /fmt as fmt;

fn main() -> void {
    let @frame = p::scene(1);
    let strip = p::rect(0.0, 0.0, 140.0, 12.0);
    v::linear_gradient(&mut frame, strip, v::GradientAxis::Horizontal,
        &[0xff3658cf, 0x003658cf]);
    @(fmt::println) { frame.commands[0].length };
}
```

```output
2
```

## `push_clip`

Intersect the active clip with a path.

`fn push_clip(scene: &mut p::Scene, parts: &[Segment]) -> void`

**Args**
- `scene` — Destination scene.
- `parts` — Borrowed contours. The clip uses the same interior as [`fill`](#fill).

**Effect** — Saves the previous clip and restricts subsequent draws.
The clip leaves the sampling target unchanged.

## `pop_clip`

Restore the previous clip.

`fn pop_clip(scene: &mut p::Scene) -> void`

**Args**
- `scene` — Scene with an open clip.

**Effect** — Closes the most recent rectangular or path clip.

**Failure** — Qt rejects unbalanced or interleaved scopes during rendering.

## `Affine` struct

Map local points to the parent coordinate system.

```text
struct Affine {
    xx: f64; yx: f64; xy: f64; yy: f64; dx: f64; dy: f64;
}
```

- `xx`, `yx` — Parent displacement for one local unit along x.
- `xy`, `yy` — Parent displacement for one local unit along y.
- `dx`, `dy` — Parent coordinates of the local origin.

## `point`

Apply one matrix to a local point.

`fn point(m: Affine, x: f64, y: f64) -> (f64, f64)`

**Args**
- `m` — Local-to-parent matrix.
- `x`, `y` — Local coordinates.

**Returns** — `(m.xx * x + m.xy * y + m.dx, m.yx * x + m.yy * y + m.dy)`.

## `push_transform`

Start a local coordinate system for subsequent draws.

`fn push_transform(scene: &mut p::Scene, m: Affine) -> void`

**Args**
- `scene` — Destination scene.
- `m` — Finite invertible matrix relative to the current coordinate system.

**Effect** — Records the mapping. Nested transforms apply from the inside
out. A transform changes canvas drawing only. Keep interaction regions,
semantic bounds and editable text in window coordinates. Filter widths
stay in logical window units.

**Failure** — Qt rejects a singular or nonfinite matrix during rendering.

## `pop_transform`

Restore the previous coordinate system.

`fn pop_transform(scene: &mut p::Scene) -> void`

**Args**
- `scene` — Scene with an open transform.

**Effect** — Ends the innermost transform.

**Failure** — Qt rejects unbalanced or interleaved scopes during rendering.

### Example — Clip a translated drawing

```some-lang
import view/platform as p;
import view/platform/vector as v;
import /fmt/raw as out;

fn main() -> void {
    let @frame = p::scene(1);
    let m = v::Affine { xx: 1.0, yx: 0.0, xy: 0.0, yy: 1.0, dx: 20.0, dy: 8.0 };
    let (x, y) = v::point(m, 4.0, 6.0);
    if (x != 24.0 || y != 14.0) { abort(); }
    v::push_transform(&mut frame, m);
    v::push_clip(&mut frame, &[
        v::Segment::Move(0.0, 0.0), v::Segment::Quad(8.0, 14.0, 16.0, 0.0),
        v::Segment::Close,
    ]);
    push(&mut frame.commands, p::draw(1, p::rect(0.0, 0.0, 16.0, 16.0), 0xff096967));
    v::pop_clip(&mut frame);
    v::pop_transform(&mut frame);
    out::write_i64(len(&frame.commands[..]) as i64);
    out::write_bytes("\n");
}
```

```output
8
```
