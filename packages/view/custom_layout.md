# Custom containers

Use `import view;` to assign child rectangles with an ordinary function.
The core measures the children, places nested views, applies clips and
uses the resulting geometry for input and accessibility. A container can
define its own flow without adding a backend operation.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Choose a builder | [`custom_layout`](#custom_layout) · [`.children()`](#custom_children) |
| Write a rule | [Passes](#passes) · [`Space`](#space) · [`Child`](#child) · [`Size`](#size) |
| Use box records directly | [`layout_with`](layout.md#layout_with) · [`popup_layout_with`](layout.md#popup_layout_with) |

See [builder selectors](builders.md), [the interaction protocol](widget.md),
[layout constraints](layout.md) and the
[closure tutorial](../../skills/some-lang/references/05-iteration.md).
The examples use the [headless backend](headless/README.md).

## Builders

### `custom_layout`

Build a container that measures and positions its children with a rule.

`fn custom_layout<M>(children: Array<View<M>>, rule: fn(&layout::Space, &mut [layout::Child]) -> layout::Size) -> Layout<M>`

**Args**
- `children` — Owned views in logical order. Supply an empty array for no children.
- `rule` — A function or closure that implements the [layout passes](#passes).
  The mounted container owns the callback until the next build or removal.

**Returns** — A [layout builder](builders.md#layout-struct). Configure
padding, spacing, alignment and clipping on the builder. Children keep
their own keys, state and message bindings.

**Failure** — Invalid callback output [aborts the pass](#passes).

**Example — wrap equal buttons at the available width**

Two buttons fit on the first line. The click at `y = 40` reaches the third
button on the second line. The [flow test](tests/custom_layout.lang)
also handles unequal widths and wrapped text.

```some-lang
import view;
import view/headless as h;
import /fmt/raw as out;
import /unwrap;

fn flow(space: &layout::Space, items: &mut [layout::Child]) -> layout::Size {
    let gap = (*space).spacing;
    let @x = 0.0;
    let @y = 0.0;
    let @width = 0.0;
    for (child in &mut items[..]) {
        let r = &mut (*child).bounds;
        match ((*space).width) {
            Option::Some(w) => {
                if (x > 0.0 && x + (*r).w > w) {
                    x = 0.0;
                    y += (*r).h + gap;
                }
            },
            _ => {},
        }
        (*r).x = x;
        (*r).y = y;
        x += (*r).w;
        if (x > width) { width = x; }
        x += gap;
    }
    let height = if (len(&*items) == 0) { 0.0 } else { y + items[0].bounds.h };
    layout::Size { w: width, h: height }
}

fn tile(name: &[u8], n: i64) -> View<i64> {
    button(name).on_press(n).width(48).height(24).padding(0).into_view()
}

fn screen(n: &i64) -> View<i64> {
    custom_layout([tile("A", 1), tile("B", 2), tile("C", 3)], flow)
        .spacing(6).into_view()
}

fn update(n: &mut i64, hit: i64) -> void { *n = hit; }

fn main() -> void {
    let b = h::backend([h::pointer(4, 20.0, 40.0), h::pointer(5, 20.0, 40.0)]);
    let n = application(|| 0, update, screen).size(110, 64).run_model(&b).unwrap();
    out::write_i64(n);
    out::write_bytes("\n");
}
```

```output
3
```

### `custom_children`

Attach child views and a layout rule to a stateful [custom widget](builders.md#custom).

`fn custom_children<S: Widget<P = _, E = _>, M>(c: Custom<S, M>, children: Array<View<M>>, rule: fn(&layout::Space, &mut [layout::Child]) -> layout::Size) -> Custom<S, M> = .children`

**Args**
- `c` — Widget that owns the local interaction state.
- `children`, `rule` — Same as [`custom_layout`](#custom_layout).

**Returns** — The updated widget. Calling `.children()` again replaces
the previous children and rule. The widget keeps its own handler.
Call [`.on_event()`](builders.md#custom_event) before or after `.children()`.
The widget draws before its children. A child hit takes priority over
the enclosing widget.

**Failure** — Invalid callback output [aborts the pass](#passes).

**Example — handle a child and its surrounding area**

The parent uses the standard button state. The first click reaches
the parent. The second click reaches the child at `x = 40`.

```some-lang
import view;
import view/headless as h;
import /fmt/raw as out;
import /unwrap;

fn indent(space: &layout::Space, items: &mut [layout::Child]) -> layout::Size {
    items[0].bounds.x = 40.0;
    layout::Size { w: 40.0 + items[0].bounds.w, h: items[0].bounds.h }
}

fn screen(n: &i64) -> View<i64> {
    let item = button("Child").on_press(7).width(80).height(32).padding(0).into_view();
    custom("Panel", button_state(), ()).role(Role::Button)
        .children([move item], indent).on_event(|press| 5).into_view()
}

fn update(n: &mut i64, hit: i64) -> void { *n = *n * 10 + hit; }

fn main() -> void {
    let b = h::backend([
        h::pointer(4, 16.0, 16.0), h::pointer(5, 16.0, 16.0),
        h::pointer(4, 70.0, 16.0), h::pointer(5, 70.0, 16.0),
    ]);
    let n = application(|| 0, update, screen).size(136, 40).run_model(&b).unwrap();
    out::write_i64(n);
    out::write_bytes("\n");
}
```

```output
57
```

## Passes

The rule receives a borrowed [space](#space) and a writable slice of
[child records](#child). The engine can call the rule several times in
one frame. Return the same result for the same inputs. Keep animation,
model updates and I/O outside the rule. Release both borrows on return.

| Width | Height | Use |
| --- | --- | --- |
| `None` | `None` | Return the container's natural content size. |
| `Some(w)` | `None` | Return the height needed at width `w`. The engine keeps the original natural width. |
| `Some(w)` | `Some(h)` | Write each child's rectangle within the allocated content area. |

The engine can assign provisional rectangles before it knows the final
height. Choose child widths from the available width and natural widths.
Keep these assignments stable when text wraps or the height changes.
The engine measures wrapped text again at the assigned widths. It does
not iterate until a width and height dependency converges.

Fragments expose their children in place. The rule receives no record
for a fragment or for a child with absolute insets. The engine positions
absolute children against the container. A popup uses the window's
constraints even when its anchor is in a scroll viewport.

All distances use logical units. Nonfinite positions or dimensions and
negative returned content dimensions abort the program. A child's minimum
can force it outside the parent. Use [`.clip()`](builders.md#clip) to
limit drawing and hits to the parent shape.

### `Space`

Describe the container's available content area and layout preferences.

```text
struct Space {
    width: Option<f64>; height: Option<f64>;
    spacing: f64; align_x: Align; align_y: Align;
}
```

- `width`, `height` — Allocated dimensions after removing the container's
  padding. `None` indicates an unassigned axis.
- `spacing` — Requested gap. The default is zero.
- `align_x`, `align_y` — Requested [alignment](layout.md#align) along
  each axis. Both default to `Start`. The rule decides how to use
  spacing and alignment.

### `Child`

Report a child's initial dimensions and receive its local rectangle.

```text
struct Child {
    bounds: platform::Rect; width: Length; height: Length;
    min_w: f64; min_h: f64; max_w: f64; max_h: f64;
}
```

- `bounds` — Starts at the content origin `(0, 0)`. The initial dimensions
  include the child's padding and apply fixed lengths and size limits.
  Assign local `x`, `y`, `w` and `h` in this record. The core adds the
  container origin and applies the child's translation.
- `width`, `height` — Declared [lengths](layout.md#length). For `Auto`
  and `Fill` the rule determines how to share space. The engine honors
  fixed dimensions when it places a child.
- `min_w`, `min_h`, `max_w`, `max_h` — [Size limits](layout.md#boxspec).
  A negative maximum leaves that axis unbounded. The engine applies
  the original limits to the returned rectangle. Only writes to `bounds`
  affect placement.

### `Size`

Return a container's desired content dimensions.

`struct Size { w: f64; h: f64; }`

- `w` — Requested width before the container's padding.
- `h` — Requested height before the container's padding.

The core adds padding and applies the container's size limits. The window
root takes the viewport. A placement call uses the assigned area even when
the returned size differs.
