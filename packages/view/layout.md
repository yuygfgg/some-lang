# Layout and hit testing

Use `import view;` to access `layout` and `platform`. The layout engine
converts a tree in paint order to logical rectangles. Keep the input and
result together for one frame. Both drawing and input use this geometry.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Describe boxes | [`Flow`](#flow) · [`Length`](#length) · [`Align`](#align) · [`Navigation`](#navigation) · [`Edges`](#edges-struct) · [`BoxSpec`](#boxspec) |
| Build a tree | [`spec`](#spec) · [`edges`](#edges) · [`layout`](#layout) · [`popup_layout`](#popup_layout) · [`Placement`](#placement) |
| Define a flow | [Custom containers](custom_layout.md) · [`Space`](custom_layout.md#space) · [`Child`](custom_layout.md#child) · [`Size`](custom_layout.md#size) |
| Apply custom rules | [`layout_with`](#layout_with) · [`popup_layout_with`](#popup_layout_with) |
| Query a frame | [`intersect`](#intersect) · [`contains`](#contains) · [`visible_at`](#visible_at) · [`hit_test`](#hit_test) |

See the [geometry contract](../../docs/gui-core.md#layout-and-input-share-geometry)
and [slice tutorial](../../skills/some-lang/references/03-collections.md).
All distances use logical units. Supply finite dimensions and coordinates.

## Tree descriptions

### `Flow`

Select a layout for the children of a box.

`enum Flow { Leaf, Row, Column, Stack, Scroll, ScrollX, ScrollBoth, Fragment }`

- `Leaf` uses intrinsic dimensions from the caller.
- `Row` lays out children from left to right.
- `Column` lays out children from top to bottom.
- `Stack` overlays children in order.
- `Scroll` uses a vertical column with an unbounded content height. It clips
  the content to the viewport and clamps the scroll offset.
- `ScrollX` uses a horizontal row with unbounded content width.
- `ScrollBoth` stacks children vertically on a shared surface. The
  surface covers at least the content width of the viewport. It expands
  to fit the widest in-flow child. Each axis clamps independently.
- `Fragment` puts its children in the enclosing flow. A fragment has no
  spacing, box, clip or hit region of its own. A root fragment uses the
  viewport as a stack.

### `Length`

Specify one outer dimension, including padding.

`enum Length { Auto, Fill, Fixed(f64) }`

- `Auto` uses the natural size. It can shrink.
- `Fill` has a zero basis and unit grow and shrink weights on a bounded
  main axis. On a cross axis it takes the available space. On an unbounded
  axis it uses the natural size.
- `Fixed(n)` requests `n` units. It has zero grow and shrink weights.

### `Align`

Specify the position of a child or a group.

`enum Align { Start, Center, End, Stretch, Baseline }`

`Start`, `Center` and `End` place the item at the near edge, center or far
edge. `Stretch` expands an automatic cross dimension or an automatic
dimension in a stack. On the main axis use `Fill` for expansion.

Use `.align_y(layout::Align::Baseline)` on a row to align the first line
of each text label, button caption and input field. Each child contributes
the distance from its top edge to the line and the distance from the line
to its bottom edge. The row reserves the largest distance on each side.
This includes padding, vertical centering and the remaining lines of
wrapped text. The backend supplies the [first-line metric](platform/README.md#metrics-struct).

A child without a text run starts at the top and contributes its full
height. A container does not inherit a baseline from its descendants.
Fragments expose their direct children. Absolute children do not set the
line. The other built-in axes and flows treat `Baseline` as `Start`.

**Example — align two text sizes**

The headless backend places each baseline one font size below the text
origin. The first label starts 12 units below the second.

```some-lang
import view;
import view/headless as h;
import /fmt/raw as out;
import /unwrap;

fn screen(n: &i64) -> View<i64> {
    row([
        text("Small").size(12).into_view(),
        text("Large").size(24).into_view(),
    ]).align_y(layout::Align::Baseline).spacing(8).into_view()
}

fn update(n: &mut i64, message: i64) -> void {}

fn main() -> void {
    let backend = h::backend([]);
    application(|| 0, update, screen).size(160, 48).run(&backend).unwrap();
    let scene = h::last_scene(&backend);
    out::write_i64((scene.nodes[0].rect.y - scene.nodes[1].rect.y) as i64);
    out::write_bytes("\n");
}
```

```output
12
```

### `Navigation`

Select which arrow keys can move keyboard focus in a group.

`enum Navigation { None, Horizontal, Vertical, Grid(usize) }`

- `None` leaves the keys to the control or an enclosing group.
- `Horizontal` uses Left and Right.
- `Vertical` uses Up and Down.
- `Grid(columns)` uses Left and Right for one stop and Up and Down
  for `columns` stops. A zero count enables only horizontal movement.

The group counts reachable controls in logical order. Use a uniform
grid of focusable cells for vertical movement by column.
See [`.navigation(...)`](builders.md#layout_navigation) for the activation keys.

### `Edges` struct

Store four independent distances.

`struct Edges { top: f64; right: f64; bottom: f64; left: f64; }`

Each field specifies the distance from the named edge. For insets only,
a negative value leaves an edge unconstrained.

### `BoxSpec`

Describe a node in a flat preorder tree.

```text
struct BoxSpec {
    flow: Flow; layout_slot: Option<usize>; parent: i64; end: usize;
    width: Length; height: Length;
    min_w: f64; min_h: f64; max_w: f64; max_h: f64;
    grow: f64; shrink: f64; basis: f64;
    padding: Edges; spacing: f64; align: Align; justify: Align;
    navigation: Navigation;
    insets: Edges; scroll_x: f64; scroll_y: f64; offset_x: f64; offset_y: f64;
    intrinsic_w: f64; intrinsic_h: f64; baseline: f64; center_text: bool;
    clip: bool; hit: bool; radius: f64;
}
```

Use [`spec`](#spec) to initialize the fields.

- `flow`, `parent` and `end` specify the tree. Each node precedes its children.
- `layout_slot` defaults to `None`. A stack can use `Some(i)` to select
  rule `i` in [`layout_with`](#layout_with) or [`popup_layout_with`](#popup_layout_with).
  A mounted view supplies this index automatically.
- `width` and `height` default to `Auto`. The lower limits `min_w` and `min_h`
  default to zero. The upper limits `max_w` and `max_h` default to `-1`
  for no limit. A minimum overrides a smaller maximum.
- `basis` replaces the main dimension before distribution. `grow` divides
  extra space. `shrink` times the basis divides a deficit. A negative value
  selects the default for the length. The default is `-1` for all three fields.
- `padding` and `spacing` default to zero. Supply nonnegative distances.
- `align` sets cross-axis alignment. `justify` positions the group on the main
  axis. For a stack they control horizontal and vertical alignment, respectively.
  Both default to `Start`.
- `navigation` defaults to [`Navigation::None`](#navigation). It does not change geometry.
- `insets` defaults to four unset edges. Setting any edge removes the child
  from normal flow. Opposing edges determine the span in the parent's
  content area before size limits apply.
- `scroll_x` and `scroll_y` request horizontal and vertical scroll offsets.
  `offset_x` and `offset_y` translate a subtree after layout. All four
  default to zero.
- `intrinsic_w` and `intrinsic_h` supply measured content dimensions without
  padding. Both default to zero.
- `baseline` measures the first line from the top of the text run.
  The default `-1` means the box has no baseline. `center_text` defaults
  to `false`. Set it to `true` for a run centered vertically in the content
  area. The engine uses `intrinsic_h` as the run height.
- `clip` restricts descendant visibility. `hit` makes this node a hit target.
  Only a scroll viewport enables clipping by default. It always clips. All nodes start with hit testing disabled.
- `radius` rounds the hit and clip shape. It defaults to zero.

### `spec`

Create a box with default dimensions and alignment.

`fn spec(flow: Flow, parent: i64, end: usize) -> BoxSpec`

**Args**
- `flow` — The child placement rule.
- `parent` — The parent index. Use `-1` for the root.
- `end` — The index immediately after the subtree.

**Returns** — A copyable [`BoxSpec`](#boxspec).

### `edges`

Set opposite edges to equal distances.

`fn edges(vertical: f64, horizontal: f64) -> Edges`

**Args**
- `vertical` — Top and bottom distances.
- `horizontal` — Left and right distances.

**Returns** — A new [`Edges`](#edges-struct) value.

### `Placement`

Record the geometry and scroll position of a node.

```text
struct Placement {
    bounds: platform::Rect; clip: platform::Rect;
    scroll_x: f64; max_scroll_x: f64; scroll_y: f64; max_scroll: f64;
}
```

`bounds` includes padding. `clip` intersects the viewport with each active
rectangular clip, including the current node. Keep the radii in the tree
to test rounded corners. `scroll_x` and `scroll_y` are the effective
offsets. The horizontal limit is `max_scroll_x`. The vertical limit is
`max_scroll`. Each inactive axis has zero offset and zero limit.

### `layout`

Measure the tree from the leaves and assign rectangles from the root.

`fn layout(specs: &[BoxSpec], viewport: platform::Rect) -> Array<Placement>`

**Args**
- `specs` — One preorder tree or an empty slice.
- `viewport` — Root coordinates and nonnegative dimensions.

**Returns** — One owned placement per input node. The root takes the viewport.
When a child reaches a limit, remaining flexible children share the residual
space. If the minimum sizes cannot fit, child bounds can extend beyond the parent.

**Failure** — Invalid parent indices, invalid subtree boundaries or a
custom layout slot without a rule table abort the call.

**Example — reserve space for a fixed action**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let @row = layout::spec(layout::Flow::Row, -1, 3);
    row.padding = layout::edges(0.0, 14.0);
    row.spacing = 12.0;
    let @label = layout::spec(layout::Flow::Leaf, 0, 2);
    label.width = layout::Length::Fill;
    let @action = layout::spec(layout::Flow::Leaf, 0, 3);
    action.width = layout::Length::Fixed(104.0);
    let window = platform::rect(20.0, 24.0, 440.0, 64.0);
    let boxes = layout::layout(&[row, label, action], window);
    @(fmt::println) { "{} {}", boxes[1].bounds.w as i64, boxes[2].bounds.x as i64 };
}
```

```output
296 342
```

For wrapping text, supply the natural dimensions first. Measure the text
again at the assigned content width. Update `intrinsic_h` and repeat layout
to place subsequent rows.

### `popup_layout`

Lay out one popup subtree independently of its anchor.

`fn popup_layout(specs: &[BoxSpec], root: usize, viewport: platform::Rect) -> Array<Placement>`

**Args**
- `specs` — The complete preorder tree.
- `root` — Index of the popup root in that tree.
- `viewport` — Origin and available dimensions of the window.

**Returns** — A placement for each node from `root` up to `specs[root].end`
exclusive. Element zero is the popup root. The root starts at the viewport
origin. Each automatic or fill dimension uses the natural size. The root's
size limits apply before the window limit. The caller positions the popup
relative to its anchor.

**Failure** — An invalid root, an invalid subtree or a custom layout
slot in the popup without a rule table aborts the call.

**Example — measure a menu outside a small anchor**

```some-lang
import view;
import /fmt/raw as out;

fn main() -> void {
    let anchor = layout::spec(layout::Flow::Stack, -1, 3);
    let @menu = layout::spec(layout::Flow::Stack, 0, 3);
    menu.padding = layout::edges(6.0, 10.0);
    menu.insets.top = 0.0;
    let @item = layout::spec(layout::Flow::Leaf, 1, 3);
    item.intrinsic_w = 140.0;
    item.intrinsic_h = 20.0;
    let window = platform::rect(0.0, 0.0, 480.0, 320.0);
    let boxes = layout::popup_layout(&[anchor, menu, item], 1, window);
    out::write_i64(boxes[0].bounds.w as i64);
    out::write_bytes("\n");
}
```

```output
160
```

## Custom layout passes

Use [`custom_layout`](custom_layout.md#custom_layout) or
[`.children()`](custom_layout.md#custom_children) when building views.
The following functions also work on a standalone tree of box specifications.

### `layout_with`

Lay out the full tree with caller-supplied rules for selected stacks.

`fn layout_with(specs: &[BoxSpec], viewport: platform::Rect, rules: &mut [fn(&Space, &mut [Child]) -> Size]) -> Array<Placement>`

**Args**
- `specs`, `viewport` — Same as [`layout`](#layout).
- `rules` — Borrowed table of [layout callbacks](custom_layout.md#passes).
  Each `layout_slot` selects a zero-based index. The table stays with the caller.

**Returns** — One placement per node. A custom container can change its
requested height after the parent allocates its width. Each subsequent
sibling uses the updated height.

**Failure** — The checks for tree structure in [`layout`](#layout) apply.
An invalid slot, a slot on a flow other than `Stack` or an invalid
[callback result](custom_layout.md#passes) aborts the call.

### `popup_layout_with`

Lay out a popup with the same rule table as the surrounding window.

`fn popup_layout_with(specs: &[BoxSpec], root: usize, viewport: platform::Rect, rules: &mut [fn(&Space, &mut [Child]) -> Size]) -> Array<Placement>`

**Args**
- `specs`, `root`, `viewport` — Same as [`popup_layout`](#popup_layout).
- `rules` — Same table as [`layout_with`](#layout_with). Slots keep their
  original indices when the engine rebases the subtree.

**Returns** — Placements relative to the popup root at index zero. The
window constrains the popup independently of the anchor.

**Failure** — The same checks as [`layout_with`](#layout_with) apply to
the selected subtree. An invalid popup root aborts the call.

**Example — place an item at the right edge**

The window gives the stack 120 units. The popup takes its natural width
of 40 units. Both passes use the same rule.

```some-lang
import view;
import /fmt/raw as out;

fn right(space: &layout::Space, items: &mut [layout::Child]) -> layout::Size {
    let r = items[0].bounds;
    match ((*space).width) {
        Option::Some(w) => { items[0].bounds.x = w - r.w; },
        _ => {},
    }
    layout::Size { w: r.w, h: r.h }
}

fn main() -> void {
    let @root = layout::spec(layout::Flow::Stack, -1, 2);
    root.layout_slot = Option::Some(0);
    let @item = layout::spec(layout::Flow::Leaf, 0, 2);
    item.intrinsic_w = 40.0;
    item.intrinsic_h = 20.0;
    let tree = [root, item];
    let @rules: Array<fn(&layout::Space, &mut [layout::Child]) -> layout::Size> = [right];
    let area = platform::rect(0.0, 0.0, 120.0, 60.0);
    let main = layout::layout_with(&tree[..], area, &mut rules[..]);
    let menu = layout::popup_layout_with(&tree[..], 0, area, &mut rules[..]);
    out::write_i64(main[1].bounds.x as i64);
    out::write_bytes(" ");
    out::write_i64(menu[1].bounds.x as i64);
    out::write_bytes("\n");
}
```

```output
80 0
```

## Frame queries

### `intersect`

Compute the overlap of two rectangles.

`fn intersect(a: platform::Rect, b: platform::Rect) -> platform::Rect`

**Args**
- `a` — The first rectangle.
- `b` — The second rectangle in the same coordinate space.

**Returns** — The overlap with nonnegative width and height.

### `contains`

Test a point against one rounded rectangle.

`fn contains(bounds: platform::Rect, radius: f64, x: f64, y: f64) -> bool`

**Args**
- `bounds` — The rectangle to test.
- `radius` — The corner radius. Use zero for square corners.
- `x` — The horizontal coordinate.
- `y` — The vertical coordinate.

**Returns** — True inside the shape. The right and bottom edges are excluded.

### `visible_at`

Test a node and its ancestor clips without checking the node's `hit` flag.

`fn visible_at(specs: &[BoxSpec], places: &[Placement], index: usize, x: f64, y: f64) -> bool`

**Args**
- `specs` — The tree for this frame.
- `places` — The placements from the same layout.
- `index` — The node index.
- `x` — The horizontal coordinate.
- `y` — The vertical coordinate.

**Returns** — True if the point is in the node and passes every clip.
An invalid index or a length mismatch returns false. Later siblings do
not affect this test.

### `hit_test`

Find the topmost eligible node under the pointer.

`fn hit_test(specs: &[BoxSpec], places: &[Placement], x: f64, y: f64) -> Option<usize>`

**Args** — Same as [`visible_at`](#visible_at), without the node index.

**Returns** — `Some(index)` for the first visible hit target in reverse
paint order. An empty tree, a length mismatch or a miss returns `None`.

**Example — hit a scrolled child**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let @port = layout::spec(layout::Flow::Scroll, -1, 2);
    port.scroll_y = 35.0;
    let @item = layout::spec(layout::Flow::Leaf, 0, 2);
    item.height = layout::Length::Fixed(80.0);
    item.width = layout::Length::Fill;
    item.hit = true;
    let tree = [port, item];
    let boxes = layout::layout(&tree[..], platform::rect(0.0, 0.0, 120.0, 60.0));
    let target = layout::hit_test(&tree[..], &boxes[..], 12.0, 40.0);
    match (target) {
        Option::Some(i) => { @(fmt::println) { "{} {}", i, boxes[0].scroll_y as i64 }; },
        Option::None => abort(),
    }
}
```

```output
1 20
```

Run `some-lang run --manifest-path packages/view/some.toml --entry layout`
from the repository root. The [layout tests](tests/layout.lang) also cover
fragments, insets, flexible limits, popup sizing, nested rounded clips and
text reflow.
