# Controls for `view`

Use `import view;` and `import view/controls as c;` to build a draggable
palette, apply a theme or compose a [virtual list](virtual_list.md). The
controls use public widget and drawing operations. They have no Qt dependency.

## Quick lookup

| Module | Reference |
| --- | --- |
| `view/controls/forms` | [`checkbox`](forms.md#checkbox) · [`radio`](forms.md#radio) · [`switch`](forms.md#switch) · [`slider`](forms.md#slider) · [`progress`](forms.md#progress) |
| `view/controls/grid` | [`grid`](#grid) |
| `view/controls/palette` | [`Swatch`](#swatch) · [`swatches`](#swatches) · [`palette`](#palette) · [`selected_palette`](#selected_palette) · [`reorder`](#reorder) |
| `view/controls/themes` | [`light`](#light) · [`dark`](#dark) · [`glass`](#glass) · [`card`](#card) · [`quiet`](#quiet) |
| `view/controls/virtual_list` | [Fixed heights](virtual_list.md#fixed) · [Measured heights](virtual_list.md#rows) · [View composition](virtual_list.md#windowed) |
| `view/controls/scrollbar` | [`scrollbar`](#scrollbar) |
| `view/controls/timeline` | [`timeline`](timeline.md#timeline) |

Each module also has a separate import. Use `import view/controls/themes as t;`
for an application that needs only themes and styles. The complete import
exposes the same functions and places the list API under `c::virtual_list`.

See the [widget extension boundary](../../../docs/gui-core.md#extension-boundary),
the [layout reference](../layout.md) and the
[ownership tutorial](../../../skills/some-lang/references/02-ownership.md).

## Equal cells

### `grid`

Arrange views in equal cells from left to right, then top to bottom.

`fn grid<M>(columns: usize, children: Array<View<M>>) -> Layout<M>`

**Args**
- `columns` — Number of columns. Zero selects one column. The grid keeps
  the requested columns even when the first row is incomplete.
- `children` — Owned views in display order. A fragment contributes its
  children in place. The container places absolute children by their
  insets. These children occupy no cell.

**Returns** — A [layout builder](../builders.md#layout-struct).
Use `.spacing(n)` for the gap on both axes. Padding surrounds the grid.
An empty grid requests zero content size. By default, empty cells and
gaps pass pointer input through to the background.

On each unbounded axis the largest measured child determines the cell
size. On a bounded axis the grid divides the space left after gaps
equally. The engine measures wrapped text at the assigned width before
the grid computes row height. A fixed size or minimum sets a lower bound
for every cell.
If that bound forces overflow, [`.clip()`](../builders.md#clip)
limits drawing and hits to the grid.

Use `.align_x` and `.align_y` to place children inside cells. Each axis
defaults to `Start`. `Baseline` also uses `Start`. `Fill` and stretched
automatic dimensions occupy the cell up to the child's size limits.
Other automatic dimensions can shrink. Fixed dimensions keep their
constrained sizes. Flex weights have no effect.

**Example — bind three keys in two columns**

The last key occupies the left cell of the second row. The grid retains
each button's message binding. The [interaction test](../tests/grid.lang)
checks the visible rectangles and the messages sent by clicks.

```some-lang
import /fmt/raw as out;
import view;
import view/controls/grid as c;

fn key_view(name: &[u8], id: i64) -> View<i64> {
    button(name).on_press(id).width(layout::Length::Fill).into_view()
}

fn main() -> void {
    let keys = c::grid(2, [
        key_view("One", 1), key_view("Two", 2), key_view("Three", 3),
    ]).spacing(8).padding(6).width(220).into_view();
    out::write_i64(len(&keys.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
3
```

## Color palette

### `Swatch`

Identify one color independently of its current position.

`struct Swatch { id: i64; color: u32; }`

- `id` — A unique, stable ID within the palette. The ID can be negative.
- `color` — A color in `0xAARRGGBB` order. Use opaque colors for readable labels.

### `swatches`

Create the default palette.

`fn swatches() -> Array<Swatch>`

**Returns** — An owned array of 24 colors with IDs 1 through 24. Four
columns group the colors into six rows.

### `palette`

Build a grid of selectable and draggable color tiles.

`fn palette<M>(items: &[Swatch], columns: usize) -> Custom<M>`

**Args**
- `items` — A borrowed slice of swatches with distinct IDs.
- `columns` — The number of columns. Use a positive value that fits in `i64`.

**Returns** — A custom builder with fill width and a default height of
96 logical units per row. An empty palette has zero natural height.
The builder copies each ID and color. It retains no borrow of `items`.

**Failure** — Duplicate IDs, zero columns or a column count outside the
accepted range abort construction.

Bind a function of type `fn(Signal) -> M` with `.on_action`. The palette
sends `Signal::Value(id)` for a selection and `Signal::Reorder(source, target)`
for a move. Apply moves in the application model. The mounted widget keeps
the selected ID through a reorder. Removing the dragged item cancels the drag.

Each visible tile has a rounded hit region and an accessible button named
by its `#RRGGBB` color. The button keeps this name even when a narrow tile
has no room for a printed label. Pointer and accessibility actions use the
tile ID from the displayed frame. A pending reorder cannot redirect a click
to another color. The control ignores actions for a removed ID.

| Input | Effect |
| --- | --- |
| Click a tile or activate its accessible button | Select that tile. |
| Drag a tile at least four units onto another tile | Request a move to that tile's position. |
| Release in a gap, outside the palette or on the original tile after a drag | Discard the drag. |
| Arrow keys, Home, End | Move the keyboard selection. |
| Shift with a navigation key | Request a move of the selected item. |
| Enter or Space | Activate the selected item. |
| Escape or pointer cancellation | Discard the pending drag. |

**Example — bind item IDs to messages**

```some-lang
import /fmt/raw as out;
import view;
import view/controls as c;

enum Msg { Choose(i64), Move(i64, i64) }

fn action(signal: Signal) -> Msg {
    match (move signal) {
        Signal::Value(id) => Msg::Choose(id),
        Signal::Reorder(a, b) => Msg::Move(a, b),
        _ => abort(),
    }
}

fn main() -> void {
    let items = c::swatches();
    let tiles = c::palette(&items[..], 4).on_action(action).into_view();
    drop items;
    out::write_i64(len(&tiles.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
1
```

### `selected_palette`

Build a palette with a selected ID from the application model.

`fn selected_palette<M>(items: &[Swatch], columns: usize, selected: i64) -> Custom<M>`

**Args**
- `items` — Swatches with distinct stable IDs.
- `columns` — Positive column count that fits in `i64`.
- `selected` — ID to mark on the first frame and each refresh.

**Returns** — A builder with the same dimensions and events as
[`palette`](#palette). The control copies the input. If the ID is absent,
no tile has a check mark. Activation then selects the first available tile.
Update the selected ID in the model when handling a selection message.

**Failure** — Same as [`palette`](#palette).

**Example — activate the initial selection**

```some-lang
import /fmt/raw as out;
import view;
import view/controls/palette as c;

fn main() -> void {
    let items = c::swatches();
    let @v: View<i64> = c::selected_palette(&items[..], 4, 9).into_view();
    let event = Interaction { phase: Phase::Activate, bounds: platform::rect(0.0, 0.0, 480.0, 576.0),
        input: platform::input(17), region: Option::None, displayed_range: platform::no_range(), focused: true,
        inside: true, reduced_motion: false };
    match (move v.root.widget) {
        Option::Some(@w) => {
            let reply = interact(&mut *w, &event, &v.root.data[..]);
            match (move reply.signal) {
                Option::Some(Signal::Value(id)) => out::write_i64(id),
                _ => abort(),
            }
        },
        _ => abort(),
    }
    out::write_bytes("\n");
}
```

```output
9
```

### `reorder`

Move a swatch to another swatch's original index.

`fn reorder(items: &mut Array<Swatch>, source: i64, target: i64) -> bool`

**Args**
- `items` — The application model's swatches. Use the same IDs as the palette.
- `source` — The ID to move.
- `target` — The ID at the destination before the move.

**Returns** — True after a move. Equal IDs or a missing ID leave the array
unchanged and return false. Other swatches keep their relative order.

**Example — move the first color to the third position**

```some-lang
import /fmt/raw as out;
import view/controls/palette as c;

fn main() -> void {
    let @items = c::swatches();
    if (!c::reorder(&mut items, 1, 3)) { abort(); }
    for (i in 0..3) {
        if (i > 0) { out::write_bytes(" "); }
        out::write_i64(items[i].id);
    }
    out::write_bytes("\n");
}
```

```output
2 3 1
```

## Themes and styles

### `light`

Create a light theme with a violet accent.

`fn light() -> Theme`

**Returns** — A complete theme for a window or subtree.

### `dark`

Create a dark theme with a pale violet accent.

`fn dark() -> Theme`

**Returns** — A complete theme with dark backgrounds and light foregrounds.

### `glass`

Style a translucent surface.

`fn glass(t: &Theme) -> Paint`

**Args**
- `t` — The effective theme of the container.

**Returns** — A translucent fill, border, foreground and 18-unit decorative
radius. Apply [`.backdrop_filter`](../builders.md#backdrop_filter) separately to filter earlier draws.

### `card`

Style an opaque panel.

`fn card(t: &Theme) -> Paint`

**Args** — Same as [`glass`](#glass).

**Returns** — The theme surface and foreground, a thin border and a
16-unit decorative radius.

### `quiet`

Style a low-emphasis button for its current interaction state.

`fn quiet(t: &Theme, status: ButtonStatus) -> Paint`

**Args**
- `t` — The effective theme of the button.
- `status` — Active, hovered, pressed or disabled.

**Returns** — A transparent fill at rest and a tinted fill during
interaction. The focus ring follows the theme.

**Example — compose a themed toolbar**

```some-lang
import /fmt/raw as out;
import view;
import view/controls/themes as c;
import view/effects as fx;

fn main() -> void {
    let action = button("Reset").style(c::quiet).on_press(1).into_view();
    let bar = container(move action).style(c::glass).backdrop_filter(fx::gaussian(7.0))
        .theme(c::dark()).into_view();
    out::write_i64(bar.root.span as i64);
    out::write_bytes("\n");
}
```

```output
2
```

## Scrolling

### `scrollbar`

Build a vertical track with a draggable thumb.

`fn scrollbar<M>(total: f64, offset: f64, step: f64) -> Custom<M>`

**Args**
- `total` — Total content height in logical units.
- `offset` — Vertical offset measured from the start of the content.
- `step` — Positive distance per Up or Down key press, in logical units.

**Returns** — A 16-unit wide, fill-height control. The height assigned to
the track defines the viewport. The control emits `Signal::Scroll(y)` when
the requested position changes. Store the new offset in the model and
pass it to both the scrollable content and the track on the next build.
Home and End select the limits. When all content fits, the thumb disappears
and Tab skips the track. A press uses the thumb position in the displayed
frame. Releasing the pointer without moving it preserves a more recent
wheel or model update. Cancellation keeps the last published position.
The accessible slider reports the same offset and step in logical units.
Its maximum is the total height minus the viewport height, with a lower
limit of zero. A resize updates the range. An accessibility request to
set, increase or decrease the value follows the same `Signal::Scroll` path.
See the [station archive](../../../examples/gui_lists/) for a complete window.

**Failure** — Negative total height, nonpositive step or nonfinite
arguments abort construction.

**Example — bind the track and viewport to one offset**

```some-lang
import /fmt/raw as out;
import view;
import view/controls/scrollbar as c;

fn scrolled(y: f64) -> f64 { y }

fn moved(signal: Signal) -> f64 {
    match (move signal) { Signal::Scroll(y) => y, _ => abort(), }
}

fn main() -> void {
    let body: View<f64> = text("Content").height(600).into_view();
    let port = scrollable(move body).offset_y(50.0).on_scroll(scrolled)
        .width(layout::Length::Fill).height(layout::Length::Fill).into_view();
    let track = c::scrollbar(600.0, 50.0, 25.0).on_action(moved).into_view();
    let list = row([move port, move track]).height(200).into_view();
    out::write_i64(len(&list.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
2
```

## Tests

Run these commands from the repository root. Each test exits silently
on success.

```sh
some-lang run --manifest-path packages/view/tests/some.toml --entry grid --instruction-limit 100000000
some-lang run --manifest-path packages/view/some.toml --entry controls-palette
some-lang run --manifest-path packages/view/some.toml --entry controls-drawing
some-lang run --manifest-path packages/view/some.toml --entry controls-virtual_list
some-lang run --manifest-path packages/view/some.toml --entry controls-scrollbar
```

[Input tests](tests/palette.lang) exercise pointer capture, cancellation,
reordering, directed activation and retired IDs. [Drawing tests](tests/drawing.lang)
check clipped regions, text offsets, drag previews and theme colors.
The [Qt interaction test](../../../examples/gui/tests/interaction.lang)
activates a color through its accessible button before dragging another tile.
