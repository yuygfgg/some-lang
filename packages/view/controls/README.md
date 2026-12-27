# Controls for `view`

Use `import view;` and `import view/controls as c;` to build forms, browse
records or choose a date, time or color. The controls use public widget
and drawing operations. They have no Qt dependency. Try the
[control gallery](../../../examples/gui/README.md#explore-the-control-gallery)
to compare the controls in the light and dark themes.

## Quick lookup

| Module | Reference |
| --- | --- |
| `view/controls/icons` | [`Icon`](icons.md#icon-enum) · [`icon`](icons.md#icon) · [`icon_button`](icons.md#icon_button) · [`button_with_icon`](icons.md#button_with_icon) · [`draw_icon`](icons.md#draw_icon) · [Custom SVG](../builders.md#svg) |
| `view/controls/choices` | [`choice`](choices.md#choice) · [`segmented`](choices.md#segmented) · [`tabs`](choices.md#tabs) · [`list_box`](choices.md#list_box) · [`searchable_list`](choices.md#searchable_list) · [`multi_select`](choices.md#multi_select) · [`pick_list`](choices.md#pick_list) · [`combo_box`](choices.md#combo_box) · [`menu_button`](choices.md#menu_button) |
| `view/controls/aids` | [`search_input`](aids.md#search_input) · [`chip`](aids.md#chip) · [`badge`](aids.md#badge) · [`icon_badge`](aids.md#icon_badge) · [`disclosure`](aids.md#disclosure) · [`accordion`](aids.md#accordion) |
| `view/controls/tones` | [`Tone`](aids.md#tone) · [`ink`](aids.md#ink) · [`tint`](aids.md#tint) |
| `view/controls/forms` | [`checkbox`](forms.md#checkbox) · [`radio`](forms.md#radio) · [`switch`](forms.md#switch) · [`Slider`](forms.md#slider-state) · [`slider`](forms.md#slider) · [`progress`](forms.md#progress) |
| `view/controls/values` | [`vertical_slider`](values.md#vertical_slider) · [`range_slider`](values.md#range_slider) · [`stepper`](values.md#stepper) · [`formatted_stepper`](values.md#formatted_stepper) · [`rating`](values.md#rating) · [`progress_ring`](values.md#progress_ring) · [`spinner`](values.md#spinner) |
| `view/controls/calendar` | [`Date`](calendar.md#date) · [`valid_date`](calendar.md#valid_date) · [`calendar`](calendar.md#calendar) · [`date_picker`](calendar.md#date_picker) · [`TimeOfDay`](calendar.md#timeofday) · [`time_picker`](calendar.md#time_picker) |
| `view/controls/colors` | [`Hsva`](colors.md#hsva-struct) · [`hsva`](colors.md#hsva) · [`argb`](colors.md#argb) · [`color_swatch`](colors.md#color_swatch) · [`color_panel`](colors.md#color_panel) · [`color_picker`](colors.md#color_picker) |
| `view/controls/data` | [`table`](data.md#table) · [`tree_view`](data.md#tree_view) · [`breadcrumbs`](data.md#breadcrumbs) · [`pagination`](data.md#pagination) |
| `view/controls/feedback` | [`banner`](feedback.md#banner) · [`toast`](feedback.md#toast) · [`confirm_dialog`](feedback.md#confirm_dialog) |
| `view/controls/grid` | [`grid`](#grid) · [`wrapping_row`](#wrapping_row) |
| `view/controls/panes` | [`split_pane`](panes.md#split_pane) · [`spacer`](panes.md#spacer) · [`horizontal_rule`](panes.md#horizontal_rule) · [`vertical_rule`](panes.md#vertical_rule) |
| `view/controls/palette` | [`Swatch`](#swatch) · [`swatches`](#swatches) · [`Palette`](#palette-state) · [`PaletteEvent`](#paletteevent) · [`palette`](#palette) · [`selected_palette`](#selected_palette) · [`reorder`](#reorder) |
| `view/controls/themes` | [`light`](#light) · [`dark`](#dark) · [`glass`](#glass) · [`card`](#card) · [`quiet`](#quiet) |
| `view/controls/virtual_list` | [Fixed heights](virtual_list.md#fixed) · [Measured heights](virtual_list.md#rows) · [View composition](virtual_list.md#windowed) |
| `view/controls/scrollbar` | [`Scrollbar`](#scrollbar-state) · [`scrollbar`](#scrollbar) |
| `view/controls/timeline` | [`Timeline`](timeline.md#timeline-state) · [`TimelineEvent`](timeline.md#timelineevent) · [`timeline`](timeline.md#timeline) |

Each module also has a separate import. Use `import view/controls/themes as t;`
for an application that needs only themes and styles. The complete import
exposes the same functions and places the list API under `c::virtual_list`.

See the [widget extension boundary](../../../docs/gui-core.md#extension-boundary),
the [layout reference](../layout.md) and the
[ownership tutorial](../../../skills/some-lang/references/02-ownership.md).

## Grids and wrapping rows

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

### `wrapping_row`

Move children to the next line when they no longer fit across the row.

`fn wrapping_row<M>(children: Array<View<M>>) -> Layout<M>`

**Args**
- `children` — Owned views in display order. A fragment contributes its
  children in place. An inset child occupies no space on a line.

**Returns** — A full-width layout. The tallest item determines the height
of each line. Use `.spacing(n)` for both gaps. Use `.align_x(...)` to
position each line and `.align_y(...)` to position items on that line.
`Stretch` on the vertical axis expands automatic heights.
The layout uses the measured width of an automatic child up to the
line width. A child with fill width requests the entire line. A fixed
width or minimum can overflow. Call `.clip()` to restrict the overflow.
On an unbounded axis the layout uses natural sizes. An empty row
requests zero content height.

**Example — wrap removable filters**

```some-lang
import view;
import view/controls as c;
import /fmt/raw as out;

fn main() -> void {
    let filters = c::wrapping_row([
        c::chip("Paved", 1).into_view(),
        c::chip("No stairs", 2).into_view(),
        c::chip("Shaded", 3).into_view(),
    ]).spacing(6).width(180).into_view();
    out::write_i64(len(&filters.bindings[..]) as i64);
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

### `Palette` state

Keep the selection and pending drag across compatible builds.

`struct Palette { private selection: Option<i64>; private drag: Option<Drag>; }`

The mounted palette tracks the selected swatch by ID. A drag also
retains the source ID and the grab point. Removing the source cancels
the drag. Use [`palette`](#palette) or [`selected_palette`](#selected_palette)
to initialize this state.

### `PaletteEvent`

Report a selection or a request to move a swatch.

`enum PaletteEvent { Select(i64), Reorder(i64, i64) }`

- `Select(id)` — The stable ID of the activated swatch.
- `Reorder(source, target)` — Move the source swatch to the original index
  of the target swatch. Call [`reorder`](#reorder) with the two IDs to update the model.

### `palette`

Build a grid of selectable and draggable color tiles.

`fn palette<M>(items: &[Swatch], columns: usize) -> Custom<Palette, M>`

**Args**
- `items` — A borrowed slice of swatches with distinct IDs.
- `columns` — Positive number of columns.

**Returns** — A custom builder with fill width and a default height of
96 logical units per row. An empty palette has zero natural height.
The builder copies each ID and color. It retains no borrow of `items`.

**Failure** — Duplicate IDs or zero columns abort construction.

Use [`.on_event(...)`](../builders.md#custom_event) to bind a function of
type `fn(PaletteEvent) -> M`. The mounted widget keeps the selected ID
through a reorder.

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

fn action(event: c::PaletteEvent) -> Msg {
    match (event) {
        c::PaletteEvent::Select(id) => Msg::Choose(id),
        c::PaletteEvent::Reorder(a, b) => Msg::Move(a, b),
    }
}

fn main() -> void {
    let items = c::swatches();
    let tiles = c::palette(&items[..], 4).on_event(action).into_view();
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

`fn selected_palette<M>(items: &[Swatch], columns: usize, selected: i64) -> Custom<Palette, M>`

**Args**
- `items` — Swatches with distinct stable IDs.
- `columns` — Positive number of columns.
- `selected` — ID to mark on the first frame and each refresh.

**Returns** — A builder with the same dimensions and events as
[`palette`](#palette). The control copies the input. If the ID is absent,
no tile has a check mark. Activation then selects the first available tile.
Update the selected ID in the model when handling a selection message.

**Failure** — Same as [`palette`](#palette).

**Example — activate the initial selection**

This test calls [`interact`](../widget.md#interact) on the builder's
typed [instance](../widget.md#instance-struct) before `.into_view()`.

```some-lang
import /fmt/raw as out;
import view;
import view/controls/palette as c;

fn main() -> void {
    let items = c::swatches();
    let @tiles = c::selected_palette::<i64>(&items[..], 4, 9);
    let input = Interaction { phase: Phase::Activate, bounds: platform::rect(0.0, 0.0, 480.0, 576.0),
        input: widget_input(), region: Option::None, displayed_range: platform::no_range(), focused: true,
        inside: true, reduced_motion: false };
    let reply = interact(&mut tiles.widget.state, &tiles.widget.props, &input);
    match (reply.event) {
        Option::Some(c::PaletteEvent::Select(id)) => out::write_i64(id),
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

### `Scrollbar` state

Keep the pointer position and the grab point on the thumb during a drag.

`struct Scrollbar { private grab: Option<Grab>; }`

The [`scrollbar`](#scrollbar) builder starts with no grab. The model
owns the offset. Rebuilding with a new offset preserves the grab.

### `scrollbar`

Build a vertical track with a draggable thumb.

`fn scrollbar<M>(total: f64, offset: f64, step: f64) -> Custom<Scrollbar, M>`

**Args**
- `total` — Total content height in logical units.
- `offset` — Vertical offset measured from the start of the content.
- `step` — Positive distance per Up or Down key press, in logical units.

**Returns** — A 16-unit wide, fill-height control. The height assigned to
the track defines the viewport. Use [`.on_event(...)`](../builders.md#custom_event)
to receive each requested offset as an `f64` in logical units.
Store the new offset in the model. On the next build, pass the offset
to both the scrollable content and the track.
Home and End select the limits. When all content fits, the thumb disappears
and Tab skips the track. A press uses the thumb position in the displayed
frame. Releasing the pointer without moving it preserves a more recent
wheel or model update. Cancellation keeps the last published position.
The accessible slider reports the same offset and step in logical units.
Its maximum is the total height minus the viewport height, with a lower
limit of zero. A resize updates the range. An accessibility request to
set, increase or decrease the value calls the same handler.
See the [station archive](../../../examples/gui_lists/) for a complete window.

**Failure** — Negative total height, nonpositive step or nonfinite
arguments abort construction.

**Example — bind the track and viewport to one offset**

```some-lang
import /fmt/raw as out;
import view;
import view/controls/scrollbar as c;

fn scrolled(y: f64) -> f64 { y }

fn main() -> void {
    let body: View<f64> = text("Content").height(600).into_view();
    let port = scrollable(move body).offset_y(50.0).on_scroll(scrolled)
        .width(layout::Length::Fill).height(layout::Length::Fill).into_view();
    let track = c::scrollbar(600.0, 50.0, 25.0).on_event(scrolled).into_view();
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
some-lang run --manifest-path packages/view/some.toml --entry controls-icons
some-lang run --manifest-path packages/view/some.toml --entry controls-virtual_list
some-lang run --manifest-path packages/view/some.toml --entry controls-scrollbar
some-lang run --manifest-path packages/view/some.toml --entry controls-timeline
```

[Input tests](tests/palette.lang) exercise pointer capture, cancellation,
reordering, directed activation and retired IDs. [Drawing tests](tests/drawing.lang)
check clipped regions, text offsets, drag previews and theme colors.
The [Qt interaction test](../../../examples/gui/tests/interaction.lang)
activates a color through its accessible button before dragging another tile.
