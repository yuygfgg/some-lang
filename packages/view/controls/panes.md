# Split panes and separators

Use `import view;` and `import view/controls/panes as p;` to divide a
window into resizable panes or separate neighboring controls. The model
owns the divider position. Each pane keeps its own child views.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Divide an area | [`SplitAxis`](#splitaxis) · [`split_pane`](#split_pane) |
| Separate controls | [`spacer`](#spacer) · [`horizontal_rule`](#horizontal_rule) · [`vertical_rule`](#vertical_rule) |

See [layout lengths](../layout.md#length), [custom layout](../custom_layout.md),
[ownership](../../../skills/some-lang/references/02-ownership.md)
and the [gallery's records page](../../../examples/gui/records.lang).

## Resizable panes

### `SplitAxis`

Choose the axis along which the divider moves.

`enum SplitAxis { Horizontal, Vertical }`

- `Horizontal` places the first pane on the left and the second on the right.
- `Vertical` places the first pane above the second.

### `split_pane`

Arrange two clipped views around a draggable divider.

```text
fn split_pane<M>(label: &[u8], axis: SplitAxis, percent_first: i64, first: View<M>,
    second: View<M>, on_resize: fn(i64) -> M) -> Layout<M>
```

**Args**
- `label` — Accessible name for the divider. The builder copies the bytes.
- `axis` — [Split direction](#splitaxis).
- `percent_first` — Percentage of the space left after the divider.
  The control clamps this value to 0 through 100.
- `first` — Owned view for the left or upper pane.
- `second` — Owned view for the right or lower pane.
- `on_resize` — Owned callback that converts a proposed percentage to a message.
  Store the percentage in the model to move the divider.

**Returns** — A layout that fills both axes. Set a height when placing
the split in a vertical scroller. Each pane stretches automatic children
and clips overflow. Children keep their bindings. The divider reserves
12 logical units, or the entire span if the split is smaller. The control
keeps both panes mounted at the endpoints.

Drag the handle to resize. A double-click requests equal sizes.
The arrow keys change the position by one percentage point. Page Up
adds ten points. Page Down subtracts ten. Home and End request the
endpoints. Escape ends a drag and preserves the last accepted size.
The divider also accepts [accessible value actions](../widget.md#valueaction).

**Example — give a sidebar one quarter of the available width**

```some-lang
import view;
import view/controls/panes as p;
import /fmt/raw as out;

fn main() -> void {
    let list = button("Choose").on_press(-1).into_view();
    let page = text("Preview").into_view();
    let split = p::split_pane("Sidebar", p::SplitAxis::Horizontal,
        25, move list, move page, |n| n).height(320).into_view();
    out::write_i64(len(&split.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
2
```

## Spacing and rules

### `spacer`

Reserve flexible space between siblings.

`fn spacer<M>() -> Layout<M>`

**Returns** — An empty layout with both dimensions set to `Fill`.
Set one dimension explicitly to fix the gap on that axis.
The spacer accepts no input.

### `horizontal_rule`

Draw a horizontal line in the inherited outline color.

`fn horizontal_rule<M>() -> Layout<M>`

**Returns** — A passive layout with fill width and a height of one
logical unit. Use `.height(...)` for a thicker rule.

### `vertical_rule`

Draw a vertical line in the inherited outline color.

`fn vertical_rule<M>() -> Layout<M>`

**Returns** — A passive layout with fill height and a width of one
logical unit. Use `.width(...)` for a thicker rule.

**Example — separate toolbar groups**

```some-lang
import view;
import view/controls/panes as p;
import /fmt/raw as out;

fn main() -> void {
    let bar = row([
        button("Back").on_press(1).into_view(),
        p::spacer().into_view(),
        p::vertical_rule().height(18).into_view(),
        button("Next").on_press(2).into_view(),
    ]).height(40).into_view();
    let group = column([move bar, p::horizontal_rule().into_view()]).into_view();
    out::write_i64(len(&group.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
2
```
