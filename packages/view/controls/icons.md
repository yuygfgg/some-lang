# Icons and icon buttons

Use `import view;` and `import view/controls/icons as c;` for scalable
symbols and buttons. The complete `view/controls` import exposes the same
API. Try the [icon gallery](../../../examples/gui/README.md#try-the-icon-gallery)
to compare the artwork at different sizes.

## Quick lookup

| Task | Reference |
| --- | --- |
| Choose a symbol | [`Icon`](#icon-enum) · [`icon`](#icon) |
| Add an action | [`icon_button`](#icon_button) · [`button_with_icon`](#button_with_icon) |
| Use your own artwork | [Inline SVG](../builders.md#svg) · [SVG file](../builders.md#svg_file) · [Canvas](../builders.md#canvas) |
| Paint into a scene | [`draw_icon`](#draw_icon) · [Vector paths](../platform/vector.md) |
| Edit a built-in symbol | [SVG sources](#edit-a-built-in-symbol) |

See [button styles](../styles.md), [activation](../builders.md#on_press)
and the [interfaces tutorial](../../../skills/some-lang/references/06-interfaces.md).

## Symbols

### `Icon` enum

Select one of 35 built-in vector drawings.

```text
enum Icon {
    Left, Right, Up, Down, DoubleLeft, DoubleRight, Sort, Check, Close, Search, Plus, Minus, Calendar,
    Settings, Download, Upload, Save, Folder, File, Copy, Trash, Edit, Share, Refresh,
    Home, Menu, More, Play, Pause, Stop, Heart, Star, User, Bell, Info,
}
```

| Group | Variants |
| --- | --- |
| Navigation | `Left`, `Right`, `Up`, `Down`, `DoubleLeft`, `DoubleRight`, `Home` |
| Files and transfers | `Download`, `Upload`, `Save`, `Folder`, `File`, `Copy`, `Share` |
| Editing | `Plus`, `Minus`, `Edit`, `Trash`, `Check`, `Close` |
| Tools | `Settings`, `Menu`, `More`, `Search`, `Sort`, `Refresh`, `Calendar` |
| Playback | `Play`, `Pause`, `Stop` |
| Status and account | `Heart`, `Star`, `Bell`, `User`, `Info` |

The [Qt backend](../qt/README.md#static-svg) bundles all 35 [SVG files](icons/)
with the program. It reads each document at run time through the same
renderer as [`svg_file`](../builders.md#svg_file). The program can start
in any directory.

### `icon`

Create a passive graphic for a view or a button.

`interface<I> fn icon(source: I) -> Label;`

**Args**
- `source` — A built-in [`Icon`](#icon-enum) or an owned [`Label`](../builders.md#label-struct).
  An application can also implement `icon` for its own type.

**Returns** — A built-in symbol creates a 14 by 14 SVG label. The symbol
uses the inherited foreground color. A supplied label keeps its dimensions and
becomes decorative. Use `.width(n).height(n)` to size the graphic in
logical units. A non-square box centers the built-in symbol.

**Example — color a standalone status icon**

```some-lang
import view;
import view/controls/icons as c;
import /fmt as fmt;

fn main() -> void {
    let mark: View<i64> = c::icon(c::Icon::Check).width(24).height(24)
        .foreground(0xff087858).into_view();
    @(fmt::println) { len(&mark.bindings[..]) };
}
```

```output
0
```

## Buttons

### `icon_button`

Build a square button with a graphic and an accessible name.

`fn icon_button<I: icon, M>(label: &[u8], source: I) -> Button<M>`

**Args**
- `label` — UTF-8 action name to copy. Use a descriptive name even
  when the button has a tooltip.
- `source` — Graphic accepted by [`icon`](#icon). The button takes ownership.

**Returns** — A 38 by 38 [button](../builders.md#button-struct) with a
centered 20 by 20 graphic. The button owns focus and pointer input.
Add `.on_press(message)` to enable it. Use Enter or Space to activate
the focused button.

**Example — add a settings button with a hint**

```some-lang
import view;
import view/controls as c;
import /fmt as fmt;

enum Msg { Settings }

fn main() -> void {
    let action = c::icon_button("Settings", c::Icon::Settings)
        .style(secondary).on_press(Msg::Settings).into_view().tooltip("Settings");
    @(fmt::println) { len(&action.bindings[..]) };
}
```

```output
1
```

### `button_with_icon`

Place a graphic to the left of a visible button caption.

`fn button_with_icon<I: icon, M>(label: &[u8], source: I) -> Button<M>`

**Args**
- `label` — UTF-8 text to copy for the caption and accessible name.
- `source` — Owned graphic accepted by [`icon`](#icon).

**Returns** — A button with a 20 by 20 graphic, an eight-unit gap and
the caption. The caption and graphic share one activation target.
The application handles the message and performs the action.

**Example — bind a download and a custom SVG action**

```some-lang
import view;
import view/controls as c;
import /fmt as fmt;

enum Msg { Download, Open }

fn main() -> void {
    let arrow = svg(r#"<svg viewBox="0 0 24 24"><path fill="currentColor" d="M6 3L21 12L6 21Z"/></svg>"#);
    let tools = row([
        c::button_with_icon("Download", c::Icon::Download).on_press(Msg::Download).into_view(),
        c::icon_button("Open", move arrow).on_press(Msg::Open).into_view(),
    ]).spacing(8).into_view();
    @(fmt::println) { len(&tools.bindings[..]) };
}
```

```output
2
```

## Custom drawing

### `draw_icon`

Append a built-in symbol directly to a scene.

`fn draw_icon(s: &mut p::Scene, bounds: p::Rect, color: u32, kind: Icon) -> void`

**Args**
- `s` — Destination from `import view/platform as p;`.
- `bounds` — Finite logical rectangle for the centered drawing.
- `color` — Straight-alpha foreground color in `0xAARRGGBB` form.
- `kind` — Built-in [symbol](#icon-enum).

**Effect** — Appends one [SVG command](../platform/README.md#draw-struct)
and copies the resource path into the scene. A nonpositive width or
height produces no commands.

**Example — add an upload symbol to a custom scene**

```some-lang
import view/controls/icons as c;
import view/platform as p;
import /fmt as fmt;

fn main() -> void {
    let @scene = p::scene(1);
    c::draw_icon(&mut scene, p::rect(8.0, 8.0, 24.0, 24.0), 0xff5245cf, c::Icon::Upload);
    @(fmt::println) { scene.commands[0].op };
}
```

```output
27
```

## Edit a built-in symbol

1. Edit the corresponding [SVG file](icons/). See [search.svg](icons/search.svg),
   [download.svg](icons/download.svg) and [settings.svg](icons/settings.svg).
2. Use `currentColor` for each stroke or fill that follows the theme.
3. Rebuild the [icon gallery](../../../examples/gui/README.md#try-the-icon-gallery)
   to see the change.

For artwork that can change while the application runs, pass the document
to [`svg`](../builders.md#svg) or a local path to [`svg_file`](../builders.md#svg_file).
