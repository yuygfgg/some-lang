# Color controls

Use `import view;` and `import view/controls/colors as colors;` for a color
sample, a continuous editor or an anchored picker. Keep the editable
color as [`Hsva`](#hsva-struct). Convert to the platform's packed color
when painting or saving the result.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Color conversion | [`Hsva`](#hsva-struct) · [`hsva`](#hsva) · [`argb`](#argb) |
| Display and edit | [`color_swatch`](#color_swatch) · [`color_panel`](#color_panel) |
| Popup | [`ColorEvent`](#colorevent) · [`color_picker`](#color_picker) |

Use the [palette](README.md#palette) to select from preset colors.
See [message mapping](../../../docs/gui-design.md#compose-views),
[widget interactions](../widget.md), [gradients](../platform/vector.md#linear_gradient)
and the [interaction test](../tests/colors.lang).

## Color conversion

### `Hsva` struct

Store a hue, saturation, value and opacity independently.

`struct Hsva { hue: f64; saturation: f64; value: f64; alpha: f64; }`

- `hue` — Angle in degrees from 0 through 360. Both endpoints represent
  red. Green is 120 and blue is 240.
- `saturation` — Color intensity from 0 for gray to 1 for full saturation.
- `value` — Brightness from 0 for black to 1 for the brightest color at
  the selected hue and saturation.
- `alpha` — Opacity from 0 for transparent to 1 for opaque.

The controls clamp finite values to these ranges. Keep all four fields
when handling an edit. For example, setting the value to zero preserves
the current hue and saturation. Raising the value restores the color.

### `hsva`

Convert a packed platform color to editable components.

`fn hsva(color: u32) -> Hsva`

**Args**
- `color` — Straight-alpha color in `0xAARRGGBB` order.

**Returns** — A color with the same RGB components and opacity.
Gray colors start at hue zero. Black starts at zero saturation.
Transparent input retains its RGB components.

### `argb`

Pack editable components into a color for the view library.

`fn argb(value: Hsva) -> u32`

**Args**
- `value` — Editable color. Supply four finite components.

**Returns** — The clamped color in `0xAARRGGBB` order. Each channel
rounds to the nearest byte. A half step rounds up.

**Failure** — A nonfinite component aborts the call.

**Example — preserve hue while adjusting brightness**

```some-lang
import view/controls/colors as colors;
import /fmt as fmt;

fn main() -> void {
    let @color = colors::hsva(0xff00ff00);
    color.value = 0.0;
    @(fmt::println) { colors::argb(color) == 0xff000000 };
    color.value = 1.0;
    color.alpha = 0.5;
    @(fmt::println) { colors::argb(color) == 0x8000ff00 };
}
```

```output
true
true
```

## Display and edit

### `color_swatch`

Draw one noninteractive color sample.

`fn color_swatch(color: u32) -> Label`

**Args**
- `color` — Straight-alpha color in `0xAARRGGBB` order.

**Returns** — A 28 by 28 logical unit canvas with rounded corners.
A checkerboard shows through transparent parts of the sample.
Supply an adjacent caption or a button's accessible name.

**Example — put a sample on a button**

```some-lang
import view;
import view/controls/colors as colors;
import /fmt as fmt;

fn main() -> void {
    let tint: u32 = 0xb03658cf;
    let preview: View<u32> = colors::color_swatch(tint).into_view();
    let pick = button(move preview).label("Blue").on_press(tint).into_view();
    @(fmt::println) { pick.root.bound };
}
```

```output
true
```

### `color_panel`

Edit a color in place and display its current packed value.

`fn color_panel(label: &[u8], value: Hsva) -> View<Hsva>`

**Args**
- `label` — Borrowed UTF-8 prefix for accessible names. The panel copies
  the prefix.
- `value` — Current color from the model.

**Returns** — A full-width view with a saturation and value plane,
a hue slider, an alpha slider and a sample labeled `#AARRGGBB`.
Each edit sends the complete color. Store this color in the model to
update the sample and all three controls.

Drag across the plane to increase saturation. Drag up to increase
brightness. Pointer capture continues outside the plane. Releasing a
stationary pointer sends no duplicate edit. Cancellation stops the drag.
Use Tab and Shift+Tab to move focus.

| Focus | Input | Result |
| --- | --- | --- |
| Plane | Left or Right | Change saturation by one percentage point. |
| Plane | Down or Up | Change value by one percentage point. |
| Plane | Shift with an arrow | Change that component by ten percentage points. |
| Plane | Home or End | Set saturation to 0 or 1. |
| Plane | Page Down or Page Up | Set value to 0 or 1. |
| Hue slider | Arrow keys | Change hue by one degree. |
| Alpha slider | Arrow keys | Change opacity by one byte step out of 255. |
| Either slider | Page Down or Page Up | Change the channel by ten steps. |
| Either slider | Home or End | Move to that channel's minimum or maximum. |

**Failure** — A nonfinite component aborts construction.

**Example — map live edits to an application message**

```some-lang
import view;
import view/controls/colors as colors;
import /fmt as fmt;

enum Msg { Tint(colors::Hsva) }

fn main() -> void {
    let accent = colors::hsva(0xff3658cf);
    let editor = colors::color_panel("Accent", accent).map(|color| Msg::Tint(color));
    @(fmt::println) { len(&editor.bindings[..]) };
}
```

```output
1
```

## Popup

### `ColorEvent`

Report a color picker action.

`enum ColorEvent { Open, Change(Hsva), Apply(Hsva), Dismiss }`

- `Open` — Copy the saved color into the draft and open the panel.
- `Change(color)` — Replace the draft with the edited color.
- `Apply(color)` — Save the displayed value and close the panel.
- `Dismiss` — Close the panel and keep the saved color.

### `color_picker`

Show a sample button and an optional popover with Apply and Cancel actions.

`fn color_picker(label: &[u8], value: Hsva, open: bool) -> View<ColorEvent>`

**Args**
- `label` — Borrowed UTF-8 name. The button copies it and appends the
  current color code.
- `value` — Draft while open and saved color while closed.
- `open` — Show the panel when true.

**Returns** — A full-width trigger with an optional
[`color_panel`](#color_panel). Pressing Cancel, pressing Escape or
clicking outside the popup sends `Dismiss`. Closing the popup restores
focus to the trigger. A short window can scroll to the actions.

**Failure** — A nonfinite component aborts construction.

**Example — discard an edit on dismissal**

```some-lang
import view;
import view/controls/colors as colors;
import /fmt as fmt;

struct Model { saved: colors::Hsva; draft: colors::Hsva; open: bool; }

fn update(m: &mut Model, event: colors::ColorEvent) -> void {
    match (event) {
        colors::ColorEvent::Open => { (*m).draft = (*m).saved; (*m).open = true; },
        colors::ColorEvent::Change(color) => { (*m).draft = color; },
        colors::ColorEvent::Apply(color) => { (*m).saved = color; (*m).open = false; },
        colors::ColorEvent::Dismiss => { (*m).open = false; },
    }
}

fn screen(m: &Model) -> View<colors::ColorEvent> {
    let color = if ((*m).open) { (*m).draft } else { (*m).saved };
    colors::color_picker("Accent", color, (*m).open)
}

fn main() -> void {
    let blue = colors::hsva(0xff3658cf);
    let @m = Model { saved: blue, draft: blue, open: false };
    update(&mut m, colors::ColorEvent::Open);
    update(&mut m, colors::ColorEvent::Change(colors::hsva(0xff00ff00)));
    update(&mut m, colors::ColorEvent::Dismiss);
    let trigger = screen(&m);
    @(fmt::println) { colors::argb(m.saved) == 0xff3658cf };
}
```

```output
true
```
