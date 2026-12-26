# Themes and paint

Use `import view;` to choose a window palette, change one subtree or
supply a paint function. Colors use straight alpha in `0xAARRGGBB` order.
All distances use logical units.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Choose a palette | [`Theme`](#theme-struct) · [`light_theme`](#light_theme) · [`dark_theme`](#dark_theme) |
| Change roles | [`theme`](#theme) · [`.accent`](#set_accent) · [`.reduced_motion`](#set_motion) · [`inherit_theme`](#inherit_theme) |
| Type and geometry | [`.monospace`](#set_monospace) · [`.density`](#set_density) · [`.gap`](#set_gap) · [`.button_radius`](#set_button_radius) |
| Shadows | [`.shadow_color`](#set_shadow_color) · [`.shadow`](#set_shadow) |
| Describe paint | [`Paint`](#paint-struct) · [`paint`](#paint) · [`merge`](#merge) |
| Set fields | [`.background`](#background) · [`.color`](#color) · [`.radius`](#radius) · [`.border`](#border) · [`.focus_ring`](#focus_ring) |
| Style a button | [`ButtonStatus`](#buttonstatus) · [`primary`](#primary) · [`secondary`](#secondary) · [Resolution order](#resolution-order) |

See the [application guide](README.md), [builder selectors](builders.md),
[layout rules](layout.md) and [custom widgets](widget.md).
The [closures tutorial](../../skills/some-lang/references/05-iteration.md) explains
how a function value owns captured data.

## Themes

### `Theme` struct

Store a complete theme or a patch for selected roles.

```text
struct Theme {
    roles: u32; background: u32; surface: u32; foreground: u32;
    secondary: u32; accent: u32; hover_accent: u32; down_accent: u32;
    on_accent: u32; muted: u32; outline: u32; focus: u32;
    font_size: f64; reduced_motion: bool; monospace: bool;
    spacing: i64; density: f64; button_radius: i64; shadow_color: u32;
}
```

`roles` is a bit mask. Zero inherits every role. `0x3ffff` specifies all
roles. A patch can set an explicit transparent color. When assigning a
field directly, also set its bit in `roles`.

| Bit | Field | Purpose |
| --- | --- | --- |
| 1 | `background` | Window background |
| 2 | `surface` | Control and panel background |
| 4 | `foreground` | Default text |
| 8 | `secondary` | Supporting text and placeholders |
| 16 | `accent` | Active primary control |
| 32 | `hover_accent` | Hovered primary control |
| 64 | `down_accent` | Pressed primary control |
| 128 | `on_accent` | Text over the accent |
| 256 | `muted` | Disabled control color |
| 512 | `outline` | Control border |
| 1024 | `focus` | Focus ring |
| 2048 | `font_size` | Positive text size in logical units |
| 4096 | `reduced_motion` | Use immediate page changes and inform custom widgets |
| 8192 | `monospace` | Use the system fixed-pitch family. Default is false. |
| 16384 | `spacing` | Default gap between children in logical units. Default is 0. |
| 32768 | `density` | Multiplier for built-in padding. Default is 1. |
| 65536 | `button_radius` | Default button corner radius. Default is 9. |
| 131072 | `shadow_color` | Default button shadow. Zero disables the shadow. |

### `light_theme`

Create the complete light palette.

`fn light_theme() -> Theme`

**Returns** — A theme with light surfaces, dark text, a font size of 15
and reduced motion off.

### `dark_theme`

Create the complete dark palette.

`fn dark_theme() -> Theme`

**Returns** — A theme with dark surfaces, light text, a font size of 15
and reduced motion off.

### `theme`

Start an empty theme patch.

`fn theme() -> Theme`

**Returns** — A value with `roles = 0`. The resolver ignores stored fields
whose bits are clear. Use [`inherit_theme`](#inherit_theme) before reading
the effective colors.

### `set_accent`

Set the active accent and mark its role as present.

`fn set_accent(@t: Theme, color: u32) -> Theme = .accent`

**Args**
- `t` — Theme or patch to update.
- `color` — Packed active accent color.

**Returns** — The updated value. Hover, press and text colors keep their
own roles. Check the contrast of `on_accent` when changing the accent.

### `set_motion`

Set the motion preference for a window or subtree.

`fn set_motion(@t: Theme, reduce: bool) -> Theme = .reduced_motion`

**Args**
- `t` — Theme or patch to update.
- `reduce` — `true` skips carousel slides. `false` permits the configured transition.

**Returns** — The updated value with the motion role present.

A window that requests reduced motion suppresses slides throughout
the window. On macOS, the system preference takes precedence over the
window and subtree settings.

### `set_monospace`

Choose the font family for a subtree.

`fn set_monospace(@t: Theme, fixed: bool) -> Theme = .monospace`

**Args**
- `t` — Theme or patch to update.
- `fixed` — Use the system fixed-pitch family for true. Use the default
  application family for false.

**Returns** — The updated theme. Text measurement, drawing and input
method queries use the same family.

### `set_gap`

Set the default space between children.

`fn set_gap(@t: Theme, units: i64) -> Theme = .gap`

**Args**
- `t` — Theme or patch to update.
- `units` — Nonnegative gap in logical units.

**Returns** — A theme with a default for rows, columns and custom layouts.
An explicit [`.spacing(0)`](builders.md#spacing) removes the gap.

### `set_density`

Scale the built-in padding of buttons and text fields.

`fn set_density(@t: Theme, factor: f64) -> Theme = .density`

**Args**
- `t` — Theme or patch to update.
- `factor` — Finite nonnegative multiplier. For example, 0.5 halves
  the padding.

**Returns** — The updated theme. Explicit [padding](builders.md#padding)
keeps its specified size.

### `set_button_radius`

Set the default button radius.

`fn set_button_radius(@t: Theme, units: i64) -> Theme = .button_radius`

**Args**
- `t` — Theme or patch to update.
- `units` — Nonnegative corner radius in logical units.

**Returns** — The updated theme. An explicit radius or button style can
replace the default.

### `set_shadow_color`

Set the color of the default button shadow.

`fn set_shadow_color(@t: Theme, color: u32) -> Theme = .shadow_color`

**Args**
- `t` — Theme or patch to update.
- `color` — Shadow in `0xAARRGGBB` form. Use zero to disable it.

**Returns** — The updated theme. The default shadow has a vertical
offset of 2 and a Gaussian standard deviation of 3 logical units.

### `inherit_theme`

Apply a patch to the inherited roles.

`fn inherit_theme(@t: Theme, patch: Theme) -> Theme`

**Args**
- `t` — Base theme or earlier patch.
- `patch` — Roles to replace. A complete theme replaces all roles.

**Returns** — The combined value with both role masks joined by bitwise
OR. Fields present in `patch` take priority.

**Example — preserve the parent surface**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let parent = dark_theme();
    let local = theme().accent(0xff8cddca).reduced_motion(true);
    let effective = inherit_theme(parent, local);
    if (effective.surface != parent.surface || !effective.reduced_motion) { abort(); }
    @(fmt::println) { effective.font_size as i64 };
}
```

```output
15
```

## Paint

### `Paint` struct

Describe the visible properties of one control.

```text
struct Paint {
    fields: u32; fill: u32; foreground: u32; radius: f64;
    border: u32; weight: f64; ring: u32;
    shadow: u32; shadow_x: f64; shadow_y: f64; shadow_sigma: f64;
}
```

`fields` marks the properties to replace. Bit 1 sets `fill`, bit 2 sets
`foreground` and bit 4 sets the corner `radius`. Bit 8 sets both the
`border` color and its `weight` in logical units. Bit 16 sets the `ring`
color. Bit 32 sets the shadow color, signed offsets and Gaussian standard
deviation together. The radius, weight and standard deviation must be
finite and nonnegative.

### `paint`

Start an empty paint description.

`fn paint() -> Paint`

**Returns** — A value with all fields set to zero. An unset property
leaves a lower-priority property in effect.

### `background`

Choose the fill color.

`fn background(@p: Paint, color: u32) -> Paint = .background`

**Args**
- `p` — Paint to update.
- `color` — Packed color. Zero clears a previous fill.

**Returns** — Paint with the fill bit set.

### `color`

Choose the foreground color for text and descendants.

`fn color(@p: Paint, color: u32) -> Paint = .color`

**Args**
- `p` — Paint to update.
- `color` — Packed foreground color.

**Returns** — Paint with the foreground bit set.

### `radius`

Round the corners of the painted shape.

`fn radius(@p: Paint, units: i64) -> Paint = .radius`

**Args**
- `p` — Paint to update.
- `units` — Nonnegative logical radius. Zero gives square corners.

**Returns** — Paint with the radius bit set. Keep the radius consistent
across button states. The active paint supplies the layout radius.

### `border`

Set the outline color and width together.

`fn border(@p: Paint, color: u32, width: f64) -> Paint = .border`

**Args**
- `p` — Paint to update.
- `color` — Packed border color.
- `width` — Finite nonnegative logical width. Zero removes the border.

**Returns** — Paint with both border properties set. The stroke fits
inside the bounds and adds no padding.

### `focus_ring`

Choose the color of the focus indicator.

`fn focus_ring(@p: Paint, color: u32) -> Paint = .focus_ring`

**Args**
- `p` — Paint to update.
- `color` — Packed ring color.

**Returns** — Paint with an explicit ring color. The default follows
`Theme.focus`. Keyboard focus and focused text fields use this indicator.

### `set_shadow`

Draw a shadow behind the control without changing its hit area.

`fn set_shadow(@p: Paint, color: u32, dx: f64, dy: f64, sigma: f64) -> Paint = .shadow`

**Args**
- `p` — Paint to update.
- `color` — Shadow color in `0xAARRGGBB` form. Zero clears an inherited shadow.
- `dx`, `dy` — Finite offsets in logical units. Positive values move right and down.
- `sigma` — Nonnegative Gaussian standard deviation in logical units. Zero
  produces a sharp edge.

**Returns** — The updated paint. A blurred shadow uses an isolated layer
and the [renderer filter budget](qt/renderer_tests/README.md#measure-full-frame-cpu-drawing).

**Example — override a default shadow**

```some-lang
import view;
import /fmt/raw as out;

fn main() -> void {
    let compact = theme().monospace(true).gap(6).density(0.5)
        .button_radius(4).shadow_color(0x30122538);
    let t = inherit_theme(light_theme(), compact);
    let normal = primary(&t, ButtonStatus::Active);
    let pressed = normal.shadow(0, 0.0, 0.0, 0.0);
    if (pressed.shadow != 0 || normal.shadow == 0 || !t.monospace) { abort(); }
    out::write_i64(t.spacing);
    out::write_bytes("\n");
}
```

```output
6
```

### `merge`

Apply explicit paint properties to a base.

`fn merge(@base: Paint, p: Paint) -> Paint`

**Args**
- `base` — Earlier paint.
- `p` — Higher-priority paint.

**Returns** — Paint with the combined field mask. Only properties marked
in `p` replace the corresponding properties in `base`.

**Example — clear a fill while keeping the border**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let panel = paint().background(0xffffffff).border(0xff446688, 2.0);
    let clear = merge(panel, paint().background(0));
    if (clear.fill != 0) { abort(); }
    @(fmt::println) { clear.weight as i64 };
}
```

```output
2
```

## Buttons

### `ButtonStatus`

Select the paint for the current button interaction.

`enum ButtonStatus { Active, Hovered, Pressed, Disabled }`

- `Active` — Enabled and idle.
- `Hovered` — The pointer is over the enabled control.
- `Pressed` — Pointer or keyboard activation is in progress.
- `Disabled` — The button has no press message.

Disabled takes priority over pressed. Pressed takes priority over hover.
A keyboard press can select the pressed paint without a pointer.

### `primary`

Paint a filled accent button.

`fn primary(t: &Theme, status: ButtonStatus) -> Paint`

**Args**
- `t` — Borrowed resolved theme.
- `status` — Button interaction state.

**Returns** — A fill from `accent`, `hover_accent`, `down_accent` or
`muted`. The label uses `on_accent`. The radius, ring and shadow use
`button_radius`, `focus` and `shadow_color`.

### `secondary`

Paint an outlined secondary button.

`fn secondary(t: &Theme, status: ButtonStatus) -> Paint`

**Args**
- `t` — Borrowed resolved theme.
- `status` — Button interaction state.

**Returns** — A one-unit outline, the theme button radius and the theme focus ring.
Active and disabled buttons use the surface color. Hover and press use a
translucent fill. Disabled text uses the muted color.

### Resolution order

1. The application picks the light or dark theme from the platform.
2. `.window_theme(...)` applies the application patch.
3. Each node applies its [`.theme(...)`](builders.md#local_theme) patch
   to the logical parent's theme. A popup retains its logical parent.
4. A button starts with `primary` for each status. A field starts with
   a surface fill, radius 8, a one-unit outline and the theme focus ring.
5. The runtime applies the [button](builders.md#button_style),
   [layout](builders.md#layout_style) or [viewport](builders.md#scroll_style)
   style function during a build.
6. Explicit builder paint such as `.fill(...)` or `.foreground(...)` wins
   regardless of selector order.
7. An unset foreground inherits the parent's effective foreground.
   The root uses its theme foreground as the fallback.

A button rule runs once per status during a build. A layout rule runs
once per build. Hover and press changes select stored paints. Keep style
functions independent of invocation count.

**Example — use a status rule on a button**

```some-lang
import view;
import /fmt as fmt;

enum Msg { Save }

fn save_style(t: &Theme, state: ButtonStatus) -> Paint {
    primary(t, state).border((*t).outline, 1.0)
}

fn main() -> void {
    let action = button("Save").on_press(Msg::Save).style(save_style).into_view();
    let t = light_theme();
    let down = save_style(&t, ButtonStatus::Pressed);
    if (down.fill != t.down_accent || action.root.span != 1) { abort(); }
    @(fmt::println) { down.weight as i64 };
}
```

```output
1
```
