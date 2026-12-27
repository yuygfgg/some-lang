# Form controls

Use `import view;` and `import view/controls/forms as forms;` for model-driven
choices, sliders and progress bars. The [Reading Room example](../../../examples/gui/README.md#try-the-form-controls)
combines all five controls in one window.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Independent choices | [`checkbox`](#checkbox) · [`switch`](#switch) |
| Exclusive choices | [`radio`](#radio) |
| Numeric values | [`Slider`](#slider-state) · [`slider`](#slider) · [`progress`](#progress) |

See [message ownership](../README.md#application),
[button activation](../builders.md#on_press),
[widget events](../builders.md#custom_event) and the
[ownership tutorial](../../../skills/some-lang/references/02-ownership.md).

## Choices

Each choice uses one [checkable button](../builders.md#checkable).
The indicator and caption share the same focus target and accessible name.
Use Tab and Shift+Tab to move focus. Press Space or Enter to activate the
focused choice. The application applies the new value during `update`.
Omit `.on_press(...)` to disable a choice.

### `checkbox`

Build an independent selection with a check mark.

`fn checkbox<M>(label: &[u8], checked: bool) -> Button<M>`

**Args**
- `label` — UTF-8 caption and accessible name. The button copies the bytes.
- `checked` — Current selection from the model.

**Returns** — A button that displays the current selection.

### `switch`

Build an on/off control for a setting that takes effect immediately.

`fn switch<M>(label: &[u8], on: bool) -> Button<M>`

**Args**
- `label` — UTF-8 caption and accessible name to copy.
- `on` — Current setting. True places the indicator on the right.

**Returns** — A button with a switch indicator.

### `radio`

Build one option in a set of mutually exclusive choices.

`fn radio<M>(label: &[u8], selected: bool) -> Button<M>`

**Args**
- `label` — UTF-8 caption and accessible name to copy.
- `selected` — True when this option matches the model's selection.

**Returns** — A radio button. Store one selected key in the model for
the entire set. Send the target key on activation. Each button has its
own tab stop.

**Example — describe two preferences and one radio set**

```some-lang
import view;
import view/controls/forms as forms;
import /fmt as fmt;

enum Msg { Numbers, Dark, Font(i64) }

fn preferences(numbers: bool, dark: bool, font: i64) -> View<Msg> {
    column([
        forms::checkbox("Page numbers", numbers).on_press(Msg::Numbers).into_view(),
        forms::switch("Dark mode", dark).on_press(Msg::Dark).into_view(),
        forms::radio("System", font == 0).on_press(Msg::Font(0)).into_view(),
        forms::radio("Monospace", font == 1).on_press(Msg::Font(1)).into_view(),
    ]).into_view()
}

fn main() -> void {
    let view = preferences(true, false, 1);
    @(fmt::println) { len(&view.bindings[..]) };
}
```

```output
4
```

## Numeric values

See also the [vertical slider, interval, stepper, rating and ring](values.md).
The [math library](../../../std/math/README.md#intervals-and-steps)
provides the same rounding and step rules for use outside a view.

Both controls use integers. The limits, their difference and the step
must fit within the exact integer range from −9,007,199,254,740,991 to
9,007,199,254,740,991. The backend uses floating-point coordinates and
[numeric values](../platform/README.md#valuerange-struct).
The application supplies a separate visible caption when needed.

### `Slider` state

Keep the grab point on the thumb and the latest pointer position.

`struct Slider { private grab: Option<bar::Grab>; }`

The [`slider`](#slider) builder starts with no grab. A compatible build
can update the range during a drag. Release or cancellation ends the grab.
A release at the last pointer position sends no extra edit, even if a
rebuild moved the track. The internal module `bar` defines the grab record.

### `slider`

Build a horizontal slider with a draggable thumb.

`fn slider<M>(label: &[u8], minimum: i64, maximum: i64, current: i64, step: i64) -> Custom<Slider, M>`

**Args**
- `label` — UTF-8 accessible name to copy.
- `minimum` — Value at the left edge.
- `maximum` — Value at the right edge. Equal limits disable the slider.
- `current` — Displayed model value. The control clamps it to the range.
- `step` — Positive distance between adjacent stops, starting at `minimum`.
  The final interval can be shorter.

**Returns** — A full-width slider with a default height of 28 logical
units. Use [`.on_event(...)`](../builders.md#custom_event) to convert each
proposed `i64` value to a message. The application supplies the resulting
value on rebuild.

Click the track to choose the nearest stop. Dragging starts at the point
where the pointer grabbed the thumb. Left and Down move back one stop.
Right and Up advance one stop. Page Up advances ten stops. Page Down moves
back ten stops. Home and End select the limits. Accessibility clients can
set a value or request a single step.

**Failure** — Reversed limits, a nonpositive step or values outside the
exact range described above abort construction.

### `progress`

Build a read-only progress bar.

`fn progress<M>(label: &[u8], minimum: i64, maximum: i64, current: i64) -> View<M>`

**Args**
- `label` — UTF-8 accessible name to copy.
- `minimum` — Value at zero progress.
- `maximum` — Value at completion. It must exceed `minimum`.
- `current` — Displayed model value. The control clamps it to the range.

**Returns** — A finished view with a default height of six logical units.
The bar exposes its value to accessibility clients. It accepts no focus
or adjustment requests.

**Failure** — Equal or reversed limits or limits outside the exact range
described above abort construction.

**Example — share a model value between a slider and a progress bar**

```some-lang
import view;
import view/controls/forms as forms;
import /fmt as fmt;

enum Msg { Page(i64) }

fn screen(page: i64) -> View<Msg> {
    column([
        forms::slider("Page", 1, 12, page, 1).on_event(|n| Msg::Page(n)).into_view(),
        forms::progress("Reading progress", 0, 12, page),
    ]).into_view()
}

fn main() -> void {
    let view = screen(4);
    @(fmt::println) { len(&view.bindings[..]) };
}
```

```output
1
```
