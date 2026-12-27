# Numeric controls and progress indicators

Use `import view;` and `import view/controls/values as v;` to adjust a
number, select an interval or report progress. The application owns
the values. Each control copies its UTF-8 accessible name. Add a visible
caption with [`text`](../builders.md#text) when needed.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Vertical slider | [`VerticalSlider`](#verticalslider-state) · [`vertical_slider`](#vertical_slider) |
| Interval | [`RangeChange`](#rangechange) · [`range_slider`](#range_slider) |
| Step buttons | [`Stepper`](#stepper-state) · [`stepper`](#stepper) · [`formatted_stepper`](#formatted_stepper) |
| Stars | [`Rating`](#rating-state) · [`rating`](#rating) |
| Progress | [`progress_ring`](#progress_ring) · [`spinner`](#spinner) |

See the [horizontal slider](forms.md#slider), [progress bar](forms.md#progress),
[widget events](../widget.md#events), [interaction tests](../tests/values.lang)
and [ownership tutorial](../../../skills/some-lang/references/02-ownership.md).

## Numeric input

The limits, their difference and the step must fit in the exact integer
range from −9,007,199,254,740,991 through 9,007,199,254,740,991. The
platform represents [accessible values](../platform/README.md#valuerange-struct)
as floating-point numbers.

Controls clamp the displayed value to the limits. An in-range value can
lie between stops. The [standard math library](../../../std/math/README.md#intervals-and-steps)
defines how the controls round and advance values.
A change sends a proposed value to the application.
Apply the proposal in `update` to display it on the next build.
Unchanged values send no event. Equal limits disable an input.

| Input | Effect |
| --- | --- |
| Left or Down | Move to the previous stop. |
| Right or Up | Move to the next stop. |
| Page Down or Page Up | Move back or forward ten stops. |
| Home or End | Select the first or last permitted value. |
| Accessibility increment or decrement | Move one stop. |
| Accessibility set value | Choose the nearest stop. A tie selects the larger value. Ignore nonfinite requests. |

### `VerticalSlider` state

Keep the offset from the thumb center and the last pointer position.

`struct VerticalSlider { private grab: Option<bar::Grab>; }`

The slider starts without a grab. A compatible rebuild keeps the grab.
Release or cancellation clears it. The internal module `bar` defines
the grab record shared by the sliders.

### `vertical_slider`

Build an upright slider with the largest value at the top.

`fn vertical_slider<M>(label: &[u8], minimum: i64, maximum: i64, current: i64, step: i64) -> Custom<VerticalSlider, M>`

**Args**
- `label` — Accessible name.
- `minimum` — Value at the bottom.
- `maximum` — Value at the top.
- `current` — Current model value.
- `step` — Positive interval between stops, starting at `minimum`.
  The final interval can be shorter.

**Returns** — A slider builder with a width of 28 logical units.
The slider fills the available height. Set `.height(n)` in a column
with no height limit. Use [`.on_event(...)`](../builders.md#custom_event)
to map each proposed `i64` to a message. Press the track to select the
nearest stop. Drag the thumb to adjust the value continuously.

**Failure** — Reversed limits, a nonpositive step or limits or step
outside the [exact range](#numeric-input) abort construction.

**Example — show a level on a ring**

The slider is the only source of messages.

```some-lang
import view;
import view/controls/values as v;
import /fmt as fmt;

enum Msg { Gain(i64) }

fn level(gain: i64) -> View<Msg> {
    row([
        v::vertical_slider("Gain", 0, 100, gain, 5)
            .on_event(|value| Msg::Gain(value)).height(160).into_view(),
        v::progress_ring("Output level", 0, 100, gain),
    ]).spacing(12).into_view()
}

fn main() -> void {
    let controls = level(35);
    @(fmt::println) { len(&controls.bindings[..]) };
}
```

```output
1
```

## Interval

### `RangeChange`

Identify the endpoint that the user changed.

`enum RangeChange { Lower(i64), Upper(i64) }`

- `Lower(value)` — Proposed lower endpoint, at most the current upper endpoint.
- `Upper(value)` — Proposed upper endpoint, at least the current lower endpoint.

### `range_slider`

Select two ordered values on one horizontal track.

```text
fn range_slider(lower_label: &[u8], upper_label: &[u8], minimum: i64, maximum: i64,
    lower: i64, upper: i64, step: i64) -> View<RangeChange>
```

**Args**
- `lower_label` — Accessible name of the lower thumb.
- `upper_label` — Accessible name of the upper thumb.
- `minimum` — Left limit of the track.
- `maximum` — Right limit of the track.
- `lower` — Lower endpoint from the model.
- `upper` — Upper endpoint from the model. It must be at least `lower`.
- `step` — Positive interval between stops. Both thumbs use the same
  stops, measured from `minimum`. Each thumb can also reach either
  limit of its permitted range.

**Returns** — A full-width view with a default height of 28 logical
units. Use [`.map(...)`](../builders.md#map) to convert a
[`RangeChange`](#rangechange) to the application's message type.

Each movable thumb has its own tab stop and accessible range.
Press the track to move the nearer thumb. Dragging cannot exchange
the endpoints. When the thumbs coincide, press the left half to
move the lower thumb or the right half to move the upper thumb.
At either end of the track, the movable thumb accepts the entire press.

**Failure** — Reversed endpoints, reversed limits, a nonpositive step
or limits or step outside the [exact range](#numeric-input) abort construction.

**Example — update one endpoint of a selection**

```some-lang
import view;
import view/controls/values as v;
import /fmt as fmt;

struct Selection { start: i64; end: i64; }
enum Msg { Change(v::RangeChange) }

fn screen(m: &Selection) -> View<Msg> {
    v::range_slider("Start", "End", 0, 120, (*m).start, (*m).end, 5)
        .map(|change| Msg::Change(change))
}

fn update(m: &mut Selection, msg: Msg) -> void {
    match (msg) {
        Msg::Change(v::RangeChange::Lower(n)) => { (*m).start = n; },
        Msg::Change(v::RangeChange::Upper(n)) => { (*m).end = n; },
    }
}

fn main() -> void {
    let @selection = Selection { start: 10, end: 80 };
    let control = screen(&selection);
    update(&mut selection, Msg::Change(v::RangeChange::Lower(25)));
    @(fmt::println) { selection.end - selection.start };
}
```

```output
55
```

## Step buttons

### `Stepper` state

Keep the pressed button and whether it has started to repeat.

`struct Stepper { private press: Option<Press>; }`

Moving off the pressed button cancels the press. A release, a cancelled
capture or equal limits stop repetition. A pending timer can still wake
the control once after release.

### `stepper`

Display an integer between decrement and increment buttons.

`fn stepper<M>(label: &[u8], minimum: i64, maximum: i64, current: i64, step: i64) -> Custom<Stepper, M>`

**Args**
- `label` — Accessible name.
- `minimum` — Smallest permitted value.
- `maximum` — Largest permitted value.
- `current` — Current model value in decimal.
- `step` — Positive interval between stops, measured from `minimum`.
  The final interval can be shorter.

**Returns** — One focusable numeric control. Its natural size is at
least 120 × 34 logical units. Use `.on_event(...)` to map the proposed
`i64` value. Release on the same button for a single step. Hold a button
for 400 ms to start repeating at 80 ms intervals. Releasing after a
repeat sends no extra step. Clicking the number gives the control focus.

**Failure** — Reversed limits, a nonpositive step or limits or step
outside the [exact range](#numeric-input) abort construction.

### `formatted_stepper`

Format the displayed value while keeping the numeric input and events.

```text
fn formatted_stepper<M>(label: &[u8], minimum: i64, maximum: i64, current: i64,
    step: i64, format: fn(i64) -> Array<u8>) -> Custom<Stepper, M>
```

**Args**
- `label` — Accessible name.
- `minimum` — Smallest permitted value.
- `maximum` — Largest permitted value.
- `current` — Current model value.
- `step` — Positive interval measured from `minimum`.
- `format` — Function that returns owned UTF-8 text for the clamped value.
  Construction calls the function once. The view keeps a copy of the text.

**Returns** — A [stepper](#stepper) with a custom caption. Accessibility
clients receive the numeric value. Allow enough width for the longest
caption. The control clips text that does not fit between the buttons.

**Failure** — The [stepper](#stepper) range checks apply.

**Example — display two digits for minutes**

```some-lang
import view;
import view/controls/values as v;
import /fmt as fmt;

enum Msg { Hours(i64), Minutes(i64) }

fn two_digits(n: i64) -> Array<u8> {
    [(48 + n / 10) as u8, (48 + n % 10) as u8]
}

fn main() -> void {
    let time = row([
        v::stepper("Hours", 0, 23, 12, 1).on_event(|n| Msg::Hours(n)).into_view(),
        v::formatted_stepper("Minutes", 0, 59, 5, 1, two_digits)
            .on_event(|n| Msg::Minutes(n)).into_view(),
    ]).into_view();
    let minute = two_digits(5);
    @(fmt::println) { &minute[..] };
}
```

```output
05
```

## Stars

### `Rating` state

Keep the first star and the current preview during a press.

`struct Rating { private preview: Option<Preview>; }`

Release or cancellation discards the preview. Changing the star count
during the gesture also cancels the preview.

### `rating`

Select a whole number of stars or clear the rating.

`fn rating<M>(label: &[u8], maximum: i64, current: i64) -> Custom<Rating, M>`

**Args**
- `label` — Accessible name.
- `maximum` — Number of stars, from 1 through 10.
- `current` — Selected star count. Zero means no rating.

**Returns** — One numeric control with 28 logical units per star and a
default height of 28. The stars scale with the assigned size. Use
`.on_event(...)` to receive an `i64` count.

Press a star to preview a rating. Drag to change the preview.
Release inside to select the count. Release outside to cancel.
Click the selected star again or press Home to clear the rating.
The click uses the selection visible at the time of the press.
A digit key selects the corresponding count if it fits the scale.

**Failure** — A star count outside 1 through 10 aborts construction.

**Example — inspect the clamped score**

```some-lang
import view;
import view/controls/values as v;
import /fmt as fmt;

fn main() -> void {
    let stars = v::rating("Review", 5, 8).on_event(|n| n);
    @(fmt::println) { stars.widget.props.current as i64 };
}
```

```output
5
```

## Progress

### `progress_ring`

Display a known amount of completed work clockwise from the top.

`fn progress_ring<M>(label: &[u8], minimum: i64, maximum: i64, current: i64) -> View<M>`

**Args**
- `label` — Accessible name.
- `minimum` — Value at zero progress.
- `maximum` — Value at completion. It must exceed `minimum`.
- `current` — Completed amount. The ring clamps this to the limits.

**Returns** — A read-only progress view with a default size of 40 × 40
logical units. The ring reports its value to accessibility clients.
The ring stays circular in a rectangular area. See the
[level example](#vertical_slider).

**Failure** — Equal or reversed limits or limits outside the
[exact range](#numeric-input) abort construction.

### `spinner`

Indicate that work is in progress when the total is unknown.

`fn spinner<M>(label: &[u8]) -> View<M>`

**Args**
- `label` — Accessible name of the pending operation.

**Returns** — A read-only progress view with no numeric range.
The spinner uses 24 × 24 logical units by default. Its mounted timer
requests a redraw every 32 ms. A [reduced-motion theme](../styles.md#set_motion)
shows a stationary arc. Remove the view to stop the timer.
Neither progress indicator accepts focus or sends a message.

**Example — replace the spinner when the total is known**

```some-lang
import view;
import view/controls/values as v;
import /fmt as fmt;

fn transfer(done: i64, total: i64) -> View<i64> {
    if (total <= 0) { return v::spinner("Transferring"); }
    v::progress_ring("Transferred bytes", 0, total, done)
}

fn main() -> void {
    let pending = transfer(0, 0);
    let measured = transfer(8, 20);
    @(fmt::println) { pending.root.role == Role::Progress };
    @(fmt::println) { measured.root.role == Role::Progress };
}
```

```output
true
true
```
