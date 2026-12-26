# Custom widgets

Use `import view;` to draw a control and handle its input on the UI task.
Use a [canvas](builders.md#canvas) for passive drawing. Use a
[custom widget](builders.md#custom) when the control must retain state
or handle interaction between application updates.

## Quick lookup

| Topic | Reference |
| --- | --- |
| State | [`Widget`](#widget-interface) · [Mount and refresh](#mount-and-refresh) |
| Input | [`interact`](#interact) · [`Interaction`](#interaction-struct) · [`Phase`](#phase) · [`Capture`](#capture) · [Capture and activation](#capture-and-activation) |
| Hit regions | [`Region`](#region-struct) · [`region`](#region) · [`.named`](#name_region) · [`.regions`](builders.md#custom_regions) |
| Results | [`Reply`](#reply-struct) · [`idle`](#idle) · [`Signal`](#signal) · [Redraw and timers](#redraw-and-timers) |
| Drawing | [`Drawing`](#drawing-struct) · [`draw_widget`](#draw_widget) |
| Examples | [`button_state`](#button_state) · [Timed feedback](#timed-feedback) · [Palette](controls/README.md#color-palette) |

See the [application guide](README.md), [builders](builders.md),
[styles](styles.md), [layout and hit testing](layout.md) and
[platform protocol](platform/README.md). The
[interface tutorial](../../skills/some-lang/references/06-interfaces.md#owning-the-receivers)
covers owned receivers with dynamic dispatch.

## State

### `Widget` interface

Group the interaction and drawing operations required for a state object.

`interface Widget = interact + draw_widget;`

Implement both operations for the same type. Pass `boxed(state)` to
[`custom`](builders.md#custom) as a `Box<dyn Widget>`. Give the control a
size and an accessible name. Add [children](custom_layout.md#custom_children)
when it manages other views. Set [`.role(...)`](builders.md#custom_role)
when the default group role does not describe the control.

### Mount and refresh

1. The view supplies a type tag, an initial state object and an owned
   `Array<i64>` of inputs.
2. A new node takes the state object and receives `Mount`.
3. A compatible node keeps its previous state, drops the unused initial
   object and receives `Refresh` with the new inputs.
4. Each callback borrows the current input slice for that call only.

Use one data format per tag. Copy stable IDs into the widget when a drag
must survive a rebuild. On `Refresh`, check that those IDs still exist.
A changed tag, different parent or incompatible [key](builders.md#key)
creates new state. Put durable values such as saved edits in the model.
Use normal ownership and drop handlers for cleanup. `Cancel` only ends
a pending interaction.

## Input

### `interact`

Handle one phase and return requests for the runtime.

`interface<W> fn interact(w: &mut W, event: &Interaction, data: &[i64]) -> Reply;`

**Args**
- `w` — Exclusive borrow of the mounted state.
- `event` — Phase, displayed bounds and platform input for this call.
- `data` — Current build's input values. The widget author defines their units.

**Returns** — A [`Reply`](#reply-struct). Start with [`idle()`](#idle).
Set only the requests for this phase. Finish the call promptly so the UI
task can drain other events.

### `Interaction` struct

Describe the current delivery to one widget.

```text
struct Interaction {
    phase: Phase; bounds: platform::Rect; input: platform::Input;
    inside: bool; region: Option<i64>; displayed_range: platform::ValueRange;
    focused: bool; reduced_motion: bool;
}
```

- `phase` — [Interaction phase](#phase). Check this first.
- `bounds` — Logical window rectangle of the displayed widget. Before the
  first presentation it can be empty. During `Refresh` it can still describe
  the previous layout.
- `input` — [Platform record](platform/README.md#input-struct).
  Subtract the bounds origin to obtain local pointer coordinates.
  `Mount` and `Refresh` use kind zero and the current UI time.
- `inside` — For captured input, the current hit still belongs to this widget.
  Clipping or a control above the pointer can make this false.
- `region` — Local key under the pointer or the target of an accessibility
  activation. Other events and pointer positions outside the control return
  `None`. Validate the key against current data before changing the model.
- `displayed_range` — Slider range from the last presented frame. A zero
  step means that the control did not report a range. Use this value to
  locate the thumb on pointer down. The model can be ahead of that frame.
- `focused` — Whether this widget has focus before the reply.
- `reduced_motion` — Resolved motion preference. Skip unnecessary animation
  when this value is true.

### `Phase`

Distinguish setup, pointer routing, keyboard actions and timer delivery.

`enum Phase { Mount, Refresh, Down, Move, Up, Cancel, Key, Activate, Tick }`

| Phase | When to handle it |
| --- | --- |
| `Mount` | Initialize a new object before its first layout. |
| `Refresh` | Reconcile retained state with the latest input data. |
| `Down` | A primary press hit this widget on the displayed frame. |
| `Move` | Update a captured interaction, including motion outside the widget. |
| `Up` | Finish the captured press or drag. Check `inside` before a normal click. |
| `Cancel` | Discard a captured interaction without committing it. |
| `Key` | Process a focused key press or a [slider request](platform/README.md#accessibility-actions). Inspect `input.kind`, `input.key` and `input.mods`. |
| `Activate` | Perform one keyboard or accessibility activation. |
| `Tick` | Process the widget's elapsed deadline. |

### `Capture`

Choose how a widget shares a pointer press with an enclosing carousel.

`enum Capture { None, Click, Drag }`

- `None` — Leave capture unchanged. An idle widget uses this value.
- `Click` — Receive movement and release. A carousel can cancel the
  pending click when horizontal movement becomes a swipe.
- `Drag` — Keep the movement and release for this widget. A carousel
  cannot convert the gesture to a swipe.

Use `Click` for a button and `Drag` for a movable thumb, a timeline or
a palette tile. The [gesture test](tests/gestures.lang) exercises a
timeline inside a carousel.

### Capture and activation

Request `Capture::Click` or `Capture::Drag` on `Down` to receive the
subsequent `Move` and `Up` events.
Ordinary hover updates [`Drawing.hovered`](#drawing-struct). Hover alone
does not deliver a drag. A plain click emits `Signal::Press` once on
an inside release. Handle `Activate` as an alternative trigger. Emitting
also on `Down` would perform the action twice.

The runtime handles Tab traversal and pairs Enter or Space press and
release on the same target. Auto-repeat does not repeat that activation.
A pointer press on a layout can reach a control behind it. Apply
[`.block_input()`](builders.md#block_input) to intercept presses in the
layout's empty area. Its children still take priority.

A new press, resize, focus loss, Escape or loss of the captured target
can cancel either type of capture. Clear any drag preview or
pending click on `Cancel`. The runtime releases capture after `Up` or
`Cancel`. A cancelled drag can end without an `Up` call to its old owner.

## Hit regions

### `Region` struct

Describe a single target within a control.

`struct Region { key: i64; bounds: platform::Rect; radius: f64; label: Array<u8>; }`

- `key` — Stable ID within the control. Keys can be negative or zero.
- `bounds` — Rectangle in logical window coordinates.
- `radius` — Corner radius in logical units.
- `label` — Owned UTF-8 name. An empty name makes this a pointer target only.

### `region`

Create a rounded hit region without a name.

`fn region(key: i64, bounds: platform::Rect, radius: f64) -> Region`

**Args**
- `key` — Unique local ID for the current frame.
- `bounds` — Use the rectangle that the widget draws.
- `radius` — Use the same finite, nonnegative radius as the drawing.

**Returns** — An owned region for [`.regions(...)`](builders.md#custom_regions).

### `name_region`

Give a region an accessible button name.

`fn name_region(@area: Region, label: &[u8]) -> Region = .named`

**Args**
- `area` — Region to consume.
- `label` — UTF-8 name to copy. Supply an empty slice to remove the name.

**Returns** — The region with its new name. The runtime clips the button
bounds to the visible part of the control. Pressing the button sends
`Phase::Activate` with its key. The control remains one keyboard tab stop.

**Example — identify two regions by key**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let bar = custom::<i64>(1, "Direction", button_state(), [])
        .regions(|r, clip, data| [
            region(7, platform::rect(r.x, r.y, 40.0, r.h), 4.0).named("Back"),
            region(9, platform::rect(r.x + 48.0, r.y, 40.0, r.h), 4.0).named("Next"),
        ]).into_view();
    let rect = platform::rect(0.0, 0.0, 88.0, 40.0);
    match (move bar.root.regions) {
        Option::Some(@prepare) => {
            let areas = prepare(rect, rect, &[]);
            @(fmt::println) { areas[1].key };
        },
        _ => abort(),
    }
}
```

```output
9
```

The [region test](tests/regions.lang) shows drawing, pointer capture,
local size changes, activation after reordering and a popup on one region.

## Results

### `Reply` struct

Request changes to capture, focus, drawing, scheduling or the model.

```text
struct Reply {
    capture: Capture; focus: bool; redraw: bool;
    size: Option<layout::Size>; deadline: Option<u64>; signal: Option<Signal>;
}
```

- `capture` — [Capture policy](#capture) for the current pointer interaction.
- `focus` — Request focus for keyboard input.
- `redraw` — Record fresh paint with the existing layout.
- `size` — New intrinsic content width and height in logical units.
  Supply finite, nonnegative values. A change requests measurement, layout
  and paint. A compatible rebuild keeps the request. Explicit dimensions
  and parent constraints still apply.
- `deadline` — Optional absolute monotonic time in milliseconds for this widget.
- `signal` — At most one owned signal for the application binding.
  The runtime discards signals from `Mount`, `Refresh` and `Cancel`.

### `idle`

Create a reply with no requests.

`fn idle() -> Reply`

**Returns** — Capture is `Capture::None`. Focus and redraw are false.
All three optional fields are `Option::None`. An idle reply preserves the
current intrinsic size and deadline.

### `Signal`

Carry an owned action from the widget to its message converter.

`enum Signal { Press, Input(str::String), Scroll(f64), ScrollXY(f64, f64), Value(i64), Reorder(i64, i64) }`

- `Press` — One activation without a payload.
- `Input` — Complete proposed text as an owned string from `import /string as str;`.
- `Scroll` — Absolute vertical scroll position in logical units.
- `ScrollXY` — Absolute horizontal and vertical offsets of a horizontal
  or [two-axis viewport](builders.md#both_axes) in logical units.
- `Value` — Integer value or stable item ID defined by the widget.
- `Reorder` — Source and destination IDs for moving an item.

Use [`.on_action(...)`](builders.md#on_action) to convert a custom
signal to `M`. Without a binding, local requests still take effect.
A built-in [`.on_press(...)`](builders.md#on_press) binding transfers
one owned message. The next application build supplies a new binding.
The custom converter can handle successive signals.

### Redraw and timers

Set `redraw` when local state changes pixels. This can repaint the window
without invoking the application's view function. To change layout,
emit a message and return new dimensions from the next build.

Set `deadline = Option::Some(time)` to replace the current deadline.
Use the same clock as `event.input.time_ms`. The runtime schedules the
earliest pending work across widgets. A wake can arrive late or serve
several widgets. The runtime clears a due deadline before delivering
`Tick`. Return a new deadline to repeat.

`Option::None` makes no scheduling request. If a previous timer is no
longer relevant, mark the operation inactive in local state and ignore
its eventual tick. Removing the node drops its deadline.

## Drawing

### `Drawing` struct

Supply the geometry, resolved style and control state for one paint pass.

```text
struct Drawing {
    bounds: platform::Rect; clip: platform::Rect; theme: Theme; paint: Paint;
    focused: bool; hovered: bool; pressed: bool;
}
```

- `bounds` — Assigned outer rectangle in logical window coordinates.
- `clip` — Rectangular intersection of active clips. The renderer also
  applies rounded clip shapes.
- `theme` — [Resolved theme](styles.md#theme-struct) for this logical subtree.
- `paint` — [Effective paint](styles.md#paint-struct) for the current state.
- `focused` — The widget owns focus.
- `hovered` — The pointer currently hits it.
- `pressed` — The widget has a visible pointer or keyboard press.

### `draw_widget`

Append drawing commands for the mounted state.

`interface<W> fn draw_widget(w: &mut W, drawing: &Drawing, data: &[i64], scene: &mut platform::Scene) -> void;`

**Args**
- `w` — Exclusive borrow of the state, available for a local drawing cache.
- `drawing` — Context for this paint pass.
- `data` — Current build's inputs.
- `scene` — Exclusive borrow of the window's partially recorded frame.

**Effect** — Append [drawing commands](platform/README.md#drawing-operations)
in paint order. Append UTF-8 data after the existing scene bytes and
record its offset before appending. Use logical window coordinates.
Close every clip and group that the widget opens. Leave enclosing groups,
existing commands and the frame number intact.

Use [`.clip()`](builders.md#clip) to limit output to the widget bounds.
The callback can run more than once for the same state. Advance animation
in `interact` so that a repaint alone cannot advance the model.

### `button_state`

Create the built-in pointer and keyboard behavior for a button.

`fn button_state() -> Box<dyn Widget>`

**Returns** — A fresh state object. It requests focus and `Capture::Click` on
`Down`. It emits `Press` on an inside `Up` or `Activate`. Its drawing
operation is empty. The [button builder](builders.md#button) supplies
the content and style.

**Example — check an inside release**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let @button = button_state();
    let @event = Interaction { phase: Phase::Down,
        bounds: platform::rect(0.0, 0.0, 64.0, 32.0), input: platform::input(4),
        inside: true, region: Option::None, displayed_range: platform::no_range(), focused: false, reduced_motion: false };
    let down = interact(&mut *button, &event, &[]);
    match (down.capture) { Capture::Click => {}, _ => abort(), }
    if (!down.focus) { abort(); }
    event.phase = Phase::Up;
    event.input.kind = 5;
    let up = interact(&mut *button, &event, &[]);
    match (move up.signal) {
        Option::Some(Signal::Press) => { @(fmt::println) { "pressed" }; },
        _ => abort(),
    }
}
```

```output
pressed
```

### Timed feedback

**Example — flash a custom control on activation**

The widget owns the flash state. Its first input value gives the resting
color. The test calls the handler directly and checks the absolute deadline.
A real window also calls `draw_widget` after the redraw request.

```some-lang
import view;
import /fmt as fmt;

struct Pad { lit: bool; }

impl interact(s: &mut Pad, e: &Interaction, data: &[i64]) -> Reply {
    let @reply = idle();
    let activate = match ((*e).phase) {
        Phase::Down => { reply.capture = Capture::Click; reply.focus = true; false },
        Phase::Up => (*e).inside,
        Phase::Activate => true,
        Phase::Tick => {
            reply.redraw = (*s).lit;
            (*s).lit = false;
            false
        },
        _ => false,
    };
    if (activate) {
        reply.signal = Option::Some(Signal::Press);
        if (!(*e).reduced_motion) {
            (*s).lit = true;
            reply.redraw = true;
            reply.deadline = Option::Some((*e).input.time_ms + 100);
        }
    }
    move reply
}

impl draw_widget(s: &mut Pad, d: &Drawing, data: &[i64],
    scene: &mut platform::Scene) -> void {
    let color = if ((*s).lit) { (*d).theme.accent } else { data[0] as u32 };
    push(&mut (*scene).commands, platform::draw(1, (*d).bounds, color));
}

fn pad() -> View<Signal> {
    custom(10, "Pulse", boxed(Pad { lit: false }), [0xff687080])
        .role(2).on_action(|signal| move signal).width(64).height(32).into_view()
}

fn main() -> void {
    let @item = pad();
    let @input = platform::input(17);
    input.time_ms = 300;
    let event = Interaction { phase: Phase::Activate,
        bounds: platform::rect(0.0, 0.0, 64.0, 32.0), input: input,
        inside: true, region: Option::None, displayed_range: platform::no_range(), focused: true, reduced_motion: false };
    match (move item.root.widget) {
        Option::Some(@w) => {
            let r = interact(&mut *w, &event, &item.root.data[..]);
            if (!r.redraw) { abort(); }
            match (r.deadline) {
                Option::Some(due) => { @(fmt::println) { due }; },
                _ => abort(),
            }
        },
        _ => abort(),
    }
}
```

```output
400
```
