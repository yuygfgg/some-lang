# Custom widgets

Use `import view;` to draw a control and handle its input on the UI task.
Use a [canvas](builders.md#canvas) for passive drawing. Use a
[custom widget](builders.md#custom) when the control must retain state
or handle interaction between application updates.

## Quick lookup

| Topic | Reference |
| --- | --- |
| State | [`Widget`](#widget-interface) · [`Instance`](#instance-struct) · [Mount and refresh](#mount-and-refresh) |
| Input | [`interact`](#interact) · [`Interaction`](#interaction-struct) · [`WidgetInput`](#widgetinput-struct) · [`widget_input`](#widget_input) · [`Phase`](#phase) · [`Key`](#key) · [`ValueAction`](#valueaction) · [`Capture`](#capture) · [Capture and activation](#capture-and-activation) |
| Hit regions | [`Region`](#region-struct) · [`region`](#region) · [`.named`](#name_region) · [`.regions`](builders.md#custom_regions) |
| Results | [`Reply`](#reply-struct) · [`Effects`](#effects-struct) · [`idle`](#idle) · [Events](#events) · [Redraw and timers](#redraw-and-timers) |
| Drawing | [`Drawing`](#drawing-struct) · [`draw_widget`](#draw_widget) |
| Examples | [`ButtonState`](#buttonstate-struct) · [`button_state`](#button_state) · [Timed feedback](#timed-feedback) · [Palette](controls/README.md#color-palette) |

See the [application guide](README.md), [builders](builders.md),
[styles](styles.md), [layout and hit testing](layout.md) and
[platform protocol](platform/README.md). The
[interface tutorial](../../skills/some-lang/references/06-interfaces.md#owning-the-receivers)
covers owned receivers with dynamic dispatch.

## State

### `Widget` interface

Associate each state type `S` with its props `P` and event type `E`.

`interface Widget<P, E> = interact<P, E> + draw_widget<P>;`

Implement [`interact`](#interact) and [`draw_widget`](#draw_widget) for
the same state and props. Use a distinct state struct for each control
that needs independent state on replacement. A control with no local
data can use an empty struct. Use `()` for empty props or a press event.

Pass the state and props to [`custom`](builders.md#custom). Give the
control a size and an accessible name. Add [children](custom_layout.md#custom_children)
when the control manages other views. Set [`.role(...)`](builders.md#custom_role)
when the default group role does not describe the control.

### `Instance` struct

Keep a widget's state, props and optional callbacks together before conversion.

```text
struct Instance<S: Widget<P = _, E = _>> {
    state: S;
    props: P;
    range: Option<fn(&Drawing, &P) -> platform::ValueRange>;
    regions: Option<fn(platform::Rect, platform::Rect, &P) -> Array<Region>>;
}
```

- `state` — Local state that survives a compatible build.
- `props` — Owned inputs for this build. Copy borrowed model data before
  the model changes.
- `range` — Optional [accessibility range](builders.md#custom_range).
- `regions` — Optional [hit targets](builders.md#custom_regions).

The [`Custom`](builders.md#custom-struct) builder exposes the instance as
`widget`. A test can call `interact` directly on that instance.
[`.into_view()`](builders.md#custom_view) hides the concrete instance type
and keeps the application's message type.

### Mount and refresh

The runtime validates all sibling keys and node matches before moving
state. A failed plan leaves the mounted tree intact.

| Match | State | Props and callbacks | First phase after the build |
| --- | --- | --- | --- |
| New node | Initial state | Current build | `Mount` |
| Compatible node | Previous state | Current build | `Refresh` |

A different parent, [key](builders.md#key) or state type creates a new
instance. A compatible build drops the unused initial state, previous
props and old handlers. Check saved item IDs against the new props on
`Refresh`. Keep durable values such as saved edits in the model.
Use drop handlers for cleanup. `Cancel` only ends a pending interaction.

## Input

### `interact`

Handle one phase and return local requests and an optional event.

`interface<S -> P, E> fn interact(state: &mut S, props: &P, input: &Interaction) -> Reply<E>;`

**Args**
- `state` — Exclusive borrow of the mounted state.
- `props` — Current build's inputs for this call.
- `input` — Phase, displayed bounds and input context for this call.

**Returns** — A [`Reply<E>`](#reply-struct). Start with [`idle::<E>()`](#idle).
Set only the requests for this phase. Finish the call promptly so the UI
task can drain other events.

### `Interaction` struct

Describe the current delivery to one widget.

```text
struct Interaction {
    phase: Phase; bounds: platform::Rect; input: WidgetInput;
    inside: bool; region: Option<i64>; displayed_range: platform::ValueRange;
    focused: bool; reduced_motion: bool;
}
```

- `phase` — [Interaction phase](#phase). Check this first.
- `bounds` — Logical window rectangle of the displayed widget. Before the
  first presentation it can be empty. During `Refresh` it can still describe
  the previous layout.
- `input` — [Pointer coordinates, time and modifiers](#widgetinput-struct).
  The phase carries the key or value request.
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

### `WidgetInput` struct

Describe the context of a widget interaction.

```text
struct WidgetInput {
    window: u64; frame: u64; time_ms: u64;
    x: f64; y: f64; clicks: i32;
    shift: bool; control: bool; alt: bool; meta: bool; repeat: bool;
}
```

- `window`, `frame` — Application window key and displayed frame number.
- `time_ms` — Monotonic time in milliseconds. `Mount` and `Refresh` use the current UI time.
- `x`, `y` — Logical window coordinates for pointer phases. Subtract the bounds origin for local coordinates.
- `clicks` — Click count on `Down`. Zero for other phases.
- `shift`, `control`, `alt`, `meta` — Modifier keys held during delivery.
- `repeat` — Whether the platform repeated the key.

### `widget_input`

Create an empty input context for a direct call to `interact`.

`fn widget_input() -> WidgetInput`

**Returns** — A context with zero coordinates, counts and time, and all flags clear.
See [the button example](#button_state) and [timed feedback](#timed-feedback).

### `Phase`

Distinguish setup, pointer routing, keyboard actions and timer delivery.

`enum Phase { Mount, Refresh, Down, Move, Up, Cancel, Key(Key), Value(ValueAction), Activate, Tick }`

| Phase | When to handle it |
| --- | --- |
| `Mount` | Initialize a new object before its first layout. |
| `Refresh` | Reconcile retained state with the latest props. |
| `Down` | A primary press hit this widget on the displayed frame. |
| `Move` | Update a captured interaction, including motion outside the widget. |
| `Up` | Finish the captured press or drag. Check `inside` before a normal click. |
| `Cancel` | Discard a captured interaction without committing it. |
| `Key(key)` | Handle a focused [key press](#key). Check `input.shift` for modified navigation. |
| `Value(action)` | Apply an [accessibility request](#valueaction) to a slider. |
| `Activate` | Perform one keyboard or accessibility activation. |
| `Tick` | Process the widget's elapsed deadline. |

### `Key`

Identify a physical key or an editing command.

```text
enum Key {
    Tab, Enter, Space, Escape, Left, Right, Up, Down, Home, End,
    Backspace, Delete, SelectAll, Copy, Cut, Paste, Undo, Redo, PageUp, PageDown,
    DocumentStart, DocumentEnd, PreviousWord, NextWord, DeletePreviousWord, DeleteNextWord,
    Character(i32), Function(i32), Other(i32),
}
```

`Character` carries an uppercase ASCII letter or digit code. `Function` carries
a number from 1 to 24. `Other` preserves an unrecognized platform key code.
Text insertion uses a separate commit. View handles focus traversal and
delivers Enter and Space activation as `Phase::Activate` on release.

### `ValueAction`

Request a change in the units of the widget's [range](builders.md#custom_range).

`enum ValueAction { Set(f64), Increment, Decrement }`

- `Set(value)` — Request an absolute value. Check that it is finite before converting it.
- `Increment`, `Decrement` — Move by one step toward the maximum or minimum.
  The widget decides how arrow keys map to those directions.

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
does not deliver a drag. A button emits `()` once on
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
    let bar = custom::<ButtonState, i64>("Direction", button_state(), ())
        .regions(|r, clip, props| [
            region(7, platform::rect(r.x, r.y, 40.0, r.h), 4.0).named("Back"),
            region(9, platform::rect(r.x + 48.0, r.y, 40.0, r.h), 4.0).named("Next"),
        ]);
    let rect = platform::rect(0.0, 0.0, 88.0, 40.0);
    match (move bar.widget.regions) {
        Option::Some(@prepare) => {
            let areas = prepare(rect, rect, &bar.widget.props);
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

Return local effects and an event of the control's own type.

`struct Reply<E> { effects: Effects; event: Option<E>; }`

- `effects` — Requests for the runtime. These apply even without a listener.
- `event` — At most one owned [event](#events) for the application binding.
  The runtime discards events from `Mount`, `Refresh` and `Cancel`.

### `Effects` struct

Request changes to capture, focus, drawing, layout or scheduling.

```text
struct Effects {
    capture: Capture; focus: bool; redraw: bool;
    size: Option<layout::Size>; deadline: Option<u64>;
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

### `idle`

Create a reply with no requests.

`fn idle<E>() -> Reply<E>`

**Returns** — Capture is `Capture::None`. Focus and redraw are false.
All three optional fields are `Option::None`. An idle reply preserves the
current intrinsic size and deadline.

### Events

Use the smallest type that expresses the control's output. For example,
a [scrollbar](controls/README.md#scrollbar) proposes a new offset as `f64`.
The [palette](controls/README.md#color-palette) distinguishes selection
and reordering with its own enum. Events can contain owned arrays or boxes.

Use [`.on_event(...)`](builders.md#custom_event) to convert an event to `M`.
The handler takes ownership of the event. A handler can receive
successive events. Each [`.map(...)`](builders.md#map) converts the
resulting message once. The runtime processes the batch before the next
application build.

A built-in [`.on_press(...)`](builders.md#on_press) binding transfers
one owned message. The next application build supplies a new binding.

### Redraw and timers

Set `reply.effects.redraw` when local state changes pixels. This can repaint the window
without invoking the application's view function. To change layout,
emit a message and return new dimensions from the next build.

Set `reply.effects.deadline = Option::Some(time)` to replace the current deadline.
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

`interface<S, P> fn draw_widget(state: &mut S, props: &P, drawing: &Drawing, scene: &mut platform::Scene) -> void;`

**Args**
- `state` — Exclusive borrow of the state, available for a local drawing cache.
- `props` — Current build's inputs.
- `drawing` — Context for this paint pass.
- `scene` — Exclusive borrow of the window's partially recorded frame.

**Effect** — Append [drawing commands](platform/README.md#drawing-operations)
in paint order. Append UTF-8 data after the existing scene bytes and
record its offset before appending. Use logical window coordinates.
Close every clip and group that the widget opens. Leave enclosing groups,
existing commands and the frame number intact.

Use [`.clip()`](builders.md#clip) to limit output to the widget bounds.
The callback can run more than once for the same state. Advance animation
in `interact` so that a repaint alone cannot advance the model.

### `ButtonState` struct

Handle pointer and keyboard activation for a button.

`struct ButtonState {}`

The state has no fields. Its props and event types are both `()`.

### `button_state`

Create the built-in pointer and keyboard behavior for a button.

`fn button_state() -> ButtonState`

**Returns** — A fresh state object. It requests focus and `Capture::Click` on
`Down`. It emits `()` on an inside `Up` or `Activate`. Its drawing
operation is empty. The [button builder](builders.md#button) supplies
the content and style.

**Example — check an inside release**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let @button = button_state();
    let @event = Interaction { phase: Phase::Down,
        bounds: platform::rect(0.0, 0.0, 64.0, 32.0), input: widget_input(),
        inside: true, region: Option::None, displayed_range: platform::no_range(), focused: false, reduced_motion: false };
    let props = ();
    let down = interact(&mut button, &props, &event);
    match (down.effects.capture) { Capture::Click => {}, _ => abort(), }
    if (!down.effects.focus) { abort(); }
    event.phase = Phase::Up;
    let up = interact(&mut button, &props, &event);
    match (move up.event) {
        Option::Some(_) => { @(fmt::println) { "pressed" }; },
        _ => abort(),
    }
}
```

```output
pressed
```

### Timed feedback

**Example — flash a custom control on activation**

The widget owns the flash state. Its props supply the resting color. The test calls the handler directly and checks the absolute deadline.
A real window also calls `draw_widget` after the redraw request.

```some-lang
import view;
import /fmt as fmt;

struct Pad { lit: bool; }
struct Colors { resting: u32; }
enum PadEvent { Fired }

impl interact<Colors, PadEvent>(s: &mut Pad, props: &Colors, e: &Interaction) {
    let @reply = idle::<PadEvent>();
    let activate = match ((*e).phase) {
        Phase::Down => { reply.effects.capture = Capture::Click; reply.effects.focus = true; false },
        Phase::Up => (*e).inside,
        Phase::Activate => true,
        Phase::Tick => {
            reply.effects.redraw = (*s).lit;
            (*s).lit = false;
            false
        },
        _ => false,
    };
    if (activate) {
        reply.event = Option::Some(PadEvent::Fired);
        if (!(*e).reduced_motion) {
            (*s).lit = true;
            reply.effects.redraw = true;
            reply.effects.deadline = Option::Some((*e).input.time_ms + 100);
        }
    }
    move reply
}

impl draw_widget<Colors>(s: &mut Pad, props: &Colors, d: &Drawing,
    scene: &mut platform::Scene) -> void {
    let color = if ((*s).lit) { (*d).theme.accent } else { (*props).resting };
    push(&mut (*scene).commands, platform::draw(1, (*d).bounds, color));
}

fn pad() -> Custom<Pad, i64> {
    custom("Pulse", Pad { lit: false }, Colors { resting: 0xff687080 })
        .role(Role::Button).on_event(|event| match (event) { PadEvent::Fired => 1, })
        .width(64).height(32)
}

fn main() -> void {
    let @item = pad();
    let @input = widget_input();
    input.time_ms = 300;
    let event = Interaction { phase: Phase::Activate,
        bounds: platform::rect(0.0, 0.0, 64.0, 32.0), input: input,
        inside: true, region: Option::None, displayed_range: platform::no_range(), focused: true, reduced_motion: false };
    let reply = interact(&mut item.widget.state, &item.widget.props, &event);
    if (!reply.effects.redraw) { abort(); }
    match (move reply.event) { Option::Some(PadEvent::Fired) => {}, _ => abort(), }
    match (reply.effects.deadline) {
        Option::Some(due) => { @(fmt::println) { due }; },
        _ => abort(),
    }
    let view = (move item).into_view();
}
```

```output
400
```
