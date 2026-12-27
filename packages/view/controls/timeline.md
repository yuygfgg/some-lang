# Playback timeline

Use `import view;` and `import view/controls/timeline as controls;` to build
a playback timeline. The control works without Qt or a decoder. The
application owns the playback position and handles seek requests.

## Quick lookup

| Task | Reference |
| --- | --- |
| Build a timeline | [`Timeline`](#timeline-state) · [`timeline`](#timeline) |
| Handle input | [`TimelineEvent`](#timelineevent) · [Playback messages](#example--playback-messages) |
| Connect a decoder | [Media session](../qt/media/) · [Player example](../../../examples/gui_player/) |

See the [widget interface](../../../docs/gui-core.md#extension-boundary)
and [ownership tutorial](../../../skills/some-lang/references/02-ownership.md).

## `Timeline` state

Keep a local preview position in milliseconds during a drag.

`struct Timeline { private preview: Option<i64>; }`

The [`timeline`](#timeline) builder starts with no preview. The mounted
control retains the preview when the decoder updates the model. A canceled
drag restores the model position.

## `TimelineEvent`

Request a change to the playback position or playback state.

`enum TimelineEvent { Seek(i64), Toggle }`

- `Seek(ms)` — Seek to the absolute position in milliseconds.
- `Toggle` — Play or pause the source.

## `timeline`

Create a seek control for a media source.

`fn timeline<M>(position_ms: i64, duration_ms: i64) -> Custom<Timeline, M>`

**Args**
- `position_ms` — The elapsed time in milliseconds. The control clamps the
  position to the interval from zero to the duration.
- `duration_ms` — The total duration in milliseconds. Pass zero for an
  unknown duration. Nonpositive values disable input.

**Returns** — An owned custom control with fill width and a height of
34 logical units. The control copies the two times. The control needs
more than 16 logical units of width for pointer input.

Use [`.on_event(...)`](../builders.md#custom_event) to bind a function of type
`fn(TimelineEvent) -> M`. Return the updated position on the next view build.
The accessible slider reports the model position and duration in
milliseconds. A drag preview leaves the reported value unchanged.
The [slider actions](../platform/README.md#accessibility-actions)
use the same seek callback as the keyboard.

| Input | Event |
| --- | --- |
| Click or release a drag | `Seek(ms)` at the selected position. |
| Left or Right | `Seek(ms)` five seconds earlier or later. |
| Shift with Left or Right | `Seek(ms)` one second earlier or later. |
| Accessibility increase or decrease | `Seek(ms)` five seconds later or earlier. |
| Accessibility set value | `Seek(ms)` at the requested time, clamped to the duration and truncated to whole milliseconds. |
| Home or End | `Seek(ms)` at the start or end. |
| Enter or Space | `Toggle`. |
| Pointer movement or cancellation | No event. |

### Example — playback messages

```some-lang
import view;
import view/controls/timeline as controls;

enum Msg { Seek(i64), Toggle }

fn action(event: controls::TimelineEvent) -> Msg {
    match (event) {
        controls::TimelineEvent::Seek(ms) => Msg::Seek(ms),
        controls::TimelineEvent::Toggle => Msg::Toggle,
    }
}

fn main() -> void {
    let bar = controls::timeline(3000, 12000).on_event(action).into_view();
    if (len(&bar.bindings[..]) != 1) { abort(); }
}
```

```output
```
