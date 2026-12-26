# Playback timeline

Use `import view;` and `import view/controls/timeline as controls;` to build
a playback timeline. The control works without Qt or a decoder. The
application owns the playback position and handles seek requests.

## Quick lookup

| Task | Reference |
| --- | --- |
| Build a timeline | [`timeline`](#timeline) |
| Handle input | [Playback messages](#example--playback-messages) |
| Connect a decoder | [Media session](../qt/media/) · [Player example](../../../examples/gui_player/) |

See the [widget interface](../../../docs/gui-core.md#extension-boundary)
and [ownership tutorial](../../../skills/some-lang/references/02-ownership.md).

## `timeline`

Create a seek control for a media source.

`fn timeline<M>(position_ms: i64, duration_ms: i64) -> Custom<M>`

**Args**
- `position_ms` — The elapsed time in milliseconds. The control clamps the
  position to the interval from zero to the duration.
- `duration_ms` — The total duration in milliseconds. Pass zero for an
  unknown duration. Nonpositive values disable input.

**Returns** — An owned custom control with fill width and a height of
34 logical units. The control copies the two times. The control needs
more than 16 logical units of width for pointer input.

Attach a callback with `.on_action`. Return the updated position on the next
view build. The mounted control retains its preview through position updates
during a drag. A canceled drag restores the model position.
The accessible slider reports the model position and duration in
milliseconds. A drag preview leaves the reported value unchanged.
The [slider actions](../platform/README.md#accessibility-actions)
use the same seek callback as the keyboard.

| Input | Signal |
| --- | --- |
| Click or release a drag | `Signal::Value(ms)` at the selected position. |
| Left or Right | `Signal::Value(ms)` five seconds earlier or later. |
| Shift with Left or Right | `Signal::Value(ms)` one second earlier or later. |
| Accessibility increase or decrease | `Signal::Value(ms)` five seconds later or earlier. |
| Accessibility set value | `Signal::Value(ms)` at the requested time, clamped to the duration and truncated to whole milliseconds. |
| Home or End | `Signal::Value(ms)` at the start or end. |
| Enter or Space | `Signal::Press` for a play or pause request. |
| Pointer movement or cancellation | No signal. |

### Example — playback messages

```some-lang
import view;
import view/controls/timeline as controls;

enum Msg { Seek(i64), Toggle }

fn action(signal: Signal) -> Msg {
    match (move signal) {
        Signal::Value(ms) => Msg::Seek(ms),
        Signal::Press => Msg::Toggle,
        _ => abort(),
    }
}

fn main() -> void {
    let bar = controls::timeline(3000, 12000).on_action(action).into_view();
    if (len(&bar.bindings[..]) != 1) { abort(); }
}
```

```output
```
