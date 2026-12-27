# Window and scene protocol with `view/platform`

Use `import view/platform as p;` to implement a backend or to exchange
frames and events with the [view runtime](../). The package defines
data and operations. The application selects a [Qt window](../qt/)
or a [scripted headless window](../headless/).

## Quick lookup

| Topic | Reference |
| --- | --- |
| Window lifetime | [Run a window](#run-a-window) · [`Backend`](#backend-interface) · [`serve`](#serve) · [`finish`](#finish) |
| Window size | [`WindowSpec`](#windowspec-struct) · [`window_spec`](#window_spec) · [`serve_window`](#serve_window) |
| Additional windows | [Open](#open_window) · [Close](#close_window) · [Title](#set_title) · [State](#set_mode) · [`Display`](#display-interface) · [`Target`](#target-struct) · [`target`](#target) |
| Per-window operations | [`submit_to`](#submit_to) · [`measure_at`](#measure_at) · [`request_at`](#request_at) |
| Input queue | [`poll`](#poll) · [`arm`](#arm) · [`request`](#request) · [Event order](#event-order) |
| Events | [`Event`](#event-struct) · [`event`](#event) · [`Input`](#input-struct) · [`input`](#input) · [Event codes](#event-codes) · [Keys and modifiers](#keys-and-modifiers) |
| Presentation | [`Scene`](#scene-struct) · [`scene`](#scene) · [`submit`](#submit) · [`Semantic`](#semantic-struct) · [`ValueRange`](#valuerange-struct) · [`no_range`](#no_range) |
| Drawing | [`Rect`](#rect-struct) · [`rect`](#rect) · [`Draw`](#draw-struct) · [`draw`](#draw) · [`Effect`](#effect-struct) · [Drawing operations](#drawing-operations) |
| Canvas | [Paths and matrices](vector.md) |
| Text | [`TextRequest`](#textrequest-struct) · [`Metrics`](#metrics-struct) · [`metrics`](#metrics) · [`measure`](#measure) |

See the [task tutorial](../../../skills/some-lang/references/10-tasks.md),
[C records and buffers](../../../skills/some-lang/references/11-ffi.md#passing-structs)
and [local packages](../../../skills/some-lang/references/13-projects.md#133-sharing-a-local-library-across-projects).
The [module](platform.lang) defines the C records. A native shim uses
the generated `some_lang_ffi.h` definitions. `Scene` and `Event` own
some-lang arrays. Pass their contents as typed slices across the C boundary.

## Run a window

### `Backend` interface

Group the operations for one event loop and all windows in the run.

`interface Backend = serve_window + poll + arm + finish + Display + open_window + close_window + set_mode + set_title + submit_to + measure_at + request_at;`

Use a new backend owner for each run. A runner that shares `&B` with a
worker requires `B: p::Backend + Sync`. The root task owns the platform
loop. One UI task owns the model, handles input and submits frames.

1. Start the UI task with a shared borrow of the backend.
2. Call `serve` on the process entry thread.
3. In the UI task, wait for Ready (1) or Error (14).
4. After Ready, process events and submit frames.
5. Stop issuing new work when the application accepts a main window close or receives Error (14).
6. Release resources that need a live window.
7. Call `finish` from the UI task on every exit path, including startup failure.
8. Join the UI task after `serve` returns.
9. Drop the backend after the join.

The [Qt window test](../qt/tests/window.lang) and the
[headless test](../headless/tests/script.lang) show this sequence.

### `serve`

Run the platform event loop and open the main window.

`fn serve<B: serve_window>(b: &B, title: &[u8], width: i32, height: i32) -> void`

**Args**
- `b` — Backend shared with the UI task.
- `title` — UTF-8 window title. The slice stays borrowed for the call.
- `width` — Initial width in logical units, from 1 through 32768.
- `height` — Initial height in logical units, from 1 through 32768.

**Effect** — Starts the window and wakes the UI task. A successful run
starts with Ready. The window manager can change the size before the
first frame. Process subsequent Resize events. During normal operation,
`serve` blocks until the UI task calls `finish`.

**Failure** — Invalid dimensions produce Error. Qt also reports a wrong
entry thread, an existing application loop or missing Linux display
settings. Qt can terminate the process if a platform plugin cannot start.

### `WindowSpec` struct

Specify the initial content size and resize limits in logical units.

```text
extern "C" struct WindowSpec {
    width: i32; height: i32;
    min_width: i32; min_height: i32;
    max_width: i32; max_height: i32;
}
```

- `width`, `height` — Requested initial dimensions.
- `min_width`, `min_height` — Lower limits, both 1 by default.
- `max_width`, `max_height` — Upper limits, both 32768 by default.

Each value must be between 1 and 32768. Each lower limit must be at most
its upper limit. The backend clamps each initial dimension to its limits.
A window manager can still assign a different size. Use Ready and Resize
for the actual dimensions.

### `window_spec`

Create a size request with the default limits.

`fn window_spec(width: i32, height: i32) -> WindowSpec`

**Args**
- `width` — Initial content width in logical units.
- `height` — Initial content height in logical units.

**Returns** — A [`WindowSpec`](#windowspec-struct) for [`serve_window`](#serve_window)
or [`open_window`](#open_window). The backend validates the values at creation.

### `serve_window`

Start the platform loop with explicit limits on the main window size.

`interface<B> fn serve_window(b: &B, title: &[u8], spec: WindowSpec) -> void;`

**Args**
- `b` — Backend shared with the UI task.
- `title` — UTF-8 title borrowed for the duration of the call.
- `spec` — [Initial dimensions and limits](#windowspec-struct).

**Effect** — Opens the main window on the process entry thread and
runs the event loop. [`serve`](#serve) calls this operation with the
default limits.

**Failure** — Invalid limits or dimensions produce Error. Other failures
follow the [`serve`](#serve) contract.

### `finish`

Release the entry task after the UI task has stopped using the window.

`interface<B> fn finish(b: &B) -> void;`

**Args**
- `b` — Backend for this run.

**Effect** — Stops accepting frames, wakes a registered waiter and ends
the platform loop. Repeated calls are safe. Qt can still answer outstanding
text queries during an orderly close. Do not wait for pending frames
after accepting a close or receiving Error.

## Additional windows

The platform uses a fresh handle for each native lifetime. The
[application](../README.md#windows) uses stable keys in its model.
Zero identifies the main window in both namespaces. The UI task maps
handles to keys before calling the event observer. A late event with a
retired handle cannot reach a window that reused the application key.

### `open_window`

Request an additional window on the same event loop.

`interface<B> fn open_window(b: &B, window: u64, key: u64, title: &[u8], spec: WindowSpec) -> bool;`

**Args**
- `b` — Running backend.
- `window` — Nonzero handle greater than every previous handle in this run.
- `key` — Nonzero application key unique among the open windows.
- `title` — UTF-8 title. The backend copies the bytes before returning.
- `spec` — [Initial dimensions and limits](#windowspec-struct).

**Returns** — True if the backend accepted the request. Wait for Ready
on this handle before submitting its first frame.

**Failure** — Invalid dimensions, an invalid handle, a duplicate key or a
stopped queue return false. A subsequent native failure reports Error.

### `close_window`

Retire an additional window without shutting down the backend.

`interface<B> fn close_window(b: &B, window: u64) -> bool;`

**Args**
- `b` — Running backend.
- `window` — Live nonzero handle to retire.

**Returns** — True when the backend accepts the removal. The UI task can
discard the matching state immediately. Ignore queued events for this
handle. A hidden window can close without presenting its pending frame.

**Failure** — The main window, an unknown handle or a stopped queue
returns false. Use [`finish`](#finish) to end the whole run.

### `set_mode`

Request a change in native window state.

`interface<B> fn set_mode(b: &B, window: u64, mode: i32) -> bool;`

**Args**
- `b` — Running backend.
- `window` — Live handle, including zero for the main window.
- `mode` — Normal (1), minimized (2), maximized (3) or fullscreen (4).

**Returns** — True if the backend accepted the request. Event 26 reports
an actual mode change. The desktop can delay or decline the request.

**Failure** — An invalid mode, a retired handle or a stopped queue returns false.

### `set_title`

Change the title of a live window.

`interface<B> fn set_title(b: &B, window: u64, title: &[u8]) -> bool;`

**Args**
- `b` — Running backend.
- `window` — Live handle, including zero for the main window.
- `title` — UTF-8 title. The backend copies the bytes before returning.

**Returns** — True when the backend accepts the change.

**Failure** — An unknown handle or a stopped queue returns false.

### `Display` interface

Group operations that paint, measure and schedule one window.

`interface Display = submit + measure + request;`

A backend implements this interface for the main window. Use [`target`](#target)
to choose a window explicitly.

### `Target` struct

Borrow one window's display operations from a backend.

`struct Target<B> { private backend: &B; private window: u64; }`

A target neither owns the window nor extends the window lifetime.

### `target`

Bind a display to a specific window.

`fn target<B: Backend>(b: &B, window: u64) -> Target<B>`

**Args**
- `b` — Backend to borrow.
- `window` — Live handle, including zero for the main window.

**Returns** — A [`Display`](#display-interface) that routes [`submit`](#submit),
[`measure`](#measure) and [`request`](#request) to the specified window.

### `submit_to`

Submit one frame to a window.

`interface<B> fn submit_to(b: &B, window: u64, scene: &Scene) -> bool;`

**Args**
- `b` — Running backend.
- `window` — Handle that will present this frame.
- `scene` — Borrowed [scene](#scene-struct). Frame numbers are local to the window.

**Returns** — True on acceptance. See [`submit`](#submit) for ownership
and failure conditions. Each window can present frames independently.

### `measure_at`

Use the text cache of a specific window.

`interface<B> fn measure_at(b: &B, window: u64, requests: &[TextRequest], bytes: &[u8], out: &mut [Metrics]) -> bool;`

**Args**
- `b` — Backend to query.
- `window` — Live window handle.
- `requests` — Text requests in result order.
- `bytes` — UTF-8 pool borrowed for this call.
- `out` — One result per request.

**Returns** — True when all results are available. See [`measure`](#measure)
for failure conditions. Headless measurements use the same fixed metrics
for every window.

### `request_at`

Schedule a tick on a window's own clock.

`interface<B> fn request_at(b: &B, window: u64, delay_ms: u32) -> void;`

**Args**
- `b` — Running backend.
- `window` — Handle to receive the tick.
- `delay_ms` — Milliseconds until the deadline. Zero selects the next display refresh.

**Effect** — Schedules a [tick](#request) for this window. Requests on
another window keep their own deadlines. A retired window receives no ticks.

### Example — Submit two frames with the same number

The [headless example](../headless/README.md#example--target-a-second-window)
checks both acknowledgements and changes the second title.

## Input queue

### `poll`

Take the next owned event without waiting.

`interface<B> fn poll(b: &B) -> Option<Event>;`

**Args**
- `b` — Backend for the UI task.

**Returns** — `Option::Some(event)` transfers the record and its bytes to
the caller. `Option::None` means the queue has no event now. Before a
terminal event, use [`arm`](#arm) to wait for more input.

### `arm`

Register a one-shot notification for the next available event.

`interface<B> fn arm(b: &B, ready: &wait::Event) -> void;`

**Args**
- `b` — Backend with one input consumer.
- `ready` — Fresh [completion event](../../../std/wait/README.md#event-lifetime).
  Use `import /wait as wait;` for this type.

**Effect** — Checks the queue and registers the waiter under the same
lock. If an event is available or the backend has stopped, the backend
signals immediately. Otherwise it retains one reference until delivery,
replacement or shutdown. A new registration releases the previous one.
Never reuse an event that has already signaled.

Drain the queue with `poll`. On `None`, create the notification, call
`arm`, then call `wait::wait`. Poll again after the wait. The notification
carries no event data. A C shim must
[retain the event handle](../../../std/wait/README.md#with_event_handle)
before the borrow ends and release the retained handle after use.

### `request`

Schedule a refresh or a timer tick.

`interface<B> fn request(b: &B, delay_ms: u32) -> void;`

**Args**
- `b` — Running backend.
- `delay_ms` — Relative delay in milliseconds. Zero requests the next
  display update. A positive value requests a timer.

**Effect** — Requests Tick (12). Several refresh requests can share one
update. The earliest pending timer wins. Handle all work due at the
reported time. Qt can defer refreshes while the window is hidden.
The headless clock uses 16 ms for a refresh and ends when the script runs out.

### Event order

The UI task processes events in delivery order. Equal timestamps do not
change this order. Qt can replace adjacent reports for the same window, kind and
frame for pointer motion, resize, appearance and ticks. Two adjacent media
position reports can combine only for the same frame and stream. A payload,
click, edit, state change or presentation marker separates such reports.

Qt can [combine adjacent scroll updates](../qt/README.md#event-loop)
with matching position, frame, modifiers, phase and direction on each
axis. The combined event carries the total `dx` and `dy` and the latest
timestamp. The UI task and [`on_event`](../README.md#on_event) receive
one event for that movement. Use the deltas instead of counting events.

Qt accepts up to 4096 queued entries and 8 MiB of queued payloads. An
overflow adds one terminal Error. The headless backend preserves scripted
input and inserts its own readiness, presentation, timer and close events.

## Events

### `Event` struct

Own an input record and its optional UTF-8 payload.

`struct Event { input: Input; bytes: Array<u8>; }`

- `input` — Event code, timing, target and event-specific values.
- `bytes` — Committed text, preedit text, a local file path or diagnostic bytes. Other events
  usually have an empty array. A slice of this array borrows the event.

### `event`

Create an event with an empty payload.

`fn event(kind: i32) -> Event`

**Args**
- `kind` — One of the [event codes](#event-codes).

**Returns** — An owned event initialized with [`input(kind)`](#input).

### `Input` struct

Describe one platform observation or request.

```text
extern "C" struct Input {
    window: u64; kind: i32; frame: u64; time_ms: u64;
    x: f64; y: f64; dx: f64; dy: f64;
    width: f64; height: f64; scale: f64;
    key: i32; mods: u32; target: u64; start: i64; length: usize;
}
```

- `window` — Window handle at the backend boundary. The application observer
  receives the corresponding window key. Zero identifies the initial window.
- `kind` — [Event code](#event-codes). Zero is reserved for no event.
- `frame` — Committed frame number. Zero precedes the first presentation.
  A headless script can set a nonzero number to test stale input.
- `time_ms` — Monotonic milliseconds on the backend clock. Compare times
  within the same run.
- `x`, `y` — Pointer location in logical window coordinates. Media events
  use these fields for position and duration. A slider value request
  uses `x` for the requested value.
- `dx`, `dy` — Scroll deltas in logical units. Positive values scroll
  right and down.
- `width`, `height` — Current window dimensions in logical units.
- `scale` — Device pixels per logical unit. Fractional values are valid.
- `key` — Key code, click count, accessibility action, selection source or media status.
- `mods` — [Modifier and appearance bits](#keys-and-modifiers).
- `target` — Semantic ID, media stream ID, resource ID or file dialog request ID. Zero permits
  ordinary keyboard input to follow the current UI focus.
- `start`, `length` — UTF-8 byte position and count for an edit or selection.
  Preedit uses `start` for the cursor in its own payload. For a file drop
  the fields count paths instead of bytes.

### `input`

Create an input record with neutral field values.

`fn input(kind: i32) -> Input`

**Args**
- `kind` — Event code. The constructor stores the supplied value.

**Returns** — A record with `scale = 1`, `start = -1` and all other fields
except `kind` set to zero.

### Event codes

| Code | Event | Meaning |
| --- | --- | --- |
| 1 | Ready | Start the UI with the supplied dimensions, scale and appearance. |
| 2 | Resize | Update the window size or device scale. |
| 3 | Move | Move the pointer to `x, y`. |
| 4 | Down | Press the primary pointer button. Set `key` to 1, 2 or 3 for a single, double or triple click. Zero also means a single click. |
| 5 | Up | Release the primary pointer button. |
| 6 | Scroll | Apply `dx, dy` at `x, y`. |
| 7 | Key down | Press `key` with the supplied modifiers. |
| 8 | Key up | Release `key`. |
| 9 | Commit | Replace `length` bytes from `start` with `bytes`. A negative start uses the selection. |
| 10 | Preedit | Show `bytes` separately from committed text. Empty bytes clear the composition. A negative start places the cursor at the end. |
| 11 | Cancel | Cancel an interaction after focus or pointer capture is lost. |
| 12 | Tick | Process refresh or timer work due at `time_ms`. |
| 13 | Close | Request a window close. A headless script ends with a final Close (`key = 1`). |
| 14 | Error | Stop after a platform failure. The payload can contain a diagnostic. |
| 15 | Appearance | Read the appearance and motion preferences in `mods`. Refresh styles and font metrics. |
| 16 | Presented | Adopt the submitted frame and its input snapshot. |
| 17 | Invoke | Request an [accessibility action](#accessibility-actions) at `target`. |
| 18 | Leave | Clear hover when the pointer leaves the window. |
| 19 | Media | Read the stream ID from `target`, status from `key`, and position and duration in milliseconds from `x` and `y`. |
| 20 | Selection | Select a byte range at `target`. An accessibility request (`key = 0`) can focus the field. Apply an input method request (`key = 1`) only if the field still has focus. |
| 21 | Resource error | Report a failed resource in `target` with a message in `bytes`. Other draws can still succeed. |
| 22 | File dialog | Return the request ID in `target`. A [dialog response](../qt/dialogs/README.md#response) supplies a selected path (1), cancellation (2) or failure (3) in `key`. |
| 23 | Auxiliary down | Press the right (1) or middle (2) button. Read the button from `key` and its location from `x, y`. |
| 24 | Auxiliary up | Release the same button at `x, y`. |
| 25 | File drop | Receive one local path in `bytes` at `x, y`. Read the zero-based path index from `start` and the total path count from `length`. |
| 26 | Window state | Read the [mode](#set_mode) from `key`. |
| 27 | Activation | The window became active (`key = 1`) or inactive (`key = 0`). |

For event 19, [`view/qt/media`](../qt/media/) defines Loading (1), Ready (2),
Playing (3), Paused (4), Stopped (5), Position (6), Ended (7), Failed (8)
and FirstFrame (9). Reject notifications for retired streams. A position
report can precede the decoded image for that position.

### Accessibility actions

Invoke (17) identifies a control by its stable semantic ID. The `key`
field selects the request. These values apply only to Invoke events.

| Action | Meaning |
| --- | --- |
| 0 | Press a button, toggle a checkable control or activate a group. |
| 1 | Set focus without activation. |
| 2 | Set a slider to the absolute value in `x`. |
| 3 | Increase a slider by one step. |
| 4 | Decrease a slider by one step. |
| 5 | Scroll a multiline field to the range in `start` and `length`. Keep the current selection. |

Apply each step to the current model value. Two requests can arrive
before the next presentation. Clamp each result to the current range.

### Keys and modifiers

| Key codes | Meaning in ascending order |
| --- | --- |
| 1–4 | Tab, Enter, Space, Escape |
| 5–8 | Left, Right, Up, Down |
| 9–12 | Home, End, Backspace, Delete |
| 13–16 | Select all, Copy, Cut, Paste |
| 17–20 | Undo, Redo, Page Up, Page Down |
| 21–22 | Start of document, end of document |
| 23–24 | Previous word, next word |
| 25–26 | Delete previous word, delete next word |
| 48–57, 65–90 | Digits and uppercase letters in ASCII |
| 1001–1024 | F1 through F24 |

Combine Shift (1), Control (2), Alt (4), Meta (8), auto-repeat (16) and dark
appearance (32) with bitwise OR. Ready and Appearance can also carry
the reduced motion preference (64). Shift with Tab moves focus backward.
Qt maps the system's primary shortcut modifier to Control (2). On macOS
this is the Command key. A standard command takes precedence over a letter.
For example, Save uses 83 with bit 2. Undo uses 17. Shift extends a selection
when used with a movement key. A printable key can produce both a Key down
and a Commit. Insert only the Commit payload. A layout can use Control and
Alt together for AltGr. Match the complete modifier combination when
implementing keyboard shortcuts.

The Qt backend handles clipboard shortcuts directly. A Cut commit carries
key 15 and the selection in the displayed frame. Apply the cut only if
that nonempty range still matches the field's selection. A Paste commit
carries key 16 and uses the live selection.

For a [secure field](../builders.md#secure), disable Copy and Cut.
Use the masked UTF-8 text to address the selection and replacements.
Pass the insertion as ordinary UTF-8. An input method can remove a
selection and replace a separate range with one edit. For that case,
send Commit with key 1 and a nonnegative start. Count the replacement
range in the mask after removing the selected bullets. The UI task
applies both changes to the original text.

An explicit replacement or accessibility selection addresses the text
in the named frame. The view ignores that range if the value has changed.
Ordinary typing uses the live selection. An input method can also send a
Selection immediately after a Commit to position the caret in the new text.

### Example — replace one character by its byte range

The second character in the value occupies four UTF-8 bytes. The replacement
contains one byte. The two lengths are independent.

```some-lang
import /bytes as bytes;
import /fmt as fmt;
import view/platform as p;

fn main() -> void {
    let value: [u8; 6] = [65, 240, 159, 154, 128, 66];
    let @edit = p::event(9);
    edit.input.start = 1;
    edit.input.length = 4;
    bytes::append(&mut edit.bytes, "+");
    let start = edit.input.start as usize;
    let end = start + edit.input.length;
    let @out = array::<u8>();
    bytes::append(&mut out, &value[..start]);
    bytes::append(&mut out, &edit.bytes[..]);
    bytes::append(&mut out, &value[end..]);
    if (!bytes::equal(&out[..], "A+B")) { abort(); }
    @(fmt::println) { len(&out[..]) };
}
```

```output
3
```

## Presentation

### `Scene` struct

Own the commands, byte pool, semantics and effect data for one frame.

```text
struct Scene {
    frame: u64; commands: Array<Draw>; bytes: Array<u8>; nodes: Array<Semantic>;
    effects: Array<Effect>; samples: Array<f64>;
}
```

- `frame` — Nonzero number for a new submission. The runtime starts at 1
  and increases the number for each frame.
- `commands` — Ordered [drawing operations](#drawing-operations).
- `bytes` — Shared storage for UTF-8 strings. Each range uses a byte offset
  from the start of the pool and a byte count. No terminator is required.
- `nodes` — Ordered [semantic nodes](#semantic-struct) for the same frame.
- `effects` — [Effect descriptors](#effect-struct) for the drawing commands.
- `samples` — Kernel profiles and mask grids. A submitted frame owns its
  data and can be repainted without calling application code.

### `scene`

Create an empty batch for a frame.

`fn scene(frame: u64) -> Scene`

**Args**
- `frame` — Frame number. Reserve zero for an initial empty snapshot.

**Returns** — A scene with empty arrays and the supplied number.

### `Effect` struct

Locate a kernel and its optional mask in `Scene.samples`.

```text
extern "C" struct Effect {
    radius: f64; offset: usize; length: usize; columns: usize; rows: usize;
}
```

**Fields**
- `radius` — Kernel support in logical units. A mask alone uses zero.
- `offset` — Start index in the sample array, measured in `f64` values.
- `length` — Number of weights from the center to the edge, from 2 through
  513. Zero selects a group opacity mask without a convolution.
- `columns`, `rows` — Mask dimensions, each from 1 through 257. Both are
  zero for an unmasked filter. The row-major grid starts at `offset + length`.

Use [`view/effects`](../effects.md#record) to record a descriptor. Every
sample must be finite and in the range 0 through 1. The renderer interpolates
weights at device pixel distances. The symmetric taps must have a positive
sum. The renderer normalizes them before each horizontal and vertical pass.

### `submit`

Offer a complete scene to the backend.

`interface<B> fn submit(b: &B, scene: &Scene) -> bool;`

**Args**
- `b` — Running backend after Ready.
- `scene` — Immutable snapshot borrowed for the call.

**Returns** — `true` after the backend accepts and copies the batch. The
caller can drop or reuse its arrays immediately. Keep the matching hit
geometry in the UI task until the backend acknowledges the frame.

**Failure** — `false` rejects a malformed semantic snapshot or an unavailable
backend. Qt can also reject allocation failure or a second pending submission.
Do not wait for Presented after rejection. Qt validates drawing commands
at render time. An invalid command stream or failed raster allocation
produces Error without adopting the frame. A missing image can produce
Resource error after Presented. The headless backend records commands
without rasterizing them.

### Presentation boundary

For portable code, keep at most one frame pending per window. Continue processing
input against the last committed hit geometry. When Presented (16) names
the pending frame, replace the displayed geometry and semantic snapshot
together. Earlier input retains its previous frame number. A resize can
change the reported window size before the corresponding layout arrives.

Qt sends Presented after it flushes the backing store. The compositor can
display the image later. A hidden window can keep a pending frame until
exposure. A video repaint can update pixels without a new scene number.
The headless backend can accept several submissions and acknowledges
them in order before the next scripted input.

### `Semantic` struct

Describe a control for accessibility and input method queries.

```text
extern "C" struct Semantic {
    id: u64; role: i32; flags: u32; rect: Rect; caret: Rect;
    offset: usize; length: usize; value_offset: usize; value_length: usize;
    anchor: usize; cursor: usize; range: ValueRange;
    replace_start: usize; replace_length: usize;
}
```

- `id` — Stable control handle. Use a unique ID within the scene. Keep it
  while the same control survives. Assign a fresh ID to a replacement.
- `role` — Label (1), button (2), text field (3), group (4), slider (5),
  checkbox (6), radio button (7), switch (8) or progress bar (9).
- `flags` — Focused (1), disabled (2), checked (4), editable (8),
  focusable group (16), activatable group (32), multiline field (64),
  text replacement (128), can undo (256), can redo (512) and
  password (1024). An
  activatable group also accepts focus. At most one node can have focus.
  A text field with both disabled and editable bits clear permits
  selection and copy but rejects changes.
- `rect` — Visible bounds after clipping in logical window coordinates.
- `caret` — Caret rectangle in the same coordinates for candidate placement.
- `offset`, `length` — Accessible name in the scene byte pool.
- `value_offset`, `value_length` — Committed value in that pool, or the
  inserted bytes of a replacement. Keep placeholder and preedit text
  separate from this value. A password field is single-line. Its value
  contains one U+2022 per committed grapheme cluster. Mask its preedit
  separately. Supply only masked field content for measurement and drawing.
- `anchor`, `cursor` — Selection endpoints relative to the start of the
  value. Each endpoint must be a UTF-8 character boundary. Equal endpoints
  describe a caret with no selection.
- `range` — [Slider or progress bar values](#valuerange-struct). Use
  [`no_range()`](#no_range) for other roles and sliders without numeric actions.
- `replace_start`, `replace_length` — First byte and count to remove from
  the last presented document when bit 128 is set. Set both to zero for
  a full value.

Reject late input that refers to a retired ID. The backend can answer
system queries from this snapshot without waiting for the UI task.

#### Incremental text updates

Use LF between paragraphs. Submit a full value the first time a multiline
field appears. Wait for Presented before sending a replacement. The base
document must have the same window and field ID in the preceding snapshot.
After a frame without that field, supply the full value again.

To change part of the text, set both 64 and 128. Identify the removed
byte range in the base document. Supply the new bytes in the value range.
Set `cursor` and `anchor` for the resulting text. An empty replacement at
offset zero with no bytes removed reuses the document unchanged. Use this
form for scrolling and selection changes.

Both ends of the removed range must be UTF-8 character boundaries. A
missing document, invalid range or invalid resulting selection fails the
submission. Headless returns `false`. Qt reports Error when the window
detects the invalid change after submission. The previous frame stays
active.

### `ValueRange` struct

Describe the value and step of a slider or progress bar in its own units.

`extern "C" struct ValueRange { minimum: f64; maximum: f64; current: f64; step: f64; }`

- `minimum` — Smallest accepted value.
- `maximum` — Largest accepted value. Equal limits disable adjustment.
- `current` — Model value from `minimum` through `maximum`, inclusive.
- `step` — Positive unit of change. A slider accepts increase and decrease
  actions. A progress bar exposes a read-only value.

**Failure** — Both backends reject a range with a nonfinite field, a
value outside the limits or a nonpositive step. The all-zero record
means that the node has no numeric range. Only sliders and progress bars
can have a range.

**Example — increase a slider by one step**

```some-lang
import /fmt as fmt;
import view/platform as p;

fn main() -> void {
    let r = p::ValueRange { minimum: 0.0, maximum: 80.0, current: 25.0, step: 5.0 };
    let @request = p::input(17);
    request.target = 70;
    request.key = 3;
    if (request.target == 70 && request.key == 3) {
        let next = r.current + r.step;
        let value = if (next > r.maximum) { r.maximum } else { next };
        @(fmt::println) { value as i64 };
    }
}
```

```output
30
```

### `no_range`

Omit the numeric interface from a semantic node.

`fn no_range() -> ValueRange`

**Returns** — A record with all four fields set to zero. The
[button example](#example--share-a-text-range-with-a-button) uses this
value for a control without a numeric range.

## Drawing

### `Rect` struct

Describe a rectangle in logical window coordinates.

`extern "C" struct Rect { x: f64; y: f64; w: f64; h: f64; }`

- `x`, `y` — Top-left position. The origin is at the window's top left.
  The axes increase to the right and down.
- `w`, `h` — Nonnegative width and height. A line command uses signed
  endpoint deltas instead.

Use finite values. The backend converts logical units to device pixels.

### `rect`

Pack four coordinates into a rectangle.

`fn rect(x: f64, y: f64, w: f64, h: f64) -> Rect`

**Args**
- `x` — Horizontal origin.
- `y` — Vertical origin.
- `w` — Width or line delta along the x-axis.
- `h` — Height or line delta along the y-axis.

**Returns** — The supplied logical values without conversion or validation.

### `Draw` struct

Encode one drawing or grouping operation.

```text
extern "C" struct Draw {
    op: i32; rect: Rect; radius: f64; size: f64; color: u32;
    flags: u32; offset: usize; length: usize; resource: u64;
    text_start: usize;
}
```

- `op` — [Operation code](#drawing-operations).
- `rect` — Geometry in logical coordinates. A path segment or transform
  can use all four fields as signed coordinates.
- `radius` — Nonnegative corner radius. Zero gives square corners.
- `size` — Stroke width or font size in logical units, or a dimensionless
  opacity. Supply finite nonnegative values.
- `color` — Straight alpha and RGB in `0xAARRGGBB` form.
- `flags` — Text style, text decoration, media fitting bits, SVG source or gradient axis.
- `offset`, `length` — UTF-8 text, SVG markup or image path in `Scene.bytes`. A text
  mark uses byte offsets relative to the next text command. The length
  of a vector path counts segment records. The length of a gradient
  counts color stops. Operations 6 and 12 use
  `offset` as the index in `Scene.effects`.
- `resource` — Text node ID, video stream ID or image resource ID. A field
  uses the same ID for its text draw and its semantic node. A video command
  borrows the stream identity. Its owner must retain the session.
- `text_start` — UTF-8 byte offset of a visible paragraph in the committed
  multiline field. Use one text draw per visible paragraph. Include each
  preceding LF in the offset. Omit the paragraph's final LF from the draw.
  Use zero for other draws.

### `draw`

Create a drawing command with optional parameters set to zero.

`fn draw(op: i32, rect: Rect, color: u32) -> Draw`

**Args**
- `op` — Operation code from the table below.
- `rect` — Logical geometry. Use a zero rectangle for an unused field.
- `color` — Packed color. Use zero for operations that ignore color.

**Returns** — A command with the given fields. Set any other required
fields before adding it to a scene.

### Drawing operations

| Code | Operation | Parameters and effect |
| --- | --- | --- |
| 1 | Fill | Fill `rect` with `color` and optional rounded corners. |
| 2 | Stroke | Draw the outline inside `rect` with width `size`. |
| 3 | Text | Lay out the byte range with `size` and `flags`. Clip to `rect`. |
| 4 | Push clip | Intersect the active clip with the rounded rectangle. |
| 5 | Pop clip | Restore the clip saved by 4. |
| 6 | Backdrop filter | Apply the kernel at `offset` to earlier pixels in the current target. Limit output to the rounded rectangle and the active clip. |
| 7 | Line | Draw from `(x, y)` to `(x + w, y + h)` with width `size`. |
| 8 | Begin opacity | Isolate the enclosed draws. Set `size` from 0 through 1. |
| 9 | End opacity | Composite the entire group with the opacity from 8. |
| 10 | Video | Paint the current frame of `resource` inside `rect`. |
| 11 | Image | Load the UTF-8 path. The path and resource ID identify the cached image. |
| 12 | Begin content filter | Isolate the enclosed draws for the effect at `offset`. The local `rect` sets the mask coordinates. |
| 13 | End content filter | Apply the effect from 12 and composite the group onto its parent. |
| 14 | Text mark | Apply `color` to a range in the immediately following text draw. Flag 0 fills the selection background. Flag 1 underlines preedit text. |
| 15 | Fill path | Fill the next `length` segments with `color` using the even-odd rule. |
| 16 | Stroke path | Outline the next `length` segments with `color` and positive width `size`. |
| 17 | Push path clip | Intersect the clip with the even-odd interior of the next `length` segments. |
| 18 | Push transform | Store the two basis vectors in `rect` and the translation in `radius` and `size`. |
| 19 | Pop transform | Restore the previous coordinate system. |
| 20 | Move | Start a contour at `(x, y)`. |
| 21 | Line to | Continue the current contour to `(x, y)`. |
| 22 | Quadratic curve | Use `(x, y)` as the control point and `(w, h)` as the endpoint. |
| 23 | Cubic curve | Use `(x, y)` and `(w, h)` as control points and `(radius, size)` as the endpoint. |
| 24 | Close | Connect the last point to the start of the contour. |
| 25 | Linear gradient | Fill `rect` from left to right (flag 0) or top to bottom (flag 1). Read `length` equally spaced color stops. |
| 26 | Color stop | Supply one gradient color in `color`. |
| 27 | Static SVG | Center the view box in `rect` and preserve its aspect ratio. Read inline markup (flag 0) or a file path (flag 1). Supply `color` as the inherited `currentColor`. |

For operation 27, resolve paths under `:/view/icons/` to the bundled
[SVG files](../controls/icons/). Other file paths refer to local files.

Use [the vector module](vector.md) to record paths and transforms.
Use [`linear_gradient`](vector.md#linear_gradient) for two or more
color stops. Only a gradient can contain code 26.
For operations 18 and 23, `radius` and `size` are signed coordinates.
Codes 20 through 24 are valid only inside paths. Close groups, clips
and transforms in reverse opening order. The pairs are 4 or 17 with 5,
8 with 9, 12 with 13 and 18 with 19. A clip alone keeps the current target.
Backdrop filters can sample outside the output clip. Later draws remain sharp.
With a kernel, the mask interpolates between the source and filtered pixels.
Without a kernel, it multiplies all four premultiplied channels of the group.
The mask value is zero outside the local rectangle.

Text flags are bold (1), horizontal center (2), right alignment (4),
vertical center (8), wrap (16) and fixed pitch (128). The default is regular weight at the
top left without automatic wrapping. Center takes priority over right.
Use at most one mark immediately before a text draw. Give the mark a
nonempty range within the displayed UTF-8 text. Both endpoints must fall
on character boundaries. Treat CRLF as one break. Paint the logical
range through the shaped layout. A single range can cover separate
areas of a bidirectional line. Preedit replaces the selected text in
the draw only. Keep the committed bytes and selection in `Semantic`.

For video and raster images the default fits the full source inside the rectangle.
Cover (32) fills the rectangle and crops excess content. Stretch (64)
ignores the aspect ratio and takes priority over cover.

The Qt rasterizer limits each dimension to 32767 device pixels. It permits
at most 128 simultaneous targets including the root. The combined 512 MiB
budget includes target images, backdrop snapshots and filter buffers.
For a convolution, `radius * scale` must not exceed 512 device pixels.

### Example — share a text range with a button

The label and its accessible name use the same bytes. The button and its
text draw share one control ID.

```some-lang
import /bytes as bytes;
import /fmt as fmt;
import view/platform as p;

fn main() -> void {
    let @frame = p::scene(1);
    let bounds = p::rect(12.0, 8.0, 96.0, 36.0);
    bytes::append(&mut frame.bytes, "Open");
    push(&mut frame.commands, p::draw(1, bounds, 0xff225599));
    let @label = p::draw(3, bounds, 0xffffffff);
    label.size = 16.0;
    label.flags = 2 | 8;
    label.length = len(&frame.bytes[..]);
    label.resource = 42;
    push(&mut frame.commands, label);
    push(&mut frame.nodes, p::Semantic {
        id: 42, role: 2, flags: 0, rect: bounds, caret: p::rect(0.0, 0.0, 0.0, 0.0),
        offset: label.offset, length: label.length, value_offset: 0, value_length: 0,
        anchor: 0, cursor: 0, range: p::no_range(), replace_start: 0, replace_length: 0,
    });
    @(fmt::println) { len(&frame.commands[..]) };
}
```

```output
2
```

## Text

### `TextRequest` struct

Request layout, caret and hit information for one UTF-8 range.

```text
extern "C" struct TextRequest {
    width: f64; size: f64; flags: u32; offset: usize; length: usize;
    cursor: usize; x: f64; y: f64;
}
```

- `width` — Available logical width. A nonpositive value requests natural
  width without alignment or automatic wrapping.
- `size` — Positive logical font size up to 4096.
- `flags` — Same [text flags](#drawing-operations) as the draw. Vertical
  centering affects placement in the final rectangle. At a soft break,
  the shared cursor position normally starts the next line. Add bit 256
  to place it at the end of the preceding visual line.
- `offset`, `length` — Byte range in the pool passed to `measure`.
- `cursor` — UTF-8 byte offset relative to the range. Use a valid cursor
  boundary between zero and `length`.
- `x`, `y` — Hit point in logical coordinates relative to the text layout
  origin. Subtract any external placement offset first.

### `Metrics` struct

Return the layout measurements and cursor positions for one request.

```text
extern "C" struct Metrics {
    w: f64; h: f64; baseline: f64; caret_x: f64; caret_y: f64;
    hit: usize; prev: usize; next: usize; left: usize; right: usize;
    caret_h: f64; line_start: usize; line_end: usize;
    word_prev: usize; word_next: usize; hit_start: usize; hit_end: usize;
    hit_line_start: usize; hit_line_end: usize;
}
```

- `w`, `h` — Widest line and total layout height in logical units.
- `baseline` — Distance from the layout top to the first line's baseline.
- `caret_x`, `caret_y` — Logical position of the caret at the requested
  cursor, relative to the layout origin.
- `hit` — Cursor boundary for the requested hit point.
- `prev`, `next` — Previous and next cursor boundaries in logical order.
  Use these boundaries for Backspace and Delete.
- `left`, `right` — Adjacent cursor positions in visual order. Use these
  positions for the arrow keys. Moving left can increase the byte offset.

- `caret_h` — Height of the cursor's visual line in logical units.
- `line_start`, `line_end` — Visual line containing the cursor, excluding
  a hard line break.
- `word_prev`, `word_next` — Destinations for word movement from the cursor.
- `hit_start`, `hit_end` — Word or separator under the pointer. The glyph
  under the pointer can differ from the nearest caret boundary.
- `hit_line_start`, `hit_line_end` — Visual line under the pointer,
  excluding a hard line break.

All text positions count bytes from the start of the requested
range. Moving beyond either endpoint returns that endpoint. Qt uses
shaped text and grapheme boundaries. The headless backend
uses [deterministic test metrics](../headless/README.md#test-metrics).

### `metrics`

Initialize one output slot for text measurement.

`fn metrics() -> Metrics`

**Returns** — A record with all fields set to zero.

### `measure`

Measure a batch in request order on the UI task.

`interface<B> fn measure(b: &B, requests: &[TextRequest], bytes: &[u8], out: &mut [Metrics]) -> bool;`

**Args**
- `b` — Backend that supplies the text layout.
- `requests` — Borrowed requests with finite geometry and valid UTF-8 ranges.
- `bytes` — Borrowed byte pool shared by all requests.
- `out` — Exclusive output slice with one slot per request.

**Returns** — `true` when all slots contain results. The backend finishes
using the slices before returning. Qt can block the calling worker until
the GUI thread measures the batch.

**Failure** — A length mismatch, invalid text, invalid font size or nonfinite
geometry returns `false`. Qt can also fail during shutdown or when the
entry thread tries to wait on itself. Discard the entire output on failure.
