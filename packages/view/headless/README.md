# Scripted windows with `view/headless`

Use `import view/headless as h;` and `import view/platform as p;` to test
the GUI runtime with a deterministic clock and text measurements. The
backend records scene commands and semantic nodes. It needs no Qt
installation, platform window or display server.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Create a window | [`Headless`](#headless) · [`backend`](#backend) · [`delayed`](#delayed) · [Event order](#event-order) |
| Additional windows | [`to_window`](#to_window) · [`last_scene_for`](#last_scene_for) · [`window_title`](#window_title) |
| Prepare input | [`pointer`](#pointer) · [`key`](#key) · [`commit`](#commit) |
| Inspect output | [`Stats`](#stats-struct) · [`stats`](#stats) · [`last_scene`](#last_scene) |
| Measure text | [Test metrics](#test-metrics) |

See the [platform protocol](../platform/platform.lang), the
[GUI execution model](../../../docs/gui-design.md#gui-execution-model)
and the [task tutorial](../../../skills/some-lang/references/10-tasks.md).

## Window lifecycle

### `Headless`

Own one script, a shared clock, one scene per window and the notification state.

`struct Headless`

All fields are private. One root task runs `p::serve`. One UI task polls
input and submits scenes. Share a borrow of the backend between the tasks
and join the UI task before dropping the owner. The backend implements
`p::Backend`. Use a new backend for each run.

### `backend`

Create a backend with a clock that starts at zero milliseconds.

`fn backend(script: Array<p::Event>) -> Headless`

**Args**
- `script` — Owned events in delivery order. Pass an empty array to test
  startup and shutdown. The backend supplies Ready, Presented and Close.

**Returns** — A new [`Headless`](#headless). The backend consumes each
script event once. It keeps the last scene available after shutdown.

**Failure** — Initial dimensions outside 1 through 32768 produce error
event 14. The UI task must call `p::finish` on both success and failure.

### `delayed`

Simulate input while a submitted frame waits for presentation.

`fn delayed(script: Array<p::Event>, delay_ms: u32) -> Headless`

**Args**
- `script` — Owned events in delivery order, as for [`backend`](#backend).
- `delay_ms` — Simulated milliseconds from submission to presentation.
  Zero gives the same ordering as `backend`. Timestamps saturate at the
  largest `u64` value.

**Returns** — A backend that delivers earlier input and timer events before
the acknowledgment. Presented wins a tie. An event with frame zero uses
the last presented frame. Before the first presentation this value is zero.
The script drains queued presentations before the automatic close.

**Failure** — Same startup errors as [`backend`](#backend).

**Example — observe two clicks around a presentation**

The first press precedes the first frame. The second press and the frame
are due at the same time.

```some-lang
import /fmt as fmt;
import /wait as w;
import view/headless as h;
import view/platform as p;

fn main() -> void {
    let @first = h::pointer(4, 12.0, 8.0);
    first.input.time_ms = 5;
    let @second = h::pointer(4, 12.0, 8.0);
    second.input.time_ms = 10;
    let b = h::delayed([move first, move second], 10);
    let ready = w::event();
    p::arm(&b, &ready);
    let ui = spawn(|| with (window = &b, start = move ready) {
        w::wait(&start);
        while (true) {
            let event = match (p::poll(window)) { Option::Some(e) => move e, _ => abort(), };
            match (event.input.kind) {
                1 => {
                    let scene = p::scene(7);
                    if (!p::submit(window, &scene)) { abort(); }
                },
                4 => { @(fmt::println) { event.input.frame }; },
                13 => { break; },
                _ => {},
            }
        }
        p::finish(window);
    });
    p::serve(&b, "Timing", 320, 240);
    join(move ui);
}
```

```output
0
7
```

The [scroll test](../tests/scrolling.lang) keeps the displayed
thumb in place while the model changes. The [editor test](../../../examples/gui_editor/tests/in_flight.lang)
changes the selection while the old paragraph controls are still visible.

### Event order

1. Start the UI task. Before startup, `p::poll` returns `None`. To park,
   register one event with `p::arm` and wait on it.
2. Call `p::serve` on the root task. Ready (1) supplies the window size.
   A pending waiter wakes. A later call to `p::arm` signals immediately.
3. Submit a scene. Each accepted submission copies the scene and queues
   Presented (16). By default this event precedes the next scripted event.
   The headless backend can accept
   another scene immediately. It preserves the acknowledgment order.
4. Poll the remaining input. A script event with frame zero uses the most
   recently acknowledged frame. A nonzero frame number is preserved.
5. Stop on Error (14) or an accepted main window Close (13). A scripted
   Close can be cancelled. Script exhaustion sends a final Close with
   `key = 1`, even when another animation is scheduled. This event bypasses
   the application close handler.
6. Call `p::finish` to wake the root task. The backend rejects further
   submissions. The root task can now join the UI task.

`time_ms` is an absolute script timestamp. An earlier timestamp retains
the current clock value. Resize (2) changes the scale and clamps the
logical dimensions to the window's [size limits](../platform/README.md#windowspec-struct).
Appearance (15) changes the dark-mode and reduced-motion bits in `mods`.

The backend reports a change to the requested window mode with event 26
after Ready. Multiple requests before delivery produce one event with
the latest mode.
Use a scripted mode change to simulate a native title bar action.
Use event 27 to simulate activation or deactivation. The backend does
not resize or hide a window when its mode changes.

`p::request(b, n)` schedules a tick (12) after `n` milliseconds. Zero
requests a display refresh after 16 milliseconds. Each window keeps
its earliest timer and its earliest refresh. The clock visits those
deadlines before later script events. A single tick handles simultaneous
deadlines on the same window, including a scripted tick at that time.
Add a future script event to advance the clock across pending deadlines.
No wall time elapses in the simulated clock between calls.

The backend checks semantic nodes before accepting a scene. Each ID must
be unique. At most one node can have focus. Rectangles need finite values
and nonnegative dimensions. Labels and values need valid UTF-8 ranges.
Field selections must start and end at UTF-8 character boundaries.
For a [multiline replacement](../platform/README.md#incremental-text-updates),
the backend uses the previous accepted scene for that window. The scene
returned by `last_scene` includes the resulting document and selection.
Sliders and progress bars accept a [numeric range](../platform/README.md#valuerange-struct).
The backend checks the limits, current value and step. Script
[Invoke events](../platform/README.md#accessibility-actions) to test
absolute values and repeated step requests.
An invalid scene returns false from `p::submit` and leaves the previous
scene in place. The backend records drawing commands without rasterizing
or validating them.

## Prepare input

### `to_window`

Route a scripted event to a specific native window lifetime.

`fn to_window(window: u64, @event: p::Event) -> p::Event`

**Args**
- `window` — Platform handle. Zero selects the main window. The view
  runner assigns handles 1, 2 and so on in creation order. A reopened
  application key receives a fresh handle.
- `event` — Owned event to route.

**Returns** — The supplied event with the specified handle. A script can
target an old handle to check that the application ignores late input.

### `last_scene_for`

Copy the last scene submitted to a window.

`fn last_scene_for(b: &Headless, window: u64) -> Option<p::Scene>`

**Args**
- `b` — Backend to inspect.
- `window` — Platform handle as for [`to_window`](#to_window).

**Returns** — An owned scene or `None` for an absent window. The frame
number is zero before the first submission. [`last_scene`](#last_scene)
selects the main window. A window closed individually has no scene.
The backend keeps the remaining scenes available after shutdown.

### `window_title`

Copy the current title of a window.

`fn window_title(b: &Headless, window: u64) -> Option<Array<u8>>`

**Args**
- `b` — Backend to inspect.
- `window` — Platform handle as for [`to_window`](#to_window).

**Returns** — An owned UTF-8 title or `None` for an absent window.

### Example — Target a second window

Both windows submit frame 1. The script routes one input event to
the second window. The application key 42 and platform handle 1 have
different roles.

```some-lang
import /fmt as fmt;
import /unwrap;
import /wait as w;
import view/headless as h;
import view/platform as p;

fn ui(b: &h::Headless, ready: w::Event) -> void {
    w::wait(&ready);
    while (true) {
        let event = p::poll(b).unwrap();
        let id = event.input.window;
        match (event.input.kind) {
            1 => {
                if (id == 0 && !p::open_window(b, 1, 42, "Inspector", p::window_spec(120, 60))) { abort(); }
                let display = p::target(b, id);
                let scene = p::scene(1);
                if (!p::submit(&display, &scene)) { abort(); }
            },
            16 => { @(fmt::println) { "{} {}", id, event.input.frame }; },
            4 => { if (!p::set_title(b, id, "Selected")) { abort(); } },
            13 => { break; },
            _ => abort(),
        }
    }
    p::finish(b);
}

fn main() -> void {
    let b = h::backend([h::to_window(1, h::pointer(4, 4.0, 4.0))]);
    let ready = w::event();
    p::arm(&b, &ready);
    let child = spawn(|| with (q = &b, start = move ready) ui(q, move start));
    p::serve(&b, "Main", 220, 120);
    join(move child);
    let name = h::window_title(&b, 1).unwrap();
    let scene = h::last_scene_for(&b, 1).unwrap();
    @(fmt::println) { "{} {}", &name[..], scene.frame };
}
```

```output
0 1
1 1
Selected 1
```

### `pointer`

Create a pointer event in window coordinates.

`fn pointer(kind: i32, x: f64, y: f64) -> p::Event`

**Args**
- `kind` — Move (3), down (4), up (5) or scroll (6).
- `x` — Horizontal coordinate in logical units.
- `y` — Vertical coordinate in logical units.

**Returns** — An owned event. For scrolling, set `input.dy` to the
vertical distance. Positive values move down. For double or triple
clicks, set `input.key` on Down to 2 or 3.

### `key`

Create a keyboard event.

`fn key(kind: i32, key: i32, mods: u32) -> p::Event`

**Args**
- `kind` — Key down (7) or key up (8).
- `key` — A key code from the platform protocol.
- `mods` — A modifier mask. Use zero for an unmodified key.

**Returns** — An owned event with an empty text payload.

### `commit`

Create a text commit that replaces the current selection.

`fn commit(data: &[u8]) -> p::Event`

**Args**
- `data` — UTF-8 bytes. The helper copies the bytes without validating them.

**Returns** — An owned event (9). Override `input.start` and `input.length`
for an explicit replacement range.

## Inspect output

### `Stats` struct

Report the counters and simulated time for one backend.

```text
struct Stats {
    submitted: usize;
    presented: usize;
    measured: usize;
    ticks: usize;
    time_ms: u64;
}
```

- `submitted` counts accepted scenes.
- `presented` counts delivered acknowledgments.
- `measured` counts text requests in successful batches.
- `ticks` counts delivered timer, refresh and scripted ticks.
- `time_ms` is the current simulated time in milliseconds.

### `stats`

Read a snapshot of the counters.

`fn stats(b: &Headless) -> Stats`

**Args**
- `b` — The backend to inspect.

**Returns** — A copy of [`Stats`](#stats-struct) at the time of the call.

### `last_scene`

Copy the last accepted scene.

`fn last_scene(b: &Headless) -> p::Scene`

**Args** — Same as [`stats`](#stats).

**Returns** — An owned copy of the frame number, draw commands, bytes,
semantic nodes and [effect samples](../effects.md#record). Before the
first submission the result is an empty scene with frame zero.

**Example — observe a submitted frame**

```some-lang
import /fmt as fmt;
import /wait as w;
import view/headless as h;
import view/platform as p;

fn ui(b: &h::Headless, ready: w::Event) -> void {
    w::wait(&ready);
    while (true) {
        match (p::poll(b)) {
            Option::Some(e) => {
                if (e.input.kind == 1) {
                    let scene = p::scene(7);
                    if (!p::submit(b, &scene)) { abort(); }
                }
                if (e.input.kind == 4 && e.input.frame != 7) { abort(); }
                if (e.input.kind == 13 || e.input.kind == 14) { break; }
            },
            Option::None => abort(),
        }
    }
    p::finish(b);
}

fn main() -> void {
    let b = h::backend([h::pointer(4, 12.0, 6.0), h::key(7, 1, 0), h::commit("name")]);
    let ready = w::event();
    p::arm(&b, &ready);
    let task = spawn(|| with (q = &b, event = move ready) ui(q, move event));
    p::serve(&b, "Test", 320, 240);
    join(move task);
    let totals = h::stats(&b);
    let scene = h::last_scene(&b);
    @(fmt::println) { "{} {}", totals.presented, scene.frame };
}
```

```output
1 7
```

## Test metrics

Call `p::measure` before or during a run. The backend assigns a cell width
of `0.6 * size`, a line height of `1.25 * size` and a baseline of `size`.
CJK characters and common emoji occupy two cells. Tabs occupy four.
The model uses the same Unicode 16.0 extended grapheme clusters as
[secure fields](../builders.md#secure). The
[table generator](../../../tools/generate-view-graphemes.py) lists the
input files and verifies the Unicode boundary tests. See the
[Unicode license](../core/Unicode.LICENSE).
Cursor and hit positions are byte offsets relative to
the request's text. A cursor inside a cell moves to the start of the cell.

Explicit line breaks include CRLF. Flag 16 wraps text at the last space,
hyphen or wide cell that fits. Long words wrap at a cell boundary.
Flags 2 and 4 center or right-align each line within a positive width.
Flag 256 places a caret at the previous line end when two lines share
a soft break. The result includes the cursor's line, the line under the
pointer and the word under the pointer. The word model groups letters
and digits, spaces and ASCII punctuation separately.
The test model places every cell from left to right. It sets `left` to
`prev` and `right` to `next`. The recorded scene retains logical UTF-8
selection and preedit ranges. These fixed metrics omit font shaping
and bidirectional ordering.
Test those behaviors on the native backend.

Each request needs a finite width and finite hit coordinates. The font
size must be greater than zero and at most 4096. A nonpositive width
disables wrapping and alignment. Invalid numbers, invalid UTF-8, an
invalid byte range or an output length mismatch return false. Discard
all output from a failed batch.

**Example — measure a wrapped label**

```some-lang
import /fmt as fmt;
import view/headless as h;
import view/platform as p;

fn main() -> void {
    let b = h::backend([]);
    let q = p::TextRequest { width: 24.0, size: 10.0, flags: 16, offset: 0,
        length: 5, cursor: 3, x: 6.0, y: 13.0 };
    let @out = [p::metrics()];
    if (!p::measure(&b, &[q], "ab cd", &mut out[..])) { abort(); }
    @(fmt::println) { "{} {} {}", out[0].w as i64, out[0].h as i64, out[0].hit };
}
```

```output
18 25 4
```

## Tests

Run these commands from the repository root. Both programs exit silently
on success. The [script test](tests/script.lang) checks ordering, timing,
scene ownership and startup failure. The [text test](tests/text.lang)
checks cursor boundaries, invalid input and reflow.

```sh
SOME_WORKERS=1 some-lang run --manifest-path packages/view/some.toml --entry headless-script
some-lang run --manifest-path packages/view/some.toml --entry headless-text
```
