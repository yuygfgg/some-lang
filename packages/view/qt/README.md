# Qt desktop backend

Use Qt 6 to host a [view](../) application in one or more desktop windows.
Import the backend with `import view/qt as qt;`. Pass `qt::backend()` to the
application runner. The runner owns the UI task and starts the Qt event loop on
the process entry thread.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Window ownership | [`Qt`](#qt) · [`backend`](#backend) |
| Integration | [Dependencies](#dependencies) · [Event loop](#event-loop) · [Scene submission](#scene-submission) · [Static SVG](#static-svg) |
| Platform services | [Text and input](#text-and-input) · [Accessibility](#accessibility) · [File drops](#accept_file_drops) · [File dialogs](dialogs/README.md) |
| Verification | [Window tests](tests/README.md) · [Raster tests](renderer_tests/) |

The [counter](../../../examples/gui/counter.lang) opens a basic window.
[Fieldnotes](../../../examples/gui_carousel/README.md) adds canvas drawing,
swipe gestures and automatic page changes.

## Dependencies

Install Qt 6.5 or later with the development files for Core, Gui and Svg.
Make the Qt installation visible to CMake. Install the platform plugin for
the target desktop. Cocoa hosts the window on macOS. On Linux use the Wayland
or XCB plugin for the current session.

On macOS, CMake also uses the Objective-C++ compiler and the AppKit
framework from the system SDK to provide the Edit menu.

Add [`view`](../README.md#dependency-and-imports) to the project manifest.
Import `view/qt` in the desktop entry. The same dependency supplies the
[file dialogs](dialogs/README.md) and [media adapter](media/README.md).

Only applications that import the media adapter need Qt Multimedia.
See [local packages](../../../skills/some-lang/references/13-projects.md#133-sharing-a-local-library-across-projects)
and [CMake shims](../../../skills/some-lang/references/11-ffi.md#116-configuring-a-shim-in-a-project).

## `Qt`

Own the platform queue and its retained notification.

`struct Qt { private queue: Queue; }`

The handle supports `Send` and `Sync`. The process entry task and one UI task
share an immutable borrow. The entry task owns the application, its windows,
their renderers and all native GUI objects during `serve`. Drop the handle after
the two tasks finish. The handle releases any remaining notification.

## `backend`

Create a queue for one application run.

`fn backend() -> Qt`

**Returns** — A new backend. Creation does not open a window or connect to a display.

**Failure** — The process aborts if the backend cannot allocate the queue.

**Example — inspect a new queue before startup**

A new backend has no input. The platform sends the ready event when the
entry task starts the window.

```some-lang
import view/platform as p;
import view/qt as qt;

fn main() -> void {
    let b = qt::backend();
    match (p::poll(&b)) {
        Option::None => {},
        Option::Some(_) => abort(),
    }
}
```

```output
```

## `accept_file_drops`

Enable or disable local file drops for one live window.

`fn accept_file_drops(window: u64, enabled: bool) -> bool`

**Args**
- `window` — Application window key. Zero selects the main window.
- `enabled` — True to receive local paths. A new window starts with
  file drops disabled.

**Returns** — True when the GUI thread accepts the command for delivery.
The setting ends when the window closes.

**Failure** — A missing or retired window returns false. Call the function
at startup after Ready. A drop must offer the Copy action. Qt rejects
a mixed list if any URL lacks an absolute local UTF-8 path.

**Example — Read a dropped path**

Call `qt::accept_file_drops(0, true)` for the main window. Qt delivers one
[event](../platform/README.md#event-codes) for each path. A single-file
application can check `length` before copying a path from the event.
This example supplies one synthetic drop.

```some-lang
import /bytes as bytes;
import /fmt/raw as out;
import view/platform as p;

fn main() -> void {
    let @event = p::event(25);
    event.input.start = 0;
    event.input.length = 1;
    event.bytes = bytes::copy("/tmp/draft.txt");
    if (event.input.kind == 25 && event.input.length == 1) {
        out::write_bytes(&event.bytes[..]);
        out::write_bytes("\n");
    }
}
```

```output
/tmp/draft.txt
```

## Event loop

Use the [platform operations](../platform/platform.lang) when
implementing a runner. The [window test](tests/window.lang) shows the lifecycle.

1. Create the backend on the entry task.
2. Start a UI task with a shared borrow of the backend.
3. Call `serve` on the entry task with a UTF-8 title. Each dimension must be
   between 1 and 32768 logical units.
4. Wait for `Ready` in the UI task before submitting work.
5. Drain input with `poll`. An empty queue returns `None`.
6. Call `arm` with a fresh [one-shot event](../../../std/wait/README.md#event-lifetime).
   The queue checks for input and registers the waiter under one lock. A new
   registration releases the previous one.
7. Wait on the event and resume at step 5.
8. Stop UI work when the application accepts a main window close or receives
   a fatal error. The platform still services measurements during shutdown.
9. Call `finish` from the UI task.
10. Join the UI task after `serve` returns.

`finish` wakes a registered waiter. Further calls have no effect. If the
UI task calls `finish` before startup, `serve` returns without opening a
window. Create a new backend for each run.

One Qt application serves all [windows](../README.md#windows) on the
entry thread. Each window owns a renderer, input snapshot, accessibility
tree and timer. The main window stays alive for the run. An application
quit request targets the main window. A window close sends a request
without stopping input or painting. An application can show a confirmation
prompt or finish a save before accepting the request.

The backend applies the [size limits](../platform/README.md#windowspec-struct)
before showing each window. An additional window opens on the main
window's screen. Qt tries the right side first, then the left, bottom
and top. If no position fits, Qt chooses the candidate with the least
overlap. Opening a window does not move existing windows. On Wayland,
the compositor controls the initial position.

Qt reports activation and state changes to
the UI separately from keyboard focus changes. See
[`window_active`](../README.md#window_active) and
[`window_state`](../README.md#window_state).

The backend combines adjacent pointer motions, size reports, appearance
changes and timer ticks for the same window and frame. Adjacent playback positions
also combine when the frame and the stream ID match.

When the UI task falls behind, the queue can combine adjacent scroll
updates. Both updates must have the same frame, pointer position,
modifiers and scroll phase. Each axis must keep its direction or stay
at zero. This includes wheels that report no phase. Gesture starts,
gesture ends and zero-motion events stay separate. A direction change,
a change of active axes or any intervening event ends the sequence.

The combined event carries the sum of each axis and the last timestamp.
If a sum would be nonfinite, the updates stay separate.
[`on_event`](../README.md#on_event) and `poll` can see fewer events
than the device supplied. Use the deltas to measure motion. The queue
preserves the order of all remaining events.

The queue admits up to 4096 entries and 8 MiB of input text. An overflow adds
a terminal error. Invalid initial dimensions and missing Linux display settings
also produce an error. Qt itself can terminate startup if a required plugin
cannot load.

`Ready` reports the window size at startup. A window manager can change that
size before the first presentation. Handle every resize event. Use the
submitted geometry for input until the new layout reaches the window.

## Scene submission

The worker submits one immutable batch of commands, UTF-8 bytes, semantic
nodes and [effect samples](../effects.md#record).
The backend copies the batch before `submit` returns. `false` indicates
a malformed semantic snapshot, a busy or stopped queue, or a failed allocation.
Node IDs must be unique within a scene. One node can have focus.

The renderer derives the physical kernel from the profile at the current
device scale. It samples opacity grids at pixel centers. It can repaint a
video frame without calling the application's sampling functions.

Wait for the presentation event before submitting another frame to the same window. The event
marks a completed `QBackingStore::flush` call. The compositor may display the
image later. Earlier input keeps the previous frame number. A hidden window
keeps its pending frame until it becomes exposed. A failed render produces
an error instead of advancing the input snapshot. An unavailable image
produces a separate resource event and leaves the other draws intact.

After an idle refresh, an exposed window paints the next scene when the
GUI thread receives it. That presentation requests one display update.
If a new scene arrives first, the window holds the scene for that update.
An update with no pending scene stops this sequence. An idle window
does not schedule periodic repaints.

A zero delay requests a tick on the next update of an exposed window.
Repeated requests share one tick. A hidden window keeps that request until
the window becomes exposed. Positive delays use a separate one-shot timer in
milliseconds. The earliest deadline wins. New video frames can repaint the
current scene without rebuilding the controls.

## Static SVG

The backend bundles the [icon files](../controls/icons/) as Qt resources
under `:/view/icons/`. Qt Svg parses the original SVG documents at run time.
The renderer draws built-in icons,
[`svg`](../builders.md#svg) and [`svg_file`](../builders.md#svg_file)
directly into the active painter. Resizing preserves the aspect ratio
of the SVG view box. A theme change updates `currentColor`. An explicit
root `color` takes precedence. Literal colors keep their own values.

Use trusted, self-contained assets with a nonempty view box. Use paths,
geometric shapes, groups and local references. The loader rejects
document type declarations, external links, embedded images, scripts
and animation elements. Qt Svg determines which drawing features render.

The cache key includes the source, its kind, the resource ID and the
foreground color. Change the view key to reload an edited local file.
An unreadable file or rejected document produces [resource error 21](../platform/README.md#event-codes).
The renderer skips that graphic and keeps the other draws. It reports a
continuous failure once for the same source and resource ID.

## Text and input

The pointer changes to an I-beam over an enabled text field. Right and
middle button events reach the [application observer](../README.md#on_event)
without activating a primary button. See [key codes and modifiers](../platform/README.md#keys-and-modifiers)
for editing commands, letters, digits and function keys.

Send a batch of text requests and an equally sized output slice to `measure`
from the UI task. The GUI thread uses the renderer's text layouts. A failed
request or shutdown can return `false`. The UI task must discard the affected
batch. The GUI thread never waits for a measurement callback from the UI task.

Automatic wrapping counts spaces that fit at the end of a line. A space
that causes a line break cannot increase the measured width past the
line edge. A single grapheme can exceed the requested width. The renderer
keeps that grapheme intact.

The semantic snapshot supplies committed text, selection and the caret
rectangle. The window translates between UTF-8 byte offsets and Qt UTF-16
positions. The window stores the full document for each multiline field.
The first frame supplies the text. Later frames can send a
[replacement](../platform/README.md#incremental-text-updates).
Selection and scroll changes reuse the stored text. A replacement that
splits a UTF-8 character fails before presentation.

Ordinary keystrokes follow focus changes in the input queue. An edit with
a replacement range names the field whose committed text supplied that
range. Copy and cut use the displayed selection. A read-only field
accepts Copy and Select All. Multiline fields convert CRLF, CR, LF,
U+0085, U+2028 and U+2029 to LF on paste and input method commits.
Single-line fields remove these separators. If no text remains, paste
keeps the selection.

For [secure fields](../builders.md#secure), the window disables Copy
and Cut in the keyboard handler and the macOS Edit menu. Qt reports
`passwordEdit` to accessibility clients. The window sets the
[input method hints](https://doc.qt.io/qt-6/qt.html#InputMethodHint-enum)
for hidden, sensitive text and requests no predictions or automatic
capitalization. Surrounding text, selected text and character queries
use the displayed bullets.

On macOS, the Cocoa backend reads the system Reduce Motion preference
at startup. A change to the accessibility display options sends an
Appearance event. The backend never changes system settings. Other
platforms can use the [window theme](../README.md#window_theme)
to request reduced motion.

On macOS, the Edit menu and the keyboard share Undo, Redo, Cut, Copy,
Paste and Select All. The menu routes commands to the focused text field
in the key window. Cut and Copy require a selection. The field's semantic
flags enable Undo and Redo.

For a [Qt input method event](https://doc.qt.io/qt-6/qinputmethodevent.html),
the backend removes the selection before it applies a relative replacement.
It sends one edit for both changes. A selection in the same event refers to
the result of the edit. The UI ignores an input method selection after
focus moves to another control. Preedit text and its cursor follow the edit
and selection. A primary press asks the
[input method to commit](https://doc.qt.io/qt-6/qinputmethod.html#commit)
before moving the caret. If the input method leaves preedit active,
the window cancels that preview. Losing focus clears the window's own
preedit. A background window cannot reset the active window's input
method. The protocol carries
plain text and a cursor offset. It omits the input method's custom styling,
cursor visibility and selection direction.

The renderer uses visual cursor movement. A logical range can span several
visual runs in bidirectional text. The input method uses the measured cursor
position for the selection anchor. Character queries use the shaped glyph
bounds to locate each run.

## Accessibility

The window exposes an ordered list of semantic children. A surviving node ID
keeps its accessible identity across frames. Use a fresh ID after removal or
replacement. Use the text field ID as the resource of its text draw so
character geometry uses the same layout. System queries read the committed
snapshot on the GUI thread. Each notification identifies a live object in
that snapshot. Text notifications include the current caret position,
even after the selection clears.

Focus, activation, selection and edit requests return through the input
queue. A request to edit an unfocused field first requests focus for that
field. A disabled field exposes no editing interface.
Groups can expose focus and activation independently of their children.
Checkboxes, radio buttons and switches expose their current checked state
and accept toggle or press actions. Builds with Qt 6.11 or later expose
the switch role. Earlier builds use the checkbox role for switches.
A progress bar exposes a read-only value without adjustment actions.
A slider with a [numeric range](../platform/README.md#valuerange-struct)
uses `QAccessibleValueInterface` for the current value, limits and step.
The window clamps a finite request to the displayed range. The window
ignores nonnumeric and nonfinite requests. An increase or decrease sends
a relative [action](../platform/README.md#accessibility-actions) to
the UI task. The next committed scene supplies the resulting value.
Disabled controls and sliders with equal limits reject actions.

A text query that includes either half of a UTF-16 surrogate pair returns
the complete character. A multiline field reports a single document to
the screen reader. Each visible paragraph supplies its own character
geometry. A query for a paragraph outside the scene returns an empty
rectangle. `scrollToSubstring` requests that the UI reveal a multiline
range without changing the selection.
