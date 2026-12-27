# Desktop views

Use `import view;` to build one or more windows from an application model.
The application supplies ordinary functions. The runtime owns the event loop,
widget state, layout, input routing and drawing commands. Choose a
[Qt window](qt/README.md) or a [scripted window](headless/README.md)
at the call site. The core and scripted windows run without Qt.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Set up a project | [Dependency and imports](#dependency-and-imports) · [Qt installation](qt/README.md#dependencies) |
| Start a window | [Example](#example--count-activations) · [`application`](#application) · [`Application`](#application-struct) |
| Configure | [`.title`](#title) · [`.window_title`](#window_title) · [`.size`](#window_size) · [`.window_theme`](#window_theme) |
| Window size | [`.min_size`](#min_size) · [`.max_size`](#max_size) · [Additional window minimum](#window_min_size) · [Additional window maximum](#window_max_size) |
| Window state | [`WindowMode`](#windowmode-enum) · [`.window_mode`](#window_mode) · [`.mode`](#mode) · [`window_state`](#window_state) · [`window_active`](#window_active) |
| Window lifetime | [`Window`](#window-struct) · [`window`](#window) · [`.windows`](#windows) · [`.on_close`](#on_close) · [`.exit_when`](#exit_when) |
| Receive messages | [`.on_event`](#on_event) · [`.subscription`](#subscription) · [`.subscriptions`](#subscriptions) · [Background work](work.md) |
| Run and stop | [`.run`](#run) · [`.run_model`](#run_model) · [`RunError`](#runerror) · [`BuildError`](#builderror) |
| Edit documents | [Continuous editor](builders.md#text_editor) · [Document storage](document.md) · [Confirmation dialog](builders.md#dialog) · [File dialogs](qt/dialogs/README.md) |
| Compose | [Builders and selectors](builders.md) · [Geometry and flex layout](layout.md) · [Themes and styles](styles.md) |
| Add icons | [Built-in icons and buttons](controls/icons.md) · [Inline SVG](builders.md#svg) · [SVG file](builders.md#svg_file) · [Icon gallery](../../examples/gui/README.md#try-the-icon-gallery) |
| Filter a layer | [Custom kernels and masks](effects.md) · [Content](builders.md#filter) · [Backdrop](builders.md#backdrop_filter) |
| Extend | [Widget protocol](widget.md) · [Custom containers](custom_layout.md) · [Controls](controls/README.md) · [Platform protocol](platform/README.md) |
| Verify | [Tests](#verification) · [Ownership](../../skills/some-lang/references/02-ownership.md) · [Tasks](../../skills/some-lang/references/10-tasks.md) |

## Dependency and imports

Add one dependency to the project manifest. Set the path relative to
the project root. This example uses the [Counter project](../../examples/gui/some.toml).
If you copy the library into another repository, copy the entire
`packages/view` directory. Its manifest references the nested packages.

```toml
[dependencies.view]
path = "../../packages/view"
```

Choose the modules in each source file. The compiler builds the native
components that the program imports, including indirect imports.

| Import | Purpose |
| --- | --- |
| `import view;` | Build views and run the application. |
| `import view/controls as c;` | Add [controls and themes](controls/README.md). Try the [control gallery](../../examples/gui/README.md#explore-the-control-gallery). |
| `import view/controls/timeline as seek;` | Build a [timeline](controls/timeline.md) without a decoder. |
| `import view/effects as fx;` | Define [filters and opacity masks](effects.md) in some-lang. |
| `import view/qt as qt;` | Host desktop windows with [Qt Core, Gui and Svg](qt/README.md). |
| `import view/qt/dialogs as dialogs;` | Open [system file dialogs](qt/dialogs/README.md). |
| `import view/qt/media as media;` | Play video with [Qt Multimedia](qt/media/README.md). |
| `import view/headless as h;` | Test with [scripted events](headless/README.md) without a display. |
| `import view/platform as p;` | Work with [events, scenes and text requests](platform/README.md). |
| `import view/platform/vector as v;` | Draw and clip [vector paths](platform/vector.md). |

The [counter entry](../../examples/gui/counter.lang) passes `qt::backend()`
to the application runner. The [test project](tests/some.toml) uses
the same dependency with `view/headless`.

### Example — Count activations

Each button owns a boxed step. The first activation takes the box.
The next build supplies another box before the second activation.

```some-lang
import view;
import view/headless as h;
import /fmt/raw as out;
import /unwrap;

fn boot() -> i64 { 0 }
fn update(count: &mut i64, step: Box<i64>) -> void {
    *count += unbox(move step);
}
fn screen(count: &i64) -> View<Box<i64>> {
    button("Add").on_press(boxed(1)).into_view()
}
fn main() -> void {
    let b = h::backend([
        h::pointer(4, 40.0, 20.0), h::pointer(5, 40.0, 20.0),
        h::key(7, 2, 0), h::key(8, 2, 0),
    ]);
    let count = application(boot, update, screen)
        .title("Counter").size(120, 44).run_model(&b).unwrap();
    out::write_i64(count);
    out::write_bytes("\n");
}
```

```output
2
```

## Window configuration

### `Application` struct

Own the callbacks and configuration for one run.

`struct Application<S, M, R>`

All fields are private. `S` is the model. `M` is the message type.
`R` is the result of an update. Use `void` for a synchronous update
or [`Command<M>`](work.md#command) to start work after an update.
The run methods require an implementation of the internal `jobs::Effect<M>`
interface for `R`. Both supported result types supply one.

### `application`

Create a window description without starting the backend.

`fn application<S, M, R>(boot: fn() -> S, update: fn(&mut S, M) -> R, view: fn(&S) -> View<M>) -> Application<S, M, R>`

**Args**
- `boot` — Create the initial model on the UI task after the backend reports readiness.
- `update` — Consume one message with exclusive access to the model.
- `view` — Borrow the model and return a fresh description. Keep side effects outside this function.

**Returns** — An application with title `some-lang`, size 800 × 560 logical
units, system appearance, no event observer and no subscription.

A build consumes the [view](builders.md#view-struct). Text builders copy
borrowed bytes or take an owned string. A binding must own any data that
must outlive the model borrow. Use an ID in the message to look an item
up again. A view can contain a finite generator. The builder consumes
the generator before the model changes.

### `title`

Set the initial window title.

`fn title<S, M, R>(@app: Application<S, M, R>, title: &[u8]) -> Application<S, M, R> = .title`

**Args**
- `app` — Application to configure.
- `title` — UTF-8 title. The application copies these bytes.

**Returns** — The application with the new title.

### `window_title`

Compute the main window title from the current model.

`fn window_title<S, M, R>(@app: Application<S, M, R>, describe: fn(&S) -> Array<u8>) -> Application<S, M, R> = .window_title`

**Args**
- `app` — Application to configure.
- `describe` — Return owned UTF-8 bytes for the main window.

**Returns** — The application with the new title function. The platform
uses [`.title(...)`](#title) at startup. Each build compares the returned
bytes with the previous title. The runtime sends only changes.

### `Window` struct

Describe an additional top-level window for one build.

`struct Window<M> { key: u64; title: Array<u8>; spec: platform::WindowSpec; state: WindowMode; body: View<M>; }`

- `key` — Stable application key. Zero identifies the main window.
- `title` — Owned UTF-8 title.
- `spec` — [Initial content size and limits](platform/README.md#windowspec-struct).
- `state` — Requested [window mode](#windowmode-enum).
- `body` — Owned view. Its messages use the application's message type.

### `window`

Create a description for [`.windows(...)`](#windows).

`fn window<M>(key: u64, title: &[u8], width: i32, height: i32, body: View<M>) -> Window<M>`

**Args**
- `key` — Unique nonzero key for this application window.
- `title` — UTF-8 title. The constructor copies the bytes.
- `width` — Initial width in logical units, from 1 through 32768.
- `height` — Initial height in logical units, from 1 through 32768.
- `body` — Root view of this window. Use `.map(...)` to include the
  window key in a child message.

**Returns** — An owned description. The runtime opens the window after
the build validates the keys.

### `windows`

Declare which additional windows the model needs.

`fn windows<S, M, R>(@app: Application<S, M, R>, describe: fn(&S) -> Array<Window<M>>) -> Application<S, M, R> = .windows`

**Args**
- `app` — Application to configure.
- `describe` — Return an owned array of [window descriptions](#window).
  The default returns an empty array.

**Returns** — The configured application. The runtime matches windows
by key. A retained window keeps its user-selected size, focus, scroll
position and frame sequence. A new description can change its title, mode
and body. Size limits apply at creation. Omit a key to close that window.
Reintroducing the key starts a new lifetime. The runtime rejects queued
events for the previous lifetime.

One UI task owns the model and processes messages from all windows.
Each window has its own mounted tree, input method state and frame
acknowledgements. The main window owns the application lifetime. An
accepted request to close the main window ends the run.

**Errors** — Zero or duplicate keys produce `RunError::DuplicateWindow(key)`.
The runtime validates all keys before opening or removing windows.
A platform failure during window creation or a title change ends the run.

### `on_close`

Handle a native close request before the runtime removes the window.

`fn on_close<S, M, R>(@app: Application<S, M, R>, close: fn(&S, u64) -> Option<M>) -> Application<S, M, R> = .on_close`

**Args**
- `app` — Application to configure.
- `close` — Receive the current model and the application window key.
  Return `None` to accept the request. Return `Some(message)` to keep the
  window open and send a message to `update`.

**Returns** — The application with the new handler. The default accepts
all close requests. If an additional window accepts a native close,
the runtime ignores that key until a build omits it. An application
can return a message that removes the key from the model immediately.

To ask for confirmation, return a message that shows the prompt. Keep
the model active while a save operation runs. Use [`.exit_when(...)`](#exit_when)
to exit after confirmation or a successful save. Programmatic removal and
fatal errors bypass the handler.

### `exit_when`

End the application run when the model requests shutdown.

`fn exit_when<S, M, R>(@app: Application<S, M, R>, exit: fn(&S) -> bool) -> Application<S, M, R> = .exit_when`

**Args**
- `app` — Application to configure.
- `exit` — Return true to stop before the next build. The default returns false.

**Returns** — The application with the new exit condition. The UI task
checks the condition before the first build and after processing updates.
Normal shutdown cancels interactions and jobs. The runner skips the
final frame when the condition is true.

### Example — Share a model between two windows

A click in the first additional window changes the shared count. The
close handler turns a request on the main window into an update.

```some-lang
import /bytes as bytes;
import /fmt as fmt;
import /unwrap;
import view;
import view/headless as h;

struct Model { count: i64; done: bool; }
enum Msg { Add, Quit }

fn boot() -> Model { Model { count: 0, done: false } }
fn update(m: &mut Model, msg: Msg) -> void {
    match (msg) {
        Msg::Add => { (*m).count += 1; },
        Msg::Quit => { (*m).done = true; },
    }
}
fn screen(m: &Model) -> View<Msg> { text("Main").into_view() }
fn auxiliary(m: &Model) -> Array<Window<Msg>> {
    [window(7, "Controls", 120, 44, button("Add").on_press(Msg::Add).into_view())
        .min_size(100, 40).max_size(360, 80)]
}
fn caption(m: &Model) -> Array<u8> {
    if ((*m).count == 0) { bytes::copy("Empty") } else { bytes::copy("Updated") }
}
fn closing(m: &Model, key: u64) -> Option<Msg> {
    if (key == 0) { Option::Some(Msg::Quit) } else { Option::None }
}
fn finished(m: &Model) -> bool { (*m).done }
fn main() -> void {
    let b = h::backend([
        h::to_window(1, h::pointer(4, 12.0, 12.0)),
        h::to_window(1, h::pointer(5, 12.0, 12.0)),
        platform::event(13),
    ]);
    let m = application(boot, update, screen).min_size(240, 160).windows(auxiliary)
        .window_title(caption).on_close(closing).exit_when(finished)
        .run_model(&b).unwrap();
    let name = h::window_title(&b, 0).unwrap();
    @(fmt::println) { "{} {}", m.count, &name[..] };
}
```

```output
1 Updated
```

See [Scoreboard](../../examples/gui/README.md#share-a-score-between-two-windows)
for a desktop example with a confirmation prompt.

### `window_size`

Request the initial size of the content area.

`fn window_size<S, M, R>(@app: Application<S, M, R>, width: i32, height: i32) -> Application<S, M, R> = .size`

**Args**
- `app` — Application to configure.
- `width` — Positive width in logical units.
- `height` — Positive height in logical units.

**Returns** — The configured application. The window manager can assign
another size. Use the dimensions of the ready and resize events for
responsive layouts.

**Failure** — A backend can reject invalid dimensions at startup.

### `min_size`

Set the minimum content size of the main window.

`fn min_size<S, M, R>(@app: Application<S, M, R>, width: i32, height: i32) -> Application<S, M, R> = .min_size`

**Args**
- `app` — Application to configure.
- `width` — Minimum width in logical units, from 1 through 32768. The default is 1.
- `height` — Minimum height in the same range. The default is 1.

**Returns** — The application with the new lower limits. The backend
clamps the initial size to the specified range before opening the window.

**Failure** — Invalid limits or a minimum above the matching maximum
produce `RunError::Platform` at startup.

### `max_size`

Set the maximum content size of the main window.

`fn max_size<S, M, R>(@app: Application<S, M, R>, width: i32, height: i32) -> Application<S, M, R> = .max_size`

**Args**
- `app` — Application to configure.
- `width` — Maximum width in logical units, from 1 through 32768. The default is 32768.
- `height` — Maximum height in the same range. The default is 32768.

**Returns** — The application with the new upper limits. Use equal
minimum and maximum dimensions to request a fixed size.

**Failure** — See [`min_size`](#min_size).

### `window_min_size`

Set the minimum size when the backend creates an additional window.

`fn window_min_size<M>(@w: Window<M>, width: i32, height: i32) -> Window<M> = .min_size`

**Args**
- `w` — Owned [window description](#window-struct).
- `width` — Minimum content width in logical units. The default is 1.
- `height` — Minimum content height in logical units. The default is 1.

**Returns** — The description with the new lower limits.

**Failure** — The same limits as [`min_size`](#min_size) apply at creation.

### `window_max_size`

Set the maximum size when the backend creates an additional window.

`fn window_max_size<M>(@w: Window<M>, width: i32, height: i32) -> Window<M> = .max_size`

**Args**
- `w` — Owned [window description](#window-struct).
- `width` — Maximum content width in logical units. The default is 32768.
- `height` — Maximum content height in logical units. The default is 32768.

**Returns** — The description with the new upper limits.

**Failure** — The same limits as [`max_size`](#max_size) apply at creation.

### `WindowMode` enum

Describe a requested or reported window state.

`enum WindowMode { Normal, Minimized, Maximized, Fullscreen }`

- `Normal` — Restore the window to its regular size.
- `Minimized` — Ask the desktop to minimize the window.
- `Maximized` — Expand the window within the desktop's work area.
- `Fullscreen` — Request the full display area.

### `window_mode`

Request a state for the main window from the current model.

`fn window_mode<S, M, R>(@app: Application<S, M, R>, state: fn(&S) -> WindowMode) -> Application<S, M, R> = .window_mode`

**Args**
- `app` — Application to configure.
- `state` — Return the requested [mode](#windowmode-enum). The default is `Normal`.

**Returns** — The configured application. The runtime sends a request
when the returned mode changes. An unrelated rebuild preserves a change
made through the native title bar. Use [`window_state`](#window_state)
to synchronize the model with native changes. A window manager can
decline or delay a request.

### `mode`

Request a state for an additional window.

`fn mode<M>(@w: Window<M>, state: WindowMode) -> Window<M> = .mode`

**Args**
- `w` — Owned [window description](#window-struct).
- `state` — Requested [mode](#windowmode-enum). The default is `Normal`.

**Returns** — The description with the new mode. The same change
rules as [`window_mode`](#window_mode) apply to each key.

### `window_state`

Read a reported mode change in an [event observer](#on_event).

`fn window_state(event: &platform::Event) -> Option<WindowMode>`

**Args**
- `event` — Borrowed event. Read `event.input.window` for the application key.

**Returns** — The reported mode or `None` for another event or an unknown mode.

### `window_active`

Read a native activation change in an [event observer](#on_event).

`fn window_active(event: &platform::Event) -> Option<bool>`

**Args**
- `event` — Borrowed event. Read `event.input.window` for the application key.

**Returns** — `Some(true)` on activation, `Some(false)` on deactivation and
`None` for other events. A widget can keep its local focus while another
window is active.

### `window_theme`

Override the system theme at the root of each window.

`fn window_theme<S, M, R>(@app: Application<S, M, R>, theme: Theme) -> Application<S, M, R> = .window_theme`

**Args**
- `app` — Application to configure.
- `theme` — Full [theme or patch](styles.md). Unset roles follow system appearance.

**Returns** — The application with the new override. Each appearance
event resolves the override again. A local `.theme(...)` applies to a subtree.

### `on_event`

Observe window events and optionally produce a message.

`fn on_event<S, M, R>(@app: Application<S, M, R>, observer: fn(&S, &platform::Event) -> Option<M>) -> Application<S, M, R> = .on_event`

**Args**
- `app` — Application to configure.
- `observer` — Callback that receives the current model and a borrowed
  [event](platform/README.md). Return `None` to leave the model unchanged.

**Returns** — The application with the new observer. It replaces the previous observer.

The main window's Ready event precedes the first build. Each additional
window reports Ready before its first frame. For subsequent events,
widget messages and due timer messages run before the observer. The observer
receives the application key in `event.input.window`. Zero identifies
the main window. If Escape dismisses a modal, `event.input.target`
identifies that overlay. Check for a zero target before handling Escape
as an application shortcut. [`.on_close`](#on_close) handles close requests separately.
Fatal errors end the run. Copy event data before storing it.
Use this hook for display size, media status and resource errors. See
[the palette](../../examples/gui/library.lang) and the
[player model](../../examples/gui_player/model.lang).

### `subscription`

Select the active event source from the model.

`fn subscription<S, M, R>(@app: Application<S, M, R>, source: fn(&S) -> Subscription<M>) -> Application<S, M, R> = .subscription`

**Args**
- `app` — Application to configure.
- `source` — Return a [timer, reader or inactive source](work.md#subscription).

**Returns** — The configured application. The runtime evaluates the source
at startup and after each application update. A hover or local repaint
does not restart the source.

### `subscriptions`

Select several independent event sources from the model.

`fn subscriptions<S, M, R>(@app: Application<S, M, R>, source: fn(&S) -> Array<Subscription<M>>) -> Application<S, M, R> = .subscriptions`

**Args**
- `app` — Application to configure.
- `source` — Return the active [timers and readers](work.md#subscription)
  in declaration order. Each active ID must be unique across both kinds.
  An empty array removes all application subscriptions.

**Returns** — The application with the new source function. Both
subscription selectors replace the previous function. A rebuild can
reorder the descriptions without restarting a retained source.

**Errors** — The runner checks the descriptions before starting or
retiring any reader. See [`RunError`](#runerror).

See [two timers](work.md#example--combine-timers) and the
[window test with two readers and a timer](../../examples/gui/tests/subscription.lang).

### `run`

Serve all windows and release the model on the UI worker.

`fn run<B: platform::Backend + Sync, S, M, R: jobs::Effect<M>>(app: Application<S, M, R>, backend: &B) -> Result<void, RunError> = .run`

**Args**
- `app` — Owned application. The callbacks cross a task boundary.
- `backend` — Borrow a fresh backend on the process entry task. Keep
  the owner alive for the entire run.

**Returns** — `Ok(())` after the UI worker finishes. The worker stops
delivery and requests cancellation before it joins its children.
The platform remains available until the worker releases its resources.

**Errors** — See [`RunError`](#runerror). A job that ignores cancellation
can delay shutdown.

### `run_model`

Serve all windows and transfer the final model to the caller.

`fn run_model<B: platform::Backend + Sync, S, M, R: jobs::Effect<M>>(app: Application<S, M, R>, backend: &B) -> Result<S, RunError> = .run_model`

**Args**
- `app` — Owned application with a model that can cross the task boundary.
- `backend` — Fresh backend borrowed for the duration of the run.

**Returns** — The final model on normal close. Use this method to assert
test outcomes. Use [`.run`](#run) when cleanup needs the live platform.

**Errors** — See [`RunError`](#runerror).

### `RunError`

Report a failed window run.

`enum RunError { Platform, View(BuildError), DuplicateWindow(u64), DuplicateSubscription(i64), InvalidPeriod(i64) }`

- `Platform` — Startup, a window operation, text measurement, submission or the platform loop failed.
- `View(error)` — The view or its interaction regions failed validation.
- `DuplicateWindow(key)` — Two windows supplied the same key or an additional window used zero.
- `DuplicateSubscription(id)` — Two active sources have the same ID.
- `InvalidPeriod(id)` — A manually constructed timer has period zero.

### `BuildError`

Report an invalid view before submitting the frame.

`enum BuildError { DuplicateKey(i64), InvalidTree, Exhausted }`

- `DuplicateKey(key)` — Two siblings or two regions of one control supplied this key.
- `InvalidTree` — A subtree length is zero or exceeds its parent, or a
  [model-selected carousel](builders.md#selected_carousel) has an unkeyed page.
- `Exhausted` — No more nonzero window or widget handles are available.

## Identity and input

Keyed children match by logical parent, key and compatible kind.
Unkeyed children match by parent, sibling position and compatible kind.
A [custom widget](widget.md#mount-and-refresh) also needs the same concrete
state type. A match keeps the state and takes the new props and callbacks.
A replacement receives a new handle. Removing a widget retires its capture
and timer.

The platform acknowledges each submitted frame. Until that acknowledgement,
pointer input uses the previous geometry. The runtime resolves the resulting
handle against the mounted tree before delivery. A press cannot activate a
replacement at the same coordinates. A dismissible popup traps focus and
restores focus to a surviving anchor when it closes.

When a focused row leaves the viewport or a control becomes disabled,
the runtime clears focus. The next Tab starts at the first eligible
control. A carousel transfers focus from its outgoing page to an
eligible control on its incoming page. During a slide, the transfer
waits for the incoming page to reach the viewport.

When an action applies to a selected item, key the action or its
containing view by that item. The [paragraph controls](../../examples/gui_editor/editor.lang)
retire the previous Delete button as soon as the selection changes.
A click on the old frame cannot delete the new selection.

## Verification

Run from the repository root with a [release compiler](../../README.md).

```sh
python3 tools/test-gui.py --native
python3 tools/test-gui.py --qt --native --only qt
python3 tools/test-gui.py --media --native --only media
```

The first command needs no Qt installation. The second uses the offscreen
Qt plugin. The third needs Qt Multimedia and the [media test tools](qt/media/README.md).
Use `--list` to inspect the cases. The timeout is 900 seconds per command.
Interpreting the control gallery includes analysis and all 11 screen captures.
Use `--timeout 1200` on slower machines.
