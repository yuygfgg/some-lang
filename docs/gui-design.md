# Native GUI design for some-lang

**Design record · 2026-12-25 · Implementation notes · 2026-12-26**

The [view library](../packages/view/README.md) runs on macOS and Linux.
Applications describe the UI with ordinary some-lang values. The library
retains interaction state and draws the controls. A platform backend owns
the windows. Both systems run the same application and widget code.

Use [Iced 0.14](https://docs.rs/iced/0.14.0/iced/) as the reference for
application code. Use its message flow, widget composition and separation
of application state from interaction state. Keep the some-lang ownership
rules and the existing main-thread contract.

| Iced | some-lang API | Responsibility |
| --- | --- | --- |
| `Element<'a, Message>` | `View<M>` | Describe a widget tree that can produce messages of type `M`. |
| Widget to element conversion | `.into_view()` | Consume a configured widget and keep its message type. |
| `view` and `update` | Ordinary functions | Borrow the model to build views. Consume a message to change the model. |
| `Element::map` | `.map(from_child)` | Convert a child message at dispatch. |
| `Task<Message>` | `Command<M>` | Describe work for the GUI runtime to start. |
| `Subscription<Message>` | `Subscription<M>` | Describe the event sources the application currently needs. |
| Widget state tree | Mounted nodes | Retain interaction state across builds and route input to live controls. |

Start with [Counter or Swatches](../examples/gui/README.md). The
[GUI core](gui-core.md) describes the interaction and rendering rules.
[Qt](../packages/view/qt/README.md) hosts a native window.
[Headless](../packages/view/headless/README.md) runs the same application
with scripted events. Both backends serve one main window and additional
[keyed windows](../packages/view/README.md#windows) on one event loop.

The examples below use `import view;`. They show excerpts from the linked
programs. The language requires qualified enum cases such as
`layout::Length::Fill` and `layout::Align::Center`. Use `Command<M>` for a
description of work. The built-in `Task<T>` owns a running child.

[Composition](#compose-views) · [State](#state-and-identity) ·
[Work and subscriptions](#messages-and-background-work) ·
[Threads](#threads-and-lifetimes) · [Backend](#platform-boundary) ·
[Verification](#verification) · [Decisions](#implementation-decisions)

## Compose views

The [executable example](../packages/view/tests/picker.lang) shows a file picker
inside a larger application. Import `view` and `/string` for the excerpt
below. The string module provides `.as_bytes()`. The picker defines its
own messages. Each button carries a stable file ID. A named function maps
the selected message to the parent. The parent decides how to open the file.

Configure each widget on its concrete builder. For example, both
`.on_press(msg)` and `.style(primary)` return `Button<M>`. Either can come
first. Call `.into_view()` when an array, slot, generator or return type
requires `View<M>`. A component such as `picker` already returns a view.

```text
gen file_rows(files: &[File]) -> View<PickerMsg> {
    for (file in files) {
        let id = (*file).id;
        yield row([
            text((*file).name.as_bytes()).width(layout::Length::Fill).into_view(),
            button("Open").on_press(PickerMsg::Open(boxed(id))).width(80).height(40).into_view(),
        ]).key(id).width(layout::Length::Fill).into_view();
    }
}

fn picker(files: &[File]) -> View<PickerMsg> {
    if (len(files) == 0) { return text("No files").into_view(); }
    let rows = column(file_rows(files)).width(layout::Length::Fill).into_view();
    scrollable(move rows).width(layout::Length::Fill).height(80).into_view()
}

fn from_picker(msg: PickerMsg) -> Msg { Msg::Picker(move msg) }
```

The parent uses `picker(&(*m).files[..]).map(from_picker)` in a child array.
The test moves a boxed ID through the map. It opens the same file again
after the parent moves the row. Run it from the repository root.

```sh
python3 tools/test-gui.py --only view/tests/picker --native
```

- `row` and `column` accept an `Array<View<M>>` or a finite generator
  that yields `View<M>`. The container
  consumes the children in order during the build. Use a [range request](gui-core.md#long-lists)
  for a large data source.
- `.into_view()` erases the widget type. The compiler checks the
  [widget-specific modifiers](gui-core.md#what-belongs-in-the-core)
  before conversion. The conversion adds no layout node.
- All siblings produce the same message type. A [message map](https://github.com/iced-rs/iced/blob/0.14.0/core/src/element.rs#L189-L200)
  changes `View<A>` to `View<B>` with a function of type `fn(A) -> B`.
  Invoke it only when an event produces an `A`. A map adds no layout box.
  Use a function or closure to construct the parent variant. Import `/iter`
  under an alias if its `.map` selector would also be in scope.
- A slot is an ordinary parameter of type `View<M>`. Move it into the
  parent's child array. A `fragment` groups children for matching while
  leaving their layout to the parent.
- View construction has no side effects. Allocate resources in `boot`,
  submit work from `update` and describe recurring events in `subscription`.
  The basic API works with metaprogramming disabled.

See [generators and iterators](../skills/some-lang/references/05-iteration.md),
[receiver selectors](syntax.md#interfaces-implementations-and-receiver-selectors)
and [editor support](../tools/lsp/README.md#editor-features).

## State and identity

Keep the temporary description, mounted tree and drawing commands separate.

| Data | Owner | Lifetime |
| --- | --- | --- |
| Application model | UI task | Application or document lifetime |
| `View<M>` | UI task | One build and reconciliation pass. A label copies UTF-8 bytes or takes an owned string. |
| Mounted nodes | UI task | Until removal or replacement. Nodes retain interaction state and resolved styles. |
| Child application state | Parent model | As long as the parent keeps it, including while a tab is hidden |
| Active subscriptions | GUI runtime | While the application requests the same source identity |
| Scene | UI task, then backend | Until the backend finishes or replaces the frame after presentation |
| Windows, fonts, images and text layouts | Backend | Window lifetime. The renderer can evict cached resources earlier |

### One update

At startup, build and mount the first description from the initial model.
The mounted tree holds the live controls. Clicking Open in the picker
follows this path.

1. The UI task routes a platform event using the displayed frame and focus.
2. The button transfers the boxed ID in `PickerMsg::Open`. The map wraps it in `Msg::Picker`.
3. `update` takes exclusive access to the model and consumes the message.
4. The runtime submits any returned work and reconciles subscriptions.
5. `view` borrows the updated model and constructs the next description.
6. The reconciler validates sibling keys before changing the mounted tree.
7. The reconciler matches nodes and updates the mounted tree.
8. The UI task releases the temporary description.
9. The UI task [resolves styles](gui-core.md#styles-and-themes) along the logical tree.
10. Layout measures and places the controls.
11. The UI task prepares hit regions and accessibility bounds.
12. The UI task submits the scene and its matching input and accessibility snapshots.

The mounted tree must own everything it keeps across updates. Text
builders copy borrowed text during the build. Reconciliation moves owned
values into nodes. Never save a reference into the model in a persistent
handler.

### Local updates

An application can put the same view at the window root or in a row.
The parent model owns data that must survive removal of a widget.
For example, keep documents and edit history in the workspace. Include
the document ID in editor messages. Apply a background result to that
document even if the user has switched tabs.

Follow Iced's [widget tree](https://github.com/iced-rs/iced/blob/0.14.0/core/src/widget/tree.rs#L50-L78)
for interaction state. A widget can update its own hover, focus, scroll
offset or animation progress and request the necessary passes. A
[carousel](gui-core.md#interactive-carousel) can advance without an
application message. Use [`selected_carousel`](../packages/view/builders.md#selected_carousel)
when the model owns the selected page key. The timer and swipe gestures
then send requests to the model. A page can keep its own data, such as a
bookmark, under the same key.

A parent build refreshes widget inputs. Reuse compatible mounted state.
Do not run a second application loop for a child. After an application
update, start with a full view build. Widget events that change only
interaction state can skip that build. A local size change can still
require ancestor layout. A local repaint can still require [window
composition](gui-core.md#rendering-and-compositing).

### Matching rules

Match children within the same logical parent. An explicit key takes
precedence over position. Reuse requires a compatible node kind. Reject
duplicate sibling keys and leave the previous tree intact.

For example, reordering rows `[7, 9]` to `[9, 7]` keeps focus on item 9.
Changing row 9 into an incompatible control discards its old state. Use
stable keys for reorderable lists and conditional stateful siblings.
Unkeyed children use position and kind. Source locations and function names
do not define identity.

A fragment provides a logical parent for matching. Layout visits its
children in place. A column applies its spacing directly between rows
across a fragment boundary.

The [reconciler](../packages/view/core/tree.lang) assigns a positive,
monotonically increasing `u64` handle to each new node. Zero denotes no
target. A key identifies a sibling across builds. A handle identifies one
mounted instance. A removed instance never lends its handle to a new node.
For a custom control the new widget must accept the previous
`Instance<S>`. The state type `S` determines the props and event types.
Changing the state type at the same key retires the old handle.

The [surface](../packages/view/core/surface.lang) validates the whole match before
moving state. It cancels a removed capture while the old widget still has
its props and bounds. Removed timers disappear with their nodes. Input that
names a retired handle cannot activate a replacement.

### Document editing

Use [`text_input`](../packages/view/builders.md#text_input) for a single
line. It sends a proposed value to the application. Use
[`text_editor`](../packages/view/builders.md#text_editor) for a document.
The model owns a [buffer](../packages/view/document.md#buffer-struct).
Its ID identifies the document on a mounted control. Changing the ID
retires the previous control. A view holds a handle to the same document.
The UI task releases its claim before delivering an edit notification.

An editor measures the visible paragraphs and the caret paragraph. A
height index maps the scroll offset to the first visible paragraph.
Soft breaks preserve byte offsets. A temporary layout replaces the
selected range during input method composition. The committed selection
stays available to accessibility clients. A frame can send one replacement
relative to the last displayed document. The backend reconstructs the
committed value before it publishes the new frame.

[Margins](../examples/gui_editor/README.md) keeps file I/O in background
jobs. A save gets an owned snapshot. The application marks that version
as saved only after the file replacement succeeds. A close request can
show a [dialog](../packages/view/builders.md#dialog) and leave the event
loop running.

### Messages and background work

An [Iced button](https://github.com/iced-rs/iced/blob/0.14.0/widget/src/button.rs#L86-L99)
can clone its bound message. The some-lang binding owns one `M`. Move it
on activation and renew the binding before accepting another activation,
even if the model did not change. This supports move-only messages. A
text input calls a function or closure with each new value. The
[paragraph editor](../examples/gui_editor/editor.lang) captures the
paragraph ID so that a delayed edit cannot change another paragraph.
Long-lived bindings must own their inputs.

A synchronous update returns `void`. An update that starts work returns a
[`Command<M>`](../packages/view/work.md#command). The UI task starts the
job after the update releases the model. The worker maps the owned result
to a message. Include a request ID when overlapping requests can complete
out of order. Use a message variant for each error the application handles.

The [worker test](../examples/gui/tests/jobs.lang) starts a job from a
button. The [subscription test](../examples/gui/tests/subscription.lang)
keeps two independent readers and a timer across builds. Both tests use
a real window.

```text
fn events(n: &i64) -> Subscription<i64> {
    if (*n >= 3) { return no_subscription(); }
    watch(7, |cancel| with (seq = 0) {
        if (wait_cancelled(cancel, 10)) { return Option::None; }
        seq += 1;
        Option::Some(seq)
    })
}
```

- The [runner](../packages/view/core/application.lang) calls the subscription
  function at startup and after updates. Use `.subscription(f)` for one source.
  Use [`.subscriptions(f)`](../packages/view/README.md#subscriptions) for
  an array. Each active source has a unique ID. Widget timers are independent.
- [`every`](../packages/view/work.md#every) keeps its deadline while the ID
  and period stay the same. A late tick skips missed intervals.
- [`watch`](../packages/view/work.md#watch) retains a reader by ID. A reader
  can have one unconsumed message. A replacement signals cancellation and
  rejects late results from the retired generation. Change the ID to restart
  a completed reader.
- The UI task owns a `TaskGroup`. It enrolls jobs with `spawn_in`. On exit,
  it closes the inbox, signals cancellation and joins the group. Each
  blocking job must observe cancellation or finish on its own. A
  [task scope](../std/task/README.md#scope) inside `update` would make the
  UI wait for that work.

## Threads and lifetimes

### Runtime contract

The [native scheduler](../src/native/scheduler.c) runs the root task on
the process entry thread. The root resumes there after a timer, I/O wait,
`join` or group wait. The entry thread never steals child work. Both
`spawn` and `spawn_in` send work to the pool. Children retain the existing
work-stealing and [FFI affinity rules](syntax.md#c-bindings).

With `some-lang run`, the Rust interpreter interleaves tasks. The
[C host](../src/runtime/host/host.c) reserves its main thread for ordinary
foreign calls from the root. A separate reader handles the protocol while
that thread runs a blocking library call.

[`SOME_WORKERS=1`](cli.md#environment-variables) still permits a child to
make progress while the root runs a native event loop. The count excludes
the main thread. Applications use a regular `fn main() -> void`. They need
no host entry override, GUI manifest flag, `Executor` or `spawn_on` API.

### GUI execution model

```text
Process main thread                  Worker pool
Root task                            One UI task
  Native event loop  -- events -->     Dispatch and update
  Window services                      Build, reconcile and resolve styles
  Paint and present  <-- scene ---     Layout, prepare and record commands
                                         ^
                                         | typed results
                                       Background tasks
```

The root starts the UI task before entering the native loop. The root
opens the window. The UI task waits for readiness before calling `boot`. It
serializes access to the model and mounted tree and parks between events.
The root stays inside the platform loop until shutdown.
Construct thread-bound objects on the thread that uses and destroys them.
Values that cross a task boundary follow the usual
[transfer rules](../skills/some-lang/references/10-tasks.md#passing-data-between-tasks).
A model with thread-restricted state may need construction inside the UI task.

The UI task schedules [local work](gui-core.md#scheduling-updates) for all
mounted components. A timer targets one component. A display refresh can
advance several animations. Coalesce requests for the same window. An
idle component needs no thread, event loop or periodic wakeup of its own.

### Delivery and shutdown

Keep platform events, application messages and backend commands distinct.
For example, the backend reports a pointer release with window coordinates.
The UI task performs hit testing. The picker maps its message to
`Msg::Picker(PickerMsg::Open(boxed(9)))`. The backend receives drawing commands
for the next frame. Only the application interprets the file ID.

- **Platform to UI.** Queue owned events. Check the queue and register a
  waiter under the same lock to avoid a lost wake. Wake the UI task with
  a [one-shot event](../std/wait/README.md#event-lifetime). Drain pending
  input before arming another wait. The queue holds the data and ordering.
- **UI to platform.** Batch drawing commands. Post a notification to wake
  the native loop. Keep ordered operations such as window destruction
  separate from replaceable frames.
- **Synchronous queries.** Keep a current snapshot of focus, caret bounds,
  selection and surrounding text on the platform side. Supply accessibility
  data from a semantic snapshot. The main thread must be able to answer
  system queries without waiting for the UI task to call back into it.
- **FFI lifetime.** C++ must copy borrowed data it needs after a call returns.
  A synchronous [callback](../skills/some-lang/references/11-ffi.md#113-calling-a-closure-from-c)
  cannot park or escape the call. For asynchronous notification, retain
  the [event handle](../std/wait/README.md#with_event_handle) before the
  call returns. Release it after signalling or on failure.
- **Shutdown.** Stop accepting work. Wake pending waiters and request
  cancellation. Keep the platform loop available until no child needs a
  platform reply. Exit the loop, finish outstanding joins and release
  thread-bound resources on their owning thread. Startup failure must also
  wake any task waiting for readiness.

## Platform boundary

An application declares one local dependency on [`view`](../packages/view/README.md#dependency-and-imports).
The [root manifest](../packages/view/some.toml) exports the core, controls
and scripted backend. It also registers the platform protocol and the
three Qt components. Each native component owns its CMake target. The
entry's imports determine which targets the compiler builds.

| Module | Uses | Responsibility |
| --- | --- | --- |
| [`view/platform`](../packages/view/platform/README.md) | None | Event and scene records, text requests, backend interface |
| [`view`](../packages/view/README.md) | `view/platform` | Builders, message mapping, task ownership, state, carousel, layout, styles, input and semantics |
| [`view/effects`](../packages/view/effects.md) | `view/platform` | Kernel sampling, mask grids and effect recording |
| [`view/controls`](../packages/view/controls/README.md) | `view`, `view/platform` | [Forms, data views, layouts, feedback and media controls](../packages/view/controls/README.md) |
| [`view/headless`](../packages/view/headless/README.md) | `view/platform` | Scripted events, clock, approximate text metrics and scene inspection |
| [`view/qt`](../packages/view/qt/README.md) | `view/platform` | Qt window services, text, editing, input, accessibility and CPU rendering |
| [`view/qt/dialogs`](../packages/view/qt/dialogs/README.md) | `view/qt`, `view/platform` | Native file and directory choosers |
| [`view/qt/media`](../packages/view/qt/media/README.md) | `view/qt`, `view/platform` | Optional playback session, Qt Multimedia adapter and video frames |

Keep the [platform protocol](../packages/view/platform/some.toml) independent
of the core. Qt implements this protocol without importing the application
runtime. Controls use the public widget interface. The core does not
import the controls or a backend.

Keep Qt types, native pointers and platform key codes behind the backend
boundary. Use opaque resource IDs in scenes. Use the existing
[CMake shim support](../skills/some-lang/references/11-ffi.md#116-configuring-a-shim-in-a-project)
and the [C ABI](syntax.md#c-bindings). The compiler and standard library
remain independent of the selected backend.

Use [C structs and typed borrows](syntax.md#c-structs-and-typed-borrows)
for shared geometry and drawing commands. Define each record once in
some-lang. The C++ shim uses the generated typedefs from `some_lang_ffi.h`.
A batch such as `&[Draw]` supplies a pointer and a command count.
The shim converts the records to Qt values. A queued frame must own
the data it needs after the call.

### Qt desktop backend

Qt 6 Core and Gui provide window integration, input and text layout through
one [cross-platform API](https://doc.qt.io/qt-6/qtgui-index.html). This
keeps widget behavior in some-lang and avoids separate font and input
stacks for each desktop. Use public APIs and let Qt select its
[platform plugin](https://doc.qt.io/qt-6/qpa.html). macOS uses Cocoa.
Linux uses Wayland or XCB. Keep platform-specific fixes
inside the backend. Share its source and CMake targets across both systems.

| Service | Qt implementation |
| --- | --- |
| Application, windows and wakeups | `QGuiApplication`, `QWindow` and queued `QMetaObject::invokeMethod` calls |
| CPU drawing and presentation | `QPainter` on an independent `QImage`, followed by a copy to [`QBackingStore`](https://doc.qt.io/qt-6/qbackingstore.html) and a flush |
| Images and paths | `QImage`, `QPainterPath` and `QSvgRenderer` for [static SVG](../packages/view/qt/README.md#static-svg) |
| Fonts and shaping | `QFontDatabase`, `QFont` and [`QTextLayout`](https://doc.qt.io/qt-6/qtextlayout.html) |
| System appearance | [`QPalette`](https://doc.qt.io/qt-6/qpalette.html) and `QEvent::ApplicationPaletteChange` |
| Text input | `QInputMethod` and [`QInputMethodEvent`](https://doc.qt.io/qt-6/qinputmethodevent.html) |
| Clipboard and accessibility | `QClipboard`, the macOS Edit menu and [`QAccessibleInterface`](https://doc.qt.io/qt-6/qaccessibleinterface.html) |

A run starts with one main window. Each additional window shares the
application model and owns a separate mounted tree. The UI task routes
events by a native lifetime handle and gives the application the declared
window key. Closing an additional window leaves the main window active.
An accepted main window close ends the run. See [Scoreboard](../examples/gui/score.lang)
and the [window manager](../packages/view/core/desktop.lang).

Desktop applications use Qt Core, Gui and Svg. They need neither Qt Widgets
nor QML. Qt's offscreen plugin exercises the window and raster paths
without a desktop window.

Qt compares the window background with the window text in the current
palette. It reports a dark appearance when the background is darker.
The UI task selects a built-in theme on startup and on palette changes.
An application can override the theme or set `.reduced_motion(true)`.
Cocoa also reports the system Reduce Motion setting at startup and when it changes.

### Optional media adapter

The [player](gui-core.md#media-as-a-component) imports `view/qt/media`
to select the Qt Multimedia target. The [timeline](../packages/view/controls/timeline.md)
uses the public widget interface and can also run in a scripted test.
The media adapter owns playback commands, codecs and device selection.

The session owner controls playback across view builds. The Qt adapter
owns [`QMediaPlayer`](https://doc.qt.io/qt-6/qmediaplayer.html), `QAudioOutput`
and [`QVideoSink`](https://doc.qt.io/qt-6/qvideosink.html) on the platform
thread. The UI task sends ordered commands. Opening a source completes
asynchronously. Tag notifications with the source binding that produced
them. Reject late notifications after a source change. Coalesce position
updates within a binding. Preserve errors and end events in order.

The application owns a [session](../packages/view/qt/media/README.md#session).
Removing one video view keeps the session available to other views. It
can continue to play audio. Closing or dropping the session releases the
stream. An accepted source change assigns a new ID. Filter notifications
with `media::notice` before updating the model.

### Layout, scenes and text

Pass constraints down the tree and return measured sizes to the parent.
Start with rows, columns, gaps, padding, alignment and size constraints.
Stacks and scroll views share this layout. Rows support first-line
baseline alignment. A [custom rule](../packages/view/custom_layout.md)
can arrange child views. The palette computes its own keyed tile regions.
Use logical units throughout layout and hit testing. Convert to device
pixels at the backend boundary.

A scene contains operations such as filling a rectangle, drawing a text
layout, pushing a clip and restoring a transform. The backend executes
these operations. After an idle interval, the window can paint a submitted
scene as soon as the GUI thread receives it. During continuous updates,
[`QWindow::requestUpdate`](https://doc.qt.io/qt-6/qwindow.html#requestUpdate)
paces subsequent frames and animations. A refresh with no pending work
ends the sequence. An idle window needs no periodic frame loop.

Use the same text layout for measurement, painting, hit testing and caret
placement. Cache results and batch misses to avoid a round trip to the
main thread for every label. Keep UTF-8 byte offsets in the core. Convert
[Qt UTF-16 positions](https://doc.qt.io/qt-6/qstring.html) in the backend.
Honor valid cursor boundaries. Keep input method preedit text separate
from committed edits. Report the caret rectangle for candidate placement.

## Prototype results

These observations predate the integrated packages. See
[verification](#verification) for the current tests.

- The separate Rust `view-rs` prototype tested composition, slots, control
  flow, duplicate keys, reorder and layout-transparent fragments with a
  mock runtime.
- A temporary file picker combined `row`, a generator, `on_press` and a
  named message conversion. It opened the same item twice by renewing
  the binding between activations.
- The [mapped view test](../tests/fixtures/generator_callables/mapped_views.lang)
  returns `View<B>` from `View<A>.map(f)`. A generator applies two maps
  to each button. Mounting separates widget storage from event bindings.
  An indexed click transfers a boxed ID through both conversions once.
  A second dispatch before renewal produces no message.
- The [headless widget example](gui-core.md#owned-widget-dispatch) combines
  a label and buttons in one array. The compiler tests cover [boxed
  interfaces](../tests/interface_dynamic.rs) and [callback dispatch through
  a generic slice](../tests/callable_families.rs).
- Temporary some-lang programs exercised recursive `View<M>` values,
  borrowed labels, generic slots, generators and modifiers in the Rust
  interpreter and native builds. The [selector tests](../tests/interface_expression_inference.rs)
  cover inference through a modifier. The [array tests](../tests/array_analysis.rs)
  require a borrow conflict when a nested description still uses the data.
- A macOS arm64 experiment used Qt 6.11.2 and a regular some-lang entry.
  Both `run` and `build` ran the event loop on the main thread. One worker
  received a readiness signal and requested shutdown. The
  [thread placement tests](../tests/task_affinity.rs) cover the general
  runtime contract without Qt.
- These experiments did not validate a complete widget library, Linux
  integration, real input method sessions or screen reader behavior.
  The temporary programs are outside this repository.

## Verification

Build the compiler first. Run the commands from the repository root.
The [test runner](../tools/test-gui.py) reads each project manifest.
The default mode uses the interpreter. `--native` adds both `-O0` and `-O2`.

```sh
cargo build --locked --release --bin some-lang
python3 tools/test-gui.py --native
python3 tools/test-gui.py --qt --native --only qt
python3 tools/test-gui.py --media --native --only media
```

The first suite needs no display server. The Qt suite uses a private
offscreen platform. The media suite needs a desktop, FFmpeg and a
[playback plugin](../packages/view/qt/media/README.md).

| Behavior | Reproduction |
| --- | --- |
| Shared state, independent focus, retired windows and close confirmation | [Headless windows](../packages/view/tests/windows.lang), [Qt windows](../examples/gui/tests/windows.lang) |
| Browse controls, select dates and colors, and resize panes | [Control gallery](../examples/gui/README.md#explore-the-control-gallery), [window test](../examples/gui/tests/controls.lang) |
| Select options and adjust a value with the pointer or keyboard | [Reading Room](../examples/gui/README.md#try-the-form-controls), [form tests](../packages/view/tests/forms.lang) |
| Reveal keyboard focus and route scrolling on both axes | [Focus](../packages/view/tests/focus.lang), [nested scroll views](../packages/view/tests/scroll_axes.lang) |
| Model ownership, key reuse, reorder and duplicate rejection | [Picker](../packages/view/tests/picker.lang), [tree](../packages/view/tests/tree.lang) |
| Independent deadlines, page removal and stale presses | [Carousels](../packages/view/tests/carousel.lang), [model selection](../packages/view/tests/selected_carousel.lang), [frames](../packages/view/tests/frame.lang), [input](../packages/view/tests/input.lang) |
| Popup focus, clipping and theme changes | [Popover](../packages/view/tests/popover.lang), [Swatches](../examples/gui/tests/showcase.lang) |
| Typed state, props and events across rebuilds | [Widget state and event tests](../packages/view/tests/widget.lang) |
| Custom layout, local resizing and keyed activation | [Containers](../packages/view/tests/custom_layout.lang), [regions](../packages/view/tests/regions.lang) |
| Baseline alignment, grid sizing, inherited spacing and motion | [First lines](../packages/view/tests/baseline.lang), [grid](../packages/view/tests/grid.lang), [themes](../packages/view/tests/appearance.lang) |
| Curves, transformed clips and filtered layers | [Path encoding](../packages/view/platform/tests/vector.lang), [raster checks](../packages/view/qt/renderer_tests/pixels.cpp) |
| Dragging a timeline in a carousel | [Gesture ownership](../packages/view/tests/gestures.lang) |
| Single-line composition, selection, clipboard and semantic actions | [Editor](../packages/view/tests/editor.lang), [platform tests](../packages/view/qt/tests/README.md) |
| Scroll to row 80000 without constructing previous rows | [Archive](../examples/gui_lists/README.md), [range tests](../packages/view/controls/tests/virtual_list.lang) |
| Select across hard breaks, reflow, edit and undo | [Viewport tests](../packages/view/tests/page.lang), [Qt editor](../examples/gui/tests/multiline.lang) |
| Drop, find, save and cancel a close | [Notebook test](../examples/gui_editor/tests/notebook.lang), [file conflict](../examples/gui_editor/tests/files.lang) |
| Edit, reorder, undo and scroll through 10,000 paragraphs in the outline | [Margins](../examples/gui_editor/README.md#test), [scroll probe](../examples/gui_editor/README.md#measure-continuous-scrolling) |
| Message type errors, illegal selectors, consumed captures and escaping borrows | [Compiler tests](../tests/gui_language.rs) |
| Completion, hover, signatures and navigation with transformations disabled | [Language server tests](../tools/lsp/src/tests/view.rs) |

The [window test report](../packages/view/qt/tests/README.md#linux-results-on-2026-12-26)
identifies the parts that ran in the Wayland and X11 guests. The Linux
runs used a compiler on macOS. The Qt tests inject events and query Qt
interfaces. Separate [X11 desktop checks](../packages/view/qt/tests/README.md#desktop-clients)
use an external AT-SPI client, the IBus candidate panel and the Orca
screen reader with the unmodified examples.

### Language checks

The application examples use the ordinary compiler. The following tests
separate language behavior from the window and drawing libraries.

| Construct | Check |
| --- | --- |
| Builder modifiers before and after a callback | [Type inference](../tests/interface_expression_inference.rs) uses both the receiver and the expected result to infer the callback type. Argument evaluation keeps source order. |
| A generator that borrows the model | [Generator fixtures](../tests/fixtures/generator_callables/README.md) exercise returned labels, optional groups and message maps. |
| Dispatch through an indexed widget | [Dynamic interfaces](../tests/interface_dynamic.rs) cover owned boxes and repeated reborrows of a mutable receiver. |
| One owned message through a chain of maps | [View maps](../packages/view/tests/maps.lang) send two boxed IDs through 32 conversions each. Neither action can send its ID twice. |
| A stored handler that captures a record | [Closure tests](../tests/analysis_closure_shapes.rs) check array mutation, consumption, repair and the lifetimes of exclusive loans. |
| An index into rows borrowed from a slice | [Nested arrays](../tests/native_nested_arrays.rs) check field initialization and the lender of a returned reference. |
| Cleanup of a captured event | [Destructor checks](../tests/destructor_analysis.rs) separate an owned event from another capture that borrows a log. |

Keep the [analysis limits](../src/analysis/limits.rs) separate from the
[interpreter instruction budget](cli.md). A finite test depth describes
that test only. The checker also accounts for the number of possible
callees, the structure of each capture and the facts that must survive
a call. Raising the interpreter budget cannot fix an incomplete analysis.

## Implementation decisions

- [Builders](../packages/view/builders.md) flatten child descriptions in
  preorder. A subtree length defines each range. Common layout and style
  data live inline. Widget state, painters and typed message bindings have
  separate owners.
- [`application`](../packages/view/README.md#application) takes three functions.
  Call `.run(&backend)` to drop the model on the UI task. Call
  `.run_model(&backend)` to transfer the final model to the caller.
- The [platform protocol](../packages/view/platform/README.md) uses typed
  C records, a UTF-8 byte pool and a separate array of numeric effect
  samples. Qt accepts one in-flight frame per window. The
  window reports presentation after a backing store flush. This event
  commits matching geometry for input. It does not measure display latency.
- The [event queue](../packages/view/qt/README.md#event-loop) coalesces
  adjacent replaceable events. Wheel updates must agree on the displayed
  frame, position, modifiers, phase and direction of both axes. The queue
  adds the deltas. A reversal, click or frame boundary ends the group.
  Ordered events retain FIFO order. The Qt
  limit is 4096 entries and 8 MiB of input text. An overflow reports an
  error to the application.
- The UI task batches text measurements. The Qt renderer owns reusable
  text layouts and image data. It executes the scene on the CPU.
- A [focus request](../packages/view/builders.md#request_focus) takes effect
  after presentation. Each window keeps its own keyboard queue during a
  focus change. A closing window discards that queue. Pointer events use
  the geometry under the pointer in the displayed frame.

## Open decisions

Use the [CPU measurements](gui-core.md#cpu-drawing-measurements) as a
baseline for any GPU backend. Physical input and display latency still
depend on the target device. The X11 input method and screen reader results
apply to the tested desktop. They do not establish the same behavior on
Wayland or macOS.
