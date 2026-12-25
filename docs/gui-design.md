# Native GUI design for some-lang

**Design record · 2026-12-25**

Build a native desktop GUI library for macOS and Linux. Applications describe
the UI with ordinary some-lang values. The library retains interaction state
and draws the controls. A platform backend owns the windows. The same
application and widget code should run on both systems without a web view.

Use [Iced 0.14](https://docs.rs/iced/0.14.0/iced/) as the reference for
application code. Use its message flow, widget composition and separation
of application state from interaction state. Keep the some-lang ownership
rules and the existing main-thread contract.

| Iced | some-lang proposal | Responsibility |
| --- | --- | --- |
| `Element<'a, Message>` | `View<M>` | Describe a widget tree that can produce messages of type `M`. |
| Widget to element conversion | `.into_view()` | Consume a configured widget and keep its message type. |
| `view` and `update` | Ordinary functions | Borrow the model to build views. Consume a message to change the model. |
| `Element::map` | `.map(from_child)` | Convert a child message at dispatch. |
| `Task<Message>` | `gui::Task<M>` | Describe work for the GUI runtime to start. |
| `Subscription<Message>` | `gui::Subscription<M>` | Describe the event sources the application currently needs. |
| Widget state tree | Mounted nodes | Retain interaction state across builds and route input to live controls. |

The GUI packages do not exist yet. The examples in this document sketch
the API. The [prototype results](#prototype-results) describe separate
experiments.
The [GUI core proposal](gui-core.md) applies the design to a toolbar,
a carousel and a player. The first backend uses Qt 6 Core and Gui through
a C++ shim. Tests can run against a pure some-lang backend.

[Composition](#compose-views) · [State](#state-and-identity) ·
[Work and subscriptions](#messages-and-background-work) ·
[Threads](#threads-and-lifetimes) · [Backend](#platform-boundary) ·
[Implementation order](#implementation-order) · [Open decisions](#open-decisions)

## Compose views

The example shows a file picker inside a larger application. The picker
defines its own messages. Each button carries a stable file ID. A named
function maps the selected message to the parent. The parent decides
how to open the file.

Configure each widget on its concrete builder. For example, both
`.on_press(msg)` and `.style(primary)` return `Button<M>`. Either can come
first. Call `.into_view()` when an array, slot, generator or return type
requires `View<M>`. A component such as `picker` already returns a view.

```text
import /string;

struct File { id: i64; name: String; }
struct Model { files: Array<File>; opened: Option<i64>; }
enum PickerMsg { Open(i64) }
enum Msg { Picker(PickerMsg), Close }

fn boot() -> Model {
    Model { files: initial_files(), opened: Option::None }
}

gen file_rows(files: &[File]) -> View<PickerMsg> {
    for (file in files) {
        let id = (*file).id;
        yield row([
            text((*file).name.as_bytes()).width(Fill).into_view(),
            button("Open").on_press(PickerMsg::Open(id)).into_view(),
        ]).spacing(8).key(id).into_view();
    }
}

fn picker(files: &[File]) -> View<PickerMsg> {
    if (len(files) == 0) { return text("No files").into_view(); }
    let rows = column(file_rows(files)).spacing(6).into_view();
    scrollable(move rows).into_view()
}

fn from_picker(msg: PickerMsg) -> Msg { Msg::Picker(move msg) }

fn view(m: &Model) -> View<Msg> {
    column([
        picker(&(*m).files[..]).map(from_picker),
        button("Close file").on_press(Msg::Close).into_view(),
    ]).spacing(12).padding(16).into_view()
}

fn update(m: &mut Model, msg: Msg) -> void {
    match (move msg) {
        Msg::Picker(PickerMsg::Open(id)) => { (*m).opened = Option::Some(id); },
        Msg::Close => { (*m).opened = Option::None; },
    }
}

fn main() -> void {
    gui::application(boot, update, view).run();
}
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
  Use a named function to construct the parent variant. Import `/iter`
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
| `View<M>` | UI task | One build and reconciliation pass. Text can borrow model storage or own a temporary string. |
| Mounted nodes | UI task | Until removal or replacement. Nodes retain interaction state, style declarations and resolved values. |
| Child application state | Parent model | As long as the parent keeps it, including while a tab is hidden |
| Active subscriptions | GUI runtime | While the application requests the same source identity |
| Scene | UI task, then backend | Until the backend consumes or replaces the submitted frame |
| Windows, fonts, images and text layouts | Backend | Until the last dependent command or frame releases the resource |

### One update

At startup, build and mount the first description from the initial model.
The mounted tree holds the live controls. Clicking Open in the picker
follows this path.

1. The UI task routes a platform event using the displayed frame and focus.
2. The button produces `PickerMsg::Open(id)`. The map wraps it in `Msg::Picker`.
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

The mounted tree must own everything it keeps across updates. During
reconciliation, move owned values into nodes and copy borrowed text when
it changes. Never save a reference into the model in a persistent handler.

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
application message. If the application needs to save the current page,
let the model supply the selected key and receive changes as messages.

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

A candidate implementation uses a node pool with index and generation
pairs. An application key identifies a sibling across builds. A pool handle
identifies one live instance and lets the runtime reject stale references.
On removal, cancel pointer capture and widget timers. Release widget
subscriptions. Reject late deliveries to the retired handle, even if
another widget now has the same key.

### Messages and background work

An [Iced button](https://github.com/iced-rs/iced/blob/0.14.0/widget/src/button.rs#L86-L99)
can clone its bound message. The some-lang binding owns one `M`. Move it
on activation and renew the binding before accepting another activation,
even if the model did not change. This supports move-only messages. A
text input instead calls a named function with the new value to create
a fresh message. Long-lived bindings must own their inputs.

For an update that starts work, return a [task description](https://docs.rs/iced/0.14.0/iced/struct.Task.html).
An update returning `void` requests no work. This separate example
refreshes a file list and listens for changes while the list is visible.

```text
fn update(m: &mut Model, msg: Msg) -> gui::Task<Msg> {
    match (move msg) {
        Msg::Refresh => gui::perform(load_files, files_loaded),
        Msg::Loaded(files) => {
            (*m).files = move files;
            gui::none()
        },
    }
}

fn subscription(m: &Model) -> gui::Subscription<Msg> {
    if ((*m).watching) { return watch_directory((*m).directory_id); }
    gui::no_subscription()
}

fn main() -> void {
    gui::application(boot, update, view).subscription(subscription).run();
}
```

- **One request.** The runtime starts `load_files` after `update` releases
  the model. Map its owned result to a message with `files_loaded`.
  Include an error variant for fallible operations. For overlapping
  searches, include the request ID in the result and reject stale results.
- **Continuous input.** Evaluate [subscriptions](https://docs.rs/iced/0.14.0/iced/struct.Subscription.html)
  at startup and after updates. Retain unchanged sources. Start new ones.
  Cancel removed sources and reject their late events. Include the directory
  ID in a watcher's identity. A rebuild alone must not restart the watcher.
- **Task ownership.** A `gui::Task<M>` describes work. The [runtime task
  handle](semantics.md#611-task-operations) for a spawned child must stay
  within its spawning activation until joined. The UI loop can own a
  `TaskGroup` and enroll jobs with `spawn_in`. Deliver results through the
  message queue. Request cancellation before joining the group at shutdown.
  A [task scope](../std/task/README.md#scope) waits for its children.
  Waiting inside `update` would prevent the UI task from handling input.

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

### Proposed GUI execution model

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

The root starts the UI task before entering the native loop. The UI task
waits for platform readiness before requesting its first window. It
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
`Msg::Picker(PickerMsg::Open(9))`. The backend receives drawing commands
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

The package names are provisional. Keep dependencies one-way. The
application can select controls and media support independently.

```text
Application
    +-- view-controls --+
    +-- view-media -----+
    +-------------------+--> view ----+
    +-- view-qt ----------------------+--> view-platform
    +-- view-headless ----------------+
```

The application selects one backend. Tests can select the pure some-lang
headless backend without loading Qt. Qt's offscreen plugin exercises the
real Qt backend and has separate integration tests in the plan.

| Package | Responsibility |
| --- | --- |
| `view` | View construction, message mapping, tasks, subscriptions, widget state, layout, styles and accessibility |
| `view-controls` | Reusable controls, default themes and component styles. A carousel can host arbitrary views. |
| `view-media` | Optional playback sessions, player controls and video content. A separate adapter connects the media engine. |
| `view-platform` | Shared IDs, logical geometry, system appearance, input events, window commands, text requests and drawing operations |
| `view-qt` | some-lang bindings and a C++ shim for Qt window services, text, input and presentation |
| `view-headless` | Deterministic input, clock and text metrics for tests. Capture the tree, geometry and scene without a display server. |

Keep Qt types, native pointers and platform key codes behind the backend
boundary. Use opaque resource IDs in scenes. Use the existing
[CMake shim support](../skills/some-lang/references/11-ffi.md#116-configuring-a-shim-in-a-project)
and the [C ABI](syntax.md#c-bindings). The compiler and standard library
remain independent of the selected backend.

Use [C structs and typed borrows](syntax.md#c-structs-and-typed-borrows)
for shared geometry and drawing commands. Define each record once in
some-lang. The C++ shim uses the generated typedefs from `some_lang_ffi.h`.
A batch such as `&[DrawRect]` supplies a pointer and a rectangle count.
The shim converts each rectangle to Qt values. A queued frame must own
the data it needs after the call.

### First backend

Qt 6 Core and Gui provide window integration, input and text layout through
one [cross-platform API](https://doc.qt.io/qt-6/qtgui-index.html). This
keeps widget behavior in some-lang and avoids separate font and input
stacks for each desktop. Use public APIs and let Qt select its
[platform plugin](https://doc.qt.io/qt-6/qpa.html). macOS uses Cocoa.
Linux needs separate Wayland and X11 tests. Keep platform-specific fixes
inside the backend. Share its source and CMake targets across both systems.

| Service | Initial implementation |
| --- | --- |
| Application, windows and wakeups | `QGuiApplication`, `QWindow` and [`QCoreApplication::postEvent`](https://doc.qt.io/qt-6/qcoreapplication.html#postEvent) |
| CPU drawing and presentation | `QPainter` on [`QBackingStore`](https://doc.qt.io/qt-6/qbackingstore.html) |
| Images and paths | `QImage` and `QPainterPath` |
| Fonts and shaping | `QFontDatabase`, `QFont` and [`QTextLayout`](https://doc.qt.io/qt-6/qtextlayout.html) |
| System appearance | [`QStyleHints`](https://doc.qt.io/qt-6/qstylehints.html#colorScheme-prop) and [`QPalette`](https://doc.qt.io/qt-6/qpalette.html) |
| Text input | `QInputMethod` and [`QInputMethodEvent`](https://doc.qt.io/qt-6/qinputmethodevent.html) |
| Clipboard and accessibility | `QClipboard` and [`QAccessibleInterface`](https://doc.qt.io/qt-6/qaccessibleinterface.html) |

One top-level window can display many some-lang controls. The first backend
needs neither Qt Widgets nor QML. SDL3 with Skia and AccessKit remains an
alternative if Qt deployment or rendering costs justify another backend.

Report system preferences and colors as owned values. Read the effective
palette on a palette change event. The color scheme signal can arrive
while the old palette is still active. Each window can follow the system
or supply its own theme. The UI task applies the theme to some-lang nodes.

### Optional media adapter

Build the first [player](gui-core.md#media-as-a-component) with a separate
Qt Multimedia target. A controls-only application can still use Qt Core
and Gui alone. Keep playback commands, codecs and device selection in
the media packages. A carousel, chart or editor uses the same local
update mechanism without loading a media engine.

The session owner controls playback across view builds. The Qt adapter
owns [`QMediaPlayer`](https://doc.qt.io/qt-6/qmediaplayer.html), `QAudioOutput`
and [`QVideoSink`](https://doc.qt.io/qt-6/qvideosink.html) on the platform
thread. The UI task sends ordered commands. Opening a source completes
asynchronously. Tag notifications with the source binding that produced
them. Reject late notifications after a source change. Coalesce position
updates within a binding. Preserve errors and end events in order.

Removing a video view releases its subscription to the stream. Other
views can still display that stream. A session owned by the application
can continue playing audio. A component that owns its session closes it
on removal. Keep native audio callbacks in the adapter and use the existing
[delivery rules](#delivery-and-shutdown) for UI notifications.

### Layout, scenes and text

Pass constraints down the tree and return measured sizes to the parent.
Start with rows, columns, gaps, padding, alignment and size constraints.
Add stacking, grids, scrolling and baseline alignment as controls need them.
Use logical units throughout layout and hit testing. Convert to device
pixels at the backend boundary.

A scene contains operations such as filling a rectangle, drawing a text
layout, pushing a clip and restoring a transform. The backend executes
these operations. Schedule an update on invalidation or animation with
[`QWindow::requestUpdate`](https://doc.qt.io/qt-6/qwindow.html#requestUpdate).
An idle window needs no periodic frame loop.

Use the same text layout for measurement, painting, hit testing and caret
placement. Cache results and batch misses to avoid a round trip to the
main thread for every label. Keep UTF-8 byte offsets in the core. Convert
[Qt UTF-16 positions](https://doc.qt.io/qt-6/qstring.html) in the backend.
Honor valid cursor boundaries. Keep input method preedit text separate
from committed edits. Report the caret rectangle for candidate placement.

## Prototype results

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

## Implementation order

1. **Headless core.** Build the [file picker](#compose-views). Test empty
   lists, insertion, removal, reorder, duplicate keys and reuse of compatible
   nodes. Check that consuming the description releases model borrows.
2. **Local updates and styles.** Mount two carousels. Advance one with a
   test clock. Verify independent state, input routing and cleanup. Change
   a local theme with a popup open. Check focus and measured text.
3. **Native counter.** Open a window, draw text and a button, route a
   click to `update` and present the new value. Verify resizing, scaling
   and shutdown with one pool worker in both execution modes.
4. **Linux check.** Run the same counter on Wayland and X11. Verify the
   platform plugins, fonts, input, clipboard and fractional scaling before
   expanding the widget set.
5. **Editing.** Test keyboard navigation, selection, Chinese composition,
   candidate placement, emoji, bidirectional text and accessibility.
6. **Scale.** Exercise virtual lists, tables and a document editor. Measure
   compile time, memory, frame cost and editor latency. A virtual list must
   access the visible range without enumerating all preceding rows.

Keep the compiler and editor in the test plan. With source transformations
disabled, check completion, hover, signature help and navigation in nested
views. Check that the compiler rejects a button style on a text widget,
a button builder in an array of views, escaping borrows and incompatible messages.
Reduce compiler failures to regression tests before changing the public API.

## Open decisions

- Choose the package names and the signature of the library call in `main`.
- Verify message maps across nested containers and renewal after removal
  or reorder.
- Compare the cost of one box per widget with inline storage for common
  widget kinds. Keep persistent state separate from the view description.
- Define subscription identity, cancellation and completion during shutdown.
- Define the event and scene encodings, queue limits and frame replacement rules.
- Choose the text measurement protocol and resource cache lifetime.
- Measure deployment size and CPU rendering cost before adding a GPU backend.
