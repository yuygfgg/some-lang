# Native GUI design for some-lang

**Design record · 2026-12-24**

Build a native desktop GUI library for macOS and Linux. Applications describe
the UI with ordinary some-lang values. The library retains interaction state
and draws the controls. A platform backend owns the windows. The same
application and widget code should run on both systems without a web view.

| Status | Decision |
| --- | --- |
| Implemented in the runtime | The root task stays on the main thread. Spawned tasks use the worker pool. Any library can rely on this rule. |
| Agreed library design | Components return `View<M>`. Arrays and generators supply children. Typed messages drive model updates. The core works with metaprogramming disabled. |
| Proposed first implementation | Use Qt 6 Core and Gui through a C++ shim. Start with CPU rendering and a separate headless backend for tests. |
| Still open | Package and API names, repeatable actions, background work submission, text measurement and the command format. |

The GUI packages do not exist yet. The names below describe the design.
[Prototype results](#prototype-results) distinguish the experiments from
features available in this repository.
The [GUI core proposal](gui-core.md) explores a GPUI-style API, custom
elements and compositing with one interactive screen. Its choices are open
for review.

[Composition](#compose-views) · [State and identity](#state-and-identity) ·
[Threads](#threads-and-lifetimes) · [Backend](#platform-boundary) ·
[Implementation order](#implementation-order) · [Open decisions](#open-decisions)

## Compose views

A component is an ordinary function that returns a `View<M>`. The type
parameter `M` names the messages that controls can produce. Calling the
function immediately constructs a description. The caller can store the
result, pass it to a wrapper or apply a modifier. This replaces the earlier
proposal to pass a mutable `Ui<M>` builder through nested closures.

The following sketch uses the proposed library operations. It shows how a
settings panel owns its content and how a list row identifies its item.

```text
import /string;

struct Item { id: i64; title: String; done: bool; }
struct Model { items: Array<Item>; }
enum Msg { Toggle(i64) }

fn item_row(item: &Item) -> View<Msg> {
    row([
        checkbox((*item).done, Msg::Toggle((*item).id)),
        text((*item).title.as_bytes()),
    ]).gap(6)
}

fn panel<M>(title: &[u8], body: View<M>) -> View<M> {
    column([text(title), move body]).gap(8).padding(12)
}

gen item_rows(items: &[Item]) -> View<Msg> {
    if (len(items) == 0) { yield text("No items"); }
    for (item in items) {
        yield item_row(item).key((*item).id);
    }
}

fn view(m: &Model) -> View<Msg> {
    panel("Items", fragment(item_rows(&(*m).items[..])))
}

fn update(m: &mut Model, msg: Msg) -> void {
    match (move msg) {
        Msg::Toggle(id) => {
            for (item in &mut (*m).items[..]) {
                if ((*item).id == id) {
                    (*item).done = !(*item).done;
                    break;
                }
            }
        },
    }
}
```

- Use `row([...])` and `column([...])` for fixed children. All children
  share the message type `M`, even when their control kinds differ.
- Use `gen` and `yield` for a variable number of children. The consumer
  advances the generator. The initial implementation can collect its items
  during construction. The generator has its own control-flow boundary.
- Use `fragment(rows)` to group children without adding a layout box.
  Use `rows.column()` when the group needs its own layout.
- A slot such as `body` is an ordinary `View<M>` parameter. The panel
  moves the value into its child array. Modifiers consume and return the
  same view type. They update properties without adding wrapper nodes.

The first implementation can store the control kind and its data in a
generic enum. A container owns an `Array<View<M>>`. Each view also carries
its optional key and layout properties. Adding a child or a modifier leaves
the public type unchanged.

The Rust prototype `view-rs` established the value model, slots, modifiers,
fragments and keyed reconciliation. Its layout macros collect expression
statements by rewriting control flow. Explicit `yield` gives some-lang a
native way to mark each child. A future shorthand must preserve the ordinary
API and source-level diagnostics. The core needs no layout macro, implicit
builder, component annotation or separate UI language.

See [generators and iterators](../skills/some-lang/references/05-iteration.md),
[receiver selectors](syntax.md#interfaces-implementations-and-receiver-selectors)
and [editor support](../tools/lsp/README.md#editor-features).

## State and identity

Keep the temporary description, mounted tree and drawing commands separate.

| Data | Owner | Lifetime |
| --- | --- | --- |
| Application model | UI task | Application or document lifetime |
| `View<M>` | UI task | One build and reconciliation pass. Text can borrow model storage or own a temporary string. |
| Mounted nodes | UI task | Until removal or replacement. Nodes retain focus, selection, scroll position and other interaction state. |
| Scene | UI task, then backend | Until the backend consumes or replaces the submitted frame |
| Windows, fonts, images and text layouts | Backend | Until the last dependent command or frame releases the resource |

### One update

At startup, build and mount the first description from the initial model.
The mounted tree holds the live controls. A click on a checkbox then
follows this path.

1. The UI task routes a platform event using the current geometry and focus.
2. The control produces a typed message. A checkbox sends the item ID.
3. `update` takes exclusive access to the model and consumes the message.
4. `view` borrows the updated model and constructs the next description.
5. The reconciler validates sibling keys before changing the mounted tree.
6. The reconciler matches nodes and updates the mounted tree.
7. The UI task releases the temporary description.
8. The layout pass computes geometry.
9. The paint pass submits a scene.

The mounted tree must own everything it keeps across updates. During
reconciliation, move owned values into nodes and copy borrowed text when
it changes. Never save a reference into the model in a persistent handler.

A hover change can repaint a control without changing the model. Initially,
rebuild the description after each model change. Measure the cost before
adding dependency tracking or partial builds.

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
children in place. In the example, the panel applies its gap directly
between the heading and the first row, then between adjacent rows.

A candidate implementation uses a node pool with index and generation
pairs. An application key identifies a sibling across builds. A pool handle
identifies one live instance and lets the runtime reject stale references.

### Messages and background work

Keep `&mut Model` inside the update call. Long-lived handlers can capture
owned values or copied IDs. A child component can use its own message enum
and map its messages into a parent variant.

An action that moves a message can fire once per binding. A repeatable
control can use a factory such as `|| Msg::Toggle(id)`. The final API
must support repeated activation without requiring every message to
implement `Clone`.

Run long operations outside the UI task. A child sends an owned result
back as a message. For example, a search result can include a
request ID so the UI can discard an obsolete result. Use
[task scopes](../std/task/README.md#scope) or explicit handles and joins.
A scope waits for its children. It does not cancel them automatically.
With one worker, a blocking C call in a child can still stall the UI task.
Prefer operations that park while they wait.

Earlier notes called a possible helper `Effects`. This referred to library
code for submitting work and delivering results. The design requires no
language effect system. The helper's API remains open.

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
  Window services                      Build and reconcile
  Paint and present  <-- scene ---     Layout and paint commands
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

### Delivery and shutdown

Keep platform events, application messages and backend commands distinct.
For example, the backend reports a pointer release with window coordinates.
The UI task performs hit testing and produces `Msg::Toggle(9)`. The backend
receives drawing commands for the updated checkbox. Only the application
needs to understand the meaning of item 9.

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

The package names are provisional. Keep dependencies one-way.

```text
Application
    +-- view ------------+
    +-- view-qt ---------+--> view-platform
    +-- view-headless ---+
```

The application selects one backend. Tests can select the pure some-lang
headless backend without loading Qt. Qt's offscreen plugin exercises the
real Qt backend and has separate integration tests in the plan.

| Package | Responsibility |
| --- | --- |
| `view` | View construction, reconciliation, widgets, hit testing, focus, layout, themes, animation and accessibility semantics |
| `view-platform` | Shared IDs, logical geometry, input events, window commands, text requests and drawing operations |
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
| Text input | `QInputMethod` and [`QInputMethodEvent`](https://doc.qt.io/qt-6/qinputmethodevent.html) |
| Clipboard and accessibility | `QClipboard` and [`QAccessibleInterface`](https://doc.qt.io/qt-6/qaccessibleinterface.html) |

One top-level window can display many some-lang controls. The first backend
needs neither Qt Widgets nor QML. SDL3 with Skia and AccessKit remains an
alternative if Qt deployment or rendering costs justify another backend.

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

1. **Headless core.** Build the example above. Test empty lists, insertion,
   removal, reorder, duplicate keys and reuse of compatible nodes. Check
   that consuming the description releases model borrows.
2. **Native counter.** Open a window, draw text and a button, route a
   click to `update` and present the new value. Verify resizing, scaling
   and shutdown with one pool worker in both execution modes.
3. **Linux check.** Run the same counter on Wayland and X11. Verify the
   platform plugins, fonts, input, clipboard and fractional scaling before
   expanding the widget set.
4. **Editing.** Test keyboard navigation, selection, Chinese composition,
   candidate placement, emoji, bidirectional text and accessibility.
5. **Scale.** Exercise virtual lists, tables and a document editor. Measure
   compile time, memory, frame cost and editor latency. A virtual list must
   access the visible range without enumerating all preceding rows.

Keep the compiler and editor in the test plan. With source transformations
disabled, check completion, hover, signature help and navigation in nested
views. Include negative cases for escaping borrows and incompatible messages.
Reduce compiler failures to regression tests before changing the public API.

## Open decisions

- Choose the package names and the signature of the library call in `main`.
- Specify how controls produce repeatable messages and map child messages.
- Decide whether background work needs a library helper beyond task scopes.
- Define the event and scene encodings, queue limits and frame replacement rules.
- Choose the text measurement protocol and resource cache lifetime.
- Measure deployment size and CPU rendering cost before adding a GPU backend.
