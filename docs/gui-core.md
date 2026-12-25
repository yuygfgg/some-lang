# GUI core proposal

**Draft for discussion · 2026-12-25**

Keep the [view model and task boundaries](gui-design.md). Use a toolbar
over changing content to test styling, input and compositing. A carousel
changes the controls under the pointer. A movie can change every pixel
while the controls stay in place. Both fit in the same `View<M>` tree.
The GUI packages do not exist yet. The API sketches use proposed names.
The [owned widget example](#owned-widget-dispatch) runs without a GUI library.

[Styles](#styles-and-themes) · [Carousel](#interactive-carousel) ·
[Scheduling](#scheduling-updates) · [Custom elements](#extension-boundary) ·
[Geometry](#layout-and-input-share-geometry) · [Compositing](#rendering-and-compositing) ·
[Media](#media-as-a-component)

## First screen

Scroll a palette under a fixed, rounded toolbar. The toolbar blurs the
moving palette. Its label and action stay sharp. A user can activate the
action by pointer or keyboard. A popover anchored to that action can
extend beyond the scroller. A separate package supplies the palette and
the action's appearance.

```text
fn toolbar() -> View<Msg> {
    row([
        text("Swatches").size(20).width(Fill).into_view(),
        button("Shuffle").on_press(Msg::Shuffle)
            .width(104).height(36).style(primary).into_view(),
    ]).spacing(12).padding([0, 14]).align_y(Center).into_view()
}

fn view(m: &Model) -> View<Msg> {
    let palette = column(swatch_rows(&(*m).colors[..])).into_view();
    stack([
        scrollable(move palette).height(Fill).into_view(),
        container(toolbar()).height(64).width(Fill)
            .style(glass).backdrop_blur(7)
            .inset_top(24).inset_horizontal(20).into_view(),
    ]).into_view()
}
```

Use the [Iced 0.14 widget constructors](https://github.com/iced-rs/iced/blob/0.14.0/widget/src/helpers.rs)
as the starting vocabulary. The some-lang API adds stable sibling keys,
local themes and in-window effects. Here `glass` supplies an 18-unit corner
radius and a translucent fill. The stack insets position the toolbar
relative to the window content.

## What belongs in the core

| Public surface | Contract |
| --- | --- |
| `.into_view()` | Consume a typed builder and return `View<M>`. Keep the configured properties, children and bindings. |
| `row(items)`, `column(items)` | Consume an array or a finite generator of `View<M>` in order. |
| `container(body)`, `scrollable(body)`, `stack(items)` | Wrap one `View<M>` in a layout box or viewport, or stack views in paint order. |
| `.width(...)`, `.height(...)`, `.padding(...)`, `.spacing(n)` | Use logical units. `Fill` requests available space. A padding pair sets vertical and horizontal edges. |
| `.key(id)`, `.theme(theme)` | Set a sibling key or override theme roles on a builder or a finished view. |
| `.map(f)` | Convert `View<A>` to `View<B>` by mapping messages at dispatch. |
| `.style(f)` | Select a style function that accepts the builder's widget status. |
| `button(content).on_press(msg)` | Use a text label or a `View<M>` as content. Share keyboard activation, press cancellation, focus and accessibility behavior. Omit the binding to disable the button. |
| `text_input(placeholder, value).on_input(f)` | Display the model value. Produce a message from each edit. Keep the caret, selection and input method preedit in widget state. |
| `text(...)`, `canvas(...)`, custom widget | Supply measured text, custom drawing or new layout and interaction behavior. |

A widget modifier consumes a builder and returns the same builder type.
For example, `button("Save").style(primary).on_press(msg)` and
`button("Save").on_press(msg).style(primary)` both produce `Button<M>`.
The compiler checks `primary` against `ButtonStatus`. A text builder has
no `.on_press` selector.

Call `.into_view()` once to put different widgets in the same
[child array](gui-design.md#compose-views). The conversion preserves
`M` and adds no layout box. A finished view exposes only operations
common to all widgets. Apply widget-specific modifiers before conversion.
Follow the [binding renewal rules](gui-design.md#messages-and-background-work)
before a second activation. Drawing can coalesce several updates.

## Styles and themes

Follow Iced's [button styles](https://github.com/iced-rs/iced/blob/0.14.0/widget/src/button.rs#L471-L498).
A control library can supply a named function of the theme and the
widget's status. The toolbar chooses the button dimensions. The label
inherits the button foreground.

```text
fn primary(t: &Theme, status: ButtonStatus) -> Paint {
    let fill = match (status) {
        ButtonStatus::Active => (*t).accent,
        ButtonStatus::Hovered => (*t).hover_accent,
        ButtonStatus::Pressed => (*t).down_accent,
        ButtonStatus::Disabled => (*t).muted,
    };
    paint().background(fill).color((*t).on_accent)
        .radius(11).focus_ring((*t).focus)
}
```

| Value | Purpose |
| --- | --- |
| `Theme` | Supply semantic colors, typography, spacing, shapes, shadows, density and motion preferences. |
| `Style` | Store explicit layout, text and appearance declarations for one widget. |
| `Paint` | Describe the appearance for a status. Keep size, text metrics and hit geometry stable. |
| `ResolvedStyle` | Supply concrete values for layout, geometry preparation and painting. |

### Resolve theme roles

A child can be built before its parent selects a theme. Retain the style
function and any explicit overrides. After reconciliation, resolve the
theme from parent to child before measurement. Invoke each style function
with the effective theme. Literal colors keep their values across changes.

```text
row([
    editor().theme(dark_theme()),
    inspector().theme(theme().accent(rgb(0x7557ff))),
]).into_view()
```

Start with the [window theme](gui-design.md#first-backend). Apply each
local override to the node and its descendants. The inspector keeps the
other roles from its parent. A popup keeps its logical owner's theme in
the window overlay.

Inherit the font family, size, weight and foreground by default. Text and
icons can follow a button's foreground together. Each box has its own
background, padding, spacing, border, radius and shadow. Apply group
opacity once during compositing. A control library can define a slider
style with separate track and thumb paints.

### Merge declarations and select states

Resolve inherited values and widget defaults first. Apply the selected
style function. Merge explicit property overrides last. The last explicit
assignment to a property wins. An omitted field preserves the previous
value. An explicit transparent fill replaces it. Expand padding into four
edges before merging. To customize just one status, call `primary` from
another named function and change only the relevant paint field.

- A disabled button selects `Disabled`. Otherwise press takes precedence
  over hover. Keyboard activation can press without hover.
- Draw a visible focus ring independently of status. The ring consumes
  no layout space and receives no input.
- A status can change a decorative radius. The layout and hit shape stay
  fixed. A change to a clip that affects input requires new geometry.
- Keep width, padding and font size out of `Paint`. Reject
  `paint().width(120)` during type checking. A size change could move a
  hovered control out from under a stationary pointer.

On a theme change, compare resolved values in the affected subtree.
Preserve focus, selection and scroll position on compatible nodes.
When the user requests reduced motion, skip decorative transitions.

## Interactive carousel

A control library can build a carousel from ordinary views. Each page
can contain a different set of controls. Pass the interval and transition
to the constructor. Convert the configured carousel to `View<Msg>` like
any other widget.

```text
fn banner() -> View<Msg> {
    let options = carousel_options().interval_ms(5000).transition(Transition::Slide);
    carousel(options, [
        button(image("product.png").into_view())
            .on_press(Msg::OpenProduct(7)).key(7).into_view(),
        row([
            button(image("trailer.png").into_view())
                .on_press(Msg::PlayTrailer).into_view(),
            button("Save").on_press(Msg::Save).into_view(),
        ]).key(9).into_view(),
    ]).into_view()
}
```

The [mounted carousel](gui-design.md#local-updates) owns its selected
page key, timer and transition progress. A parent rebuild can reorder
the pages without changing the selection. The carousel handles the timer
and swipe locally. Each page supplies its own actions. A nested player,
chart or carousel uses the same child interface.

Only the active page accepts input and participates in focus traversal
and accessibility. During a slide, the carousel can draw both pages.
Switch the active page, hit regions and semantic bounds together in a
presented frame. Cancel a press when its target leaves the active page.
Restore focus to a valid target if the outgoing page held focus.

## Scheduling updates

During a widget's event pass, the runtime supplies a short-lived
[widget shell](https://github.com/iced-rs/iced/blob/0.14.0/core/src/shell.rs).
The shell records messages, event capture and invalidation requests.
Application code uses [tasks and subscriptions](gui-design.md#messages-and-background-work).
Merge redundant wakeups and preserve message order.

- A widget can request a redraw at a deadline. The carousel requests its
  next advance after five seconds. Removal retires the deadline.
- During a slide, request the next display refresh until the slide ends.
- A new video frame requests paint using the current geometry.
- Use a subscription when the application model needs periodic messages.
  A widget that advances itself needs no second timer in the model.

| Change | Work to repeat |
| --- | --- |
| Application message changes the child list | Rebuild the view and reconcile children. Resolve styles for changed nodes. |
| Font metrics, padding or gap | Measure and arrange affected boxes. Propagate changed size requirements to parents. |
| Scroll offset, clip or transform | Prepare drawing, hit regions and semantic bounds with the new geometry. |
| Foreground, fill, focus ring or shadow | Repaint affected content, including descendants that inherit the foreground. |
| Movie advances within fixed bounds | Repaint the video and any content that samples it. Keep the controls mounted. |

Run subsequent passes as needed. A carousel can sleep between transitions.
A new page can change its requested size. A fixed viewport can keep
the change local. Reuse unaffected branches when assembling the window
scene. A component with local state requires no additional platform window,
offscreen target or compositing group.

## Long lists

A generator describes a finite sequence for one build. Retaining a
generator that borrows model rows would prevent the next update from
editing those rows. Scrolling to row 80000 must also avoid enumerating
the first 80000 rows.

Use a viewport and a stable row key. For fixed heights, derive the
visible index range from the offset and row height. For variable heights,
retain measurements by key and width. When a measurement changes above
the viewport, preserve the first visible key and its offset. Build the
requested rows during a short model borrow. Release the borrow before
dispatching the next message. The range request API remains open.

## Extension boundary

An application component composes views. Use Iced's
[Widget](https://github.com/iced-rs/iced/blob/0.14.0/core/src/widget.rs)
as the reference for custom controls. Each operation receives only the
state and services it needs.

| Operation | Information available | Result |
| --- | --- | --- |
| State and diff | New description, retained widget state and child keys | Reused or initialized state and matched children |
| Layout | Parent constraints, resolved style, child measurements, text metrics | Requested size and child placements |
| Prepare | Final bounds, transforms, active clips and scroll offsets | Paint geometry, hit regions, overlay anchors and accessibility bounds |
| Draw | Prepared geometry and resolved style | Ordered, backend-independent scene commands |
| Update | Input, focus, capture status and widget shell | State changes, invalidation requests and optional messages |
| Overlay | Logical owner and anchor bounds | Popup content above the window scene |

Keep temporary geometry separate from persistent state. Only the mounted
node owns long-lived interaction state. A custom element can request
pointer capture, focus, layout or repaint without borrowing the application
model across updates. A removed capture target receives cancellation.
A retired handle cannot dispatch to a new node at the same index.

Build the first button and a custom draggable palette with the same
operations available to a library author. Adding either must require no
changes to the layout traversal, platform event loop or renderer. Keep a
small closed set of drawing operations. An additional rendering operation
can require backend work.

For example, the palette can register one hit region per visible swatch
and draw all swatches on one canvas. Each region carries a local key.
Pointer down captures a pointer for the selected swatch. Pointer motion
changes the drag preview. Release sends one reorder message using stable
item IDs. Cancellation clears the preview. The keyboard can invoke the
same reorder operation without simulating pointer events.

### Owned widget dispatch

The following headless example uses a label and a button builder.
Only the button accepts `.on_press`. Both types expose `.into_view()`.
The row owns different widget types through [boxed interfaces](syntax.md#interfaces-implementations-and-receiver-selectors).
Each binding keeps its typed message outside the erased widget. The
widget decides whether to activate. The dispatcher can then transfer
the message without cloning it or extracting a callback from the widget.

Save the example as `main.lang`. Run `some-lang run main.lang`.
The driver visits a label and two buttons in order. Only the buttons
produce output.

```some-lang
import /fmt as fmt;
import /mem as mem;

interface<W> fn activate(w: &mut W) -> bool;
interface Widget = activate;
struct Button<M> { message: Option<M>; }
struct ButtonState { presses: i64; }
struct Label {}

impl activate(b: &mut ButtonState) -> bool {
    (*b).presses += 1;
    true
}
impl activate(label: &mut Label) -> bool { false }

struct View<M> { widget: Box<dyn Widget>; message: Option<M>; }

fn button<M>() -> Button<M> { Button { message: Option::None } }
fn text() -> Label { Label {} }

fn on_press<M>(@b: Button<M>, msg: M) -> Button<M> = .on_press {
    b.message = Option::Some(move msg);
    move b
}

fn button_view<M>(b: Button<M>) -> View<M> = .into_view {
    View { widget: boxed(ButtonState { presses: 0 }), message: move b.message }
}

fn label_view<M>(label: Label) -> View<M> = .into_view {
    View { widget: boxed(move label), message: Option::None }
}

fn press<M>(row: &mut [View<M>], index: usize) -> Option<M> {
    if (activate(&mut *row[index].widget)) {
        return mem::take(&mut row[index].message);
    }
    Option::None
}

fn main() -> void {
    let @children: Array<View<Box<i64>>> = [
        text().into_view(),
        button().on_press(boxed(7)).into_view(),
        button().on_press(boxed(9)).into_view(),
    ];
    for (i in 0..len(&children[..])) {
        match (press(&mut children[..], i)) {
            Option::Some(n) => { @(fmt::println) { unbox(move n) }; },
            Option::None => {},
        }
    }
}
```

```output
7
9
```

This example omits rendering, hit testing and binding renewal. Putting a
move-only message inside an erased widget and taking it through a dynamic
index can still require a more precise borrow than the checker can prove.
Keeping the message beside the widget lets the action use the ordinary
array access rules.

## Layout and input share geometry

Use a horizontal or vertical main axis. Resolve fixed dimensions, padding
and gaps first. Measure content for automatic bases. Distribute positive
space by grow weight and negative space by shrink weight times the base.
Clamp to minimum and maximum sizes and redistribute the remaining space
among eligible children. Stop when all space is assigned or all candidates
have reached a limit. Keep residual overflow explicit.

- `Fill` on the main axis sets grow 1, shrink 1 and basis 0. A child can request a
  minimum separately. A fixed action in the probe keeps its requested width.
- An unbounded scroll axis has no finite free space. Measure content along
  that axis. Clamp the viewport to the outer constraints.
- Exclude absolute children from flow. Resolve opposing insets against
  the containing box. Place the toolbar beside the scroller in the tree.
- Resolve line breaks at the allocated width before computing final height.
  Batch missing text requests. Reuse one text layout for drawing, pointer
  mapping, caret placement and input method geometry.
- Keep fractional logical coordinates through placement. Round shared edges
  consistently when rasterizing.

At 480 units wide the toolbar spans 440 units. Its label receives
`440 - 28 - 12 - 104 = 296` units. The action starts at `x = 342`.
Use the same placement for drawing and hit testing. Test interactive regions
in reverse paint order with the same transforms and clip chain. Decorations
can ignore input. A popup keeps its logical owner for event routing and
focus restoration, but paints in a window overlay above the scroll clip.

Submit scene commands, hit geometry and semantic bounds under one frame
number. The window reports that number with pointer events. Keep the hit
snapshot for the displayed frame until its queued events have drained.
Resolve a hit to a live node before dispatch. A dropped frame cannot
become the input snapshot. Resizing can invalidate geometry while the
next frame is in flight.

Use the frame number to find the geometry the user saw. Use the mounted
handle and its generation to identify the target. On pointer down, record
the target. On release, require the same live, eligible target for a click.
Never select the action from the current page index alone.

| Between press and release | Expected result |
| --- | --- |
| Page 9 is pending or discarded while page 7 remains active | The product action on page 7 can fire. |
| Page 9 replaces page 7 under the pointer | Cancel the product press. Neither action on page 9 fires. |
| The carousel returns to page 7 after switching away | The cancelled press stays cancelled, even if the carousel kept page 7 mounted. |
| The player displays new video frames under its pause button | The same pause button can still fire. |

## Rendering and compositing

Separate window services from scene execution, even if Qt supplies both.
The platform owns windows, input methods, font services and presentation.
A renderer consumes the ordered scene and the resources referenced by that
scene. The CPU renderer can use a [QImage](https://doc.qt.io/qt-6/qimage.html)
as its readable target. A future GPU renderer can use intermediate textures.
The element API exposes neither a painter nor graphics API handles.

The scene needs drawing commands, transforms, clips and compositing groups.
An ordinary container does not require an intermediate image. A group
requires isolation when its children must be processed as one image.
Batch adjacent compatible draws without crossing a sampling operation or
changing their visible order. Keep an ordered operation stream even when
the [FFI](syntax.md#c-structs-and-typed-borrows) stores payloads in separate
typed arrays.

For example, a custom element records a rounded clip, fills paths inside
it and restores the clip. The same recording API can open an isolated
group, filter its contents and composite the group. Keep group boundaries
balanced by construction. Backdrop sampling reads previous draws in the
nearest isolated target. A clip alone never starts a new target. A backend
must implement the promised in-window operations or report the missing
capability before use. Only a platform window material can fall back to
a tint at the application's request.

| Operation | Input | Output |
| --- | --- | --- |
| Content blur | The element and its descendants rendered together | A blurred subtree |
| Backdrop blur | Earlier pixels in the current compositing context | A filtered background under a sharp foreground |
| Window material | The desktop behind the window | A platform effect where available, with a declared fallback |

Use this order for the toolbar. The [backdrop filter model](https://www.w3.org/TR/filter-effects-2/#BackdropFilterProperty)
provides a useful reference for the distinction between sampling and clipping.

1. Draw the scroller into the current target.
2. Read a snapshot around the toolbar. For the prototype Gaussian kernel,
   expand the read region by `ceil(3 * sigma * scale)` device pixels per side.
   Intersect the region with the readable target.
3. Filter the snapshot. Replace pixels only within the rounded shape and
   the active output clips. Apply the translucent fill.
4. Draw the label, action and focus indicator. Apply group opacity once
   to the combined result if requested.
5. Draw later siblings and overlays. Keep them out of the earlier snapshot.

A scroll changes the toolbar's input pixels even when its bounds and style
stay constant. A change just outside the toolbar can also affect the result.
Start with full redraws on invalidation. A later cache must track the
expanded read region and the versions of earlier content that contribute
to it. Do not sample the previous presented frame or read pixels from a
later sibling.

## Media as a component

A player composes video content, subtitles and ordinary controls. The
[media adapter](gui-design.md#optional-media-adapter) supplies playback.
The core provides the same scheduling, custom drawing and input operations
that the carousel and palette use.

```text
fn player_view(m: &PlayerModel) -> View<PlayerMsg> {
    stack([
        video_surface((*m).stream).into_view(),
        subtitles(m),
        playback_controls(m),
    ]).width(Fill).height(Fill).into_view()
}
```

The session opens the source. Building the view reads a stream ID.
The adapter keeps decoded frames behind the platform boundary. Keep at
most one pending frame per stream. A newer frame ready for display can
replace it. Request paint for the affected content. Use the same frame
for all draws of that stream in one scene. Retain it until the renderer
finishes using it.

The Qt CPU renderer can draw a [video frame](https://doc.qt.io/qt-6/qvideoframe.html#paint)
into the current target. The toolbar can then sample those pixels for
backdrop blur. A new frame needs no application message carrying pixels.
Only a change in intrinsic size that affects measurement requires layout.
Start with full window redraws while updating the player locally.

## Evidence and remaining work

A temporary macOS arm64 probe used some-lang view values, a simple horizontal
layout, a hit rectangle, one ordered batch of C structs and a Qt 6.11.2
software renderer. The Rust interpreter and an optimized native build
rendered offsets 0 and 36 at scales 1 and 2. The probe compared expanded
and cropped filter inputs, checked two untouched pixels, checked foreground
pixels and verified the backdrop changed after scrolling. The final probe
omitted an optional path stroke. The [signal stack reproduction](../tests/fixtures/qt_signal_stack/README.md)
tracks a separate exit failure.

The offsets were synthetic. Three other temporary probes ran in the
interpreter and an optimized native build.

- **Style resolution.** An earlier modifier-based probe with two themes and two styles passed all 16 combinations
  of hover, press, disabled and visible focus, plus two fallback checks.
  The checker rejected a width setter on the paint value.
- **Local input.** A headless model switched from a page with one action
  to a page with two. It rejected stale clicks after a page change or
  remount. A pending or discarded page could not receive input. A pause
  button survived 60 simulated changes to the video content.
- **Playback.** On macOS arm64, Qt 6.11.2 with Cocoa and the Darwin media
  plugin delivered 60 frames of a two-second 1080p clip in each run.
  Rounded clipping and foreground pixel checks passed in a memory image.
  The native run measured a median of 9.6 ms and a 95th percentile of
  13.3 ms for the frame paint call alone. With Qt's offscreen platform
  plugin, both runs stayed in loading for the 6.5 second test interval.
  The cause remains open. The audio track was silent and output was muted.

These probes ran separately. Test the combined screen in a real window
on macOS, Wayland and X11. Change the toolbar theme with the popup open.
Check keyboard activation, drag cancellation and focus restoration.
Check that a video frame changes the blur without moving the controls.
Test source replacement, audible playback, synchronization and shutdown.
Measure full frame time, input latency and temporary surface memory at
both scales before choosing a GPU path. Full flex layout, reflow, IME,
screen readers and nested effects still need integration tests.
