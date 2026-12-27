# GUI core

The [desktop library](../packages/view/README.md) combines a short-lived
description with a retained interaction tree. Its [execution model](gui-design.md)
keeps the platform loop on the main thread. The UI task builds, updates and
lays out controls. A carousel changes the controls under the pointer.
A video can change every pixel while the controls stay in place. Both use
the same `View<M>` tree.

Run [Swatches](../examples/gui/README.md) for the first screen,
[Fieldnotes](../examples/gui_carousel/README.md) for a carousel,
[Margins](../examples/gui_editor/README.md) for document editing or the
[local player](../examples/gui_player/README.md) for video. The snippets
below omit application-specific types and helpers. The
[owned widget example](#owned-widget-dispatch) is a standalone language test.

[Styles](#styles-and-themes) · [Carousel](#interactive-carousel) ·
[Scheduling](#scheduling-updates) · [Custom elements](#extension-boundary) ·
[Geometry](#layout-and-input-share-geometry) · [Compositing](#rendering-and-compositing) ·
[Media](#media-as-a-component)

## First screen

Scroll a palette under a fixed, rounded toolbar. The toolbar blurs the
moving palette. Its label and action stay sharp. A user can activate the
action by pointer or keyboard. A popover anchored to that action can
extend beyond the scroller. The [controls](../packages/view/controls/) supply the palette and
the action's appearance. The excerpt uses `import view;`,
`import view/effects as fx;` and `import view/controls/themes as themes;`. The
[button style](#styles-and-themes) appears below.

```text
fn toolbar() -> View<Msg> {
    row([
        text("Swatches").size(20).width(layout::Length::Fill).into_view(),
        button("Shuffle").on_press(Msg::Shuffle)
            .width(104).height(36).style(toolbar_primary).into_view(),
    ]).spacing(12).padding([0, 14]).align_y(layout::Align::Center)
        .width(layout::Length::Fill).height(layout::Length::Fill).into_view()
}

fn screen(m: &Model) -> View<Msg> {
    let palette = column(swatch_rows(&(*m).colors[..])).into_view();
    stack([
        scrollable(move palette).height(layout::Length::Fill).into_view(),
        container(toolbar()).height(64).width(layout::Length::Fill)
            .style(themes::glass).block_input().backdrop_filter(fx::gaussian(7.0))
            .inset_top(24).inset_horizontal(20).into_view(),
    ]).into_view()
}
```

The [toolbar test](../packages/view/tests/toolbar.lang) runs this screen
in a 480 × 320 window. It checks the 296-unit label and the button at
`(342, 38)`. One click on the button sends one message.
The [window test](../examples/gui/tests/showcase.lang) selects a tile, opens
the menu, switches themes, scrolls and resizes the window.

Use the [Iced 0.14 widget constructors](https://github.com/iced-rs/iced/blob/0.14.0/widget/src/helpers.rs)
as the starting vocabulary. The some-lang API adds stable sibling keys,
local themes and in-window effects. Here `themes::glass` supplies an 18-unit corner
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
| [`.navigation(mode)`](../packages/view/builders.md#layout_navigation) | Move focus between eligible children with arrow keys, Home and End. |
| `button(content).on_press(msg)` | Use a text label or a `View<M>` as content. Share keyboard activation, press cancellation, focus and accessibility behavior. Omit the binding to disable the button. |
| `text_input(placeholder, value).on_input(f)` | Display the model value. Produce a message from each edit. Keep the caret, selection and input method preedit in widget state. |
| [`.secure()`](../packages/view/builders.md#secure) | Mask a single-line field with one dot per grapheme cluster. The model and edit callback still receive the original text. |
| `text_editor(label, buffer).on_edit(msg)` | Edit one continuous document. Keep the selection and undo history in the buffer and scroll position in the mounted viewport. |
| `text(...)`, `canvas(...)`, `custom(...)` | Supply measured text, custom drawing or a stateful control. |
| `custom_layout(children, rule)`, `.children(children, rule)` | Define how a container sizes and places its children. |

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
fn toolbar_primary(t: &Theme, status: ButtonStatus) -> Paint {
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
| `Theme` | Supply semantic colors, type size, font family, gaps, padding density, button radius, shadow color and motion preferences. |
| `Settings` | Store explicit layout, text and appearance declarations for one widget. |
| `Paint` | Describe the appearance for a status. Keep size, text metrics and hit geometry stable. |
| Mounted node | Supply resolved values for layout, geometry preparation and painting. |

### Resolve theme roles

A child can be built before its parent selects a theme. Retain the style
function and any explicit overrides. After reconciliation, resolve the
theme from parent to child before measurement. Invoke each style function
with the effective theme. Literal colors keep their values across changes.

```text
row([
    editor().theme(dark_theme()),
    inspector().theme(theme().accent(0xff7557ff)),
]).into_view()
```

Start with the [window theme](gui-design.md#qt-desktop-backend). Apply each
local override to the node and its descendants. The inspector keeps the
other roles from its parent. A popup keeps its logical owner's theme in
the window overlay.

Text uses the platform font or its [fixed-pitch family](../packages/view/styles.md#set_monospace).
Font size, weight, family and foreground propagate to children.
A local theme can change the inherited foreground.
Background, padding, spacing, border and radius belong to one box.
Apply group opacity once during compositing. See the
[style API](../packages/view/styles.md) for masks and override order.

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

On a theme change, rebuild the description and resolve inherited values
before measuring text. Compatible nodes keep focus, selection and scroll
position. The [popup test](../packages/view/tests/popover.lang) changes the
local theme and font size during keyboard navigation.
When the user requests reduced motion, skip decorative transitions.

## Interactive carousel

The [carousel builder](../packages/view/builders.md#carousel) accepts ordinary views. Each page
can contain a different set of controls. Pass the interval and transition
to the constructor. Convert the configured carousel to `View<Msg>` like
any other widget.

```text
fn banner() -> View<Msg> {
    let options = carousel_options().interval_ms(5000).transition(Transition::Slide);
    carousel(options, [
        button(image("product.png").width(240).height(140).into_view())
            .label("Open product").on_press(Msg::OpenProduct(7)).key(7).into_view(),
        row([
            button(image("trailer.png").width(160).height(90).into_view())
                .label("Play trailer").on_press(Msg::PlayTrailer).into_view(),
            button("Save").on_press(Msg::Save).into_view(),
        ]).key(9).into_view(),
    ]).into_view()
}
```

The [mounted carousel](gui-design.md#local-updates) owns the selected page
handle, timer and transition progress. A parent rebuild can reorder
the pages without changing the selection. The carousel handles the timer
and swipe locally. Each page supplies its own actions. A nested player,
chart or carousel uses the same child interface.

Use [`selected_carousel`](../packages/view/builders.md#selected_carousel)
to let the model select the page. A swipe or a timer proposes a page key.
The model can accept or ignore the request. The next build determines
which page to show. A temporarily missing key selects the first page
until the original key returns or the model supplies a different key.

Only the active page accepts input and participates in focus traversal
and accessibility. During a slide, the carousel can draw both pages.
Switch the active page, hit regions and semantic bounds together in a
presented frame. Cancel a press when its target leaves the active page.
Restore focus to a valid target if the outgoing page held focus.

## Scheduling updates

The [widget protocol](../packages/view/widget.md) accepts an
`Interaction` and returns a `Reply<E>`. The effects can request focus, capture,
redraw or a deadline. The optional event goes through the current message
binding. Application code uses [commands and subscriptions](gui-design.md#messages-and-background-work).
The UI task combines deadline requests across active nodes.

- A widget can request a redraw at a deadline. The carousel requests its
  next advance after five seconds. Removal retires the deadline.
- During a slide, request the next display refresh until the slide ends.
- A new video frame requests paint using the current geometry.
- Use a subscription when the application model needs periodic messages.
  A widget that advances itself needs no second timer in the model.

| Change | Work to repeat |
| --- | --- |
| Application message changes the child list | Rebuild the view. Match children and resolve styles. |
| Font metrics, padding or gap | Measure text and arrange the tree. |
| Scroll offset, clip or transform | Prepare drawing, hit regions and semantic bounds with the new geometry. |
| Hover, press or keyboard focus | Record the scene with the existing geometry. |
| Movie advances within fixed bounds | Repaint the video and any content that samples it. Keep the controls mounted. |

The [surface](../packages/view/core/surface.lang) tracks the most expensive
pending pass. Measurement implies placement and recording. Placement
implies recording. A repaint reuses displayed geometry. The UI task
submits at most one frame per window before acknowledgement. The renderer redraws
the full window on invalidation. Idle controls need no periodic timer.
A hidden page keeps local state and does not drive the clock.

## Long lists

A generator describes a finite sequence for one build. Retaining a
generator that borrows model rows would prevent the next update from
editing those rows. Scrolling to row 80000 must also avoid enumerating
the first 80000 rows.

Use [`view/controls/virtual_list`](../packages/view/controls/virtual_list.md).
For a fixed row height, `fixed` computes the visible range directly.
For variable heights, `rows` stores estimates and a prefix sum tree.
`visible` finds the range in logarithmic time. `measure` and `sync` return
an adjusted offset to preserve the first visible key and its inset.
Measurements apply at the width that produced them.

Build the requested rows during a short model borrow. Pass the range and
rows to `windowed`. Use `.on_scroll` to request a new range. The
[station archive](../examples/gui_lists/README.md) builds only visible
rows and a small margin for 100,000 readings. The
[paragraph editor](../examples/gui_editor/editor.lang) uses the same
range calculation for a 10,000-paragraph outline. The document owns
the text, selection and edit history. Removing an outline row from the
viewport leaves the paragraph in the document.

## Continuous documents

[Margins](../examples/gui_editor/README.md#run) uses one editor for the
whole document. A hard break separates paragraphs. A soft break depends
on the font and available width. The [document index](../packages/view/core/document_tree.lang)
stores paragraph counts, byte counts and heights. A width change replaces
old heights with estimates until the editor measures the visible text.

The [editor](../packages/view/core/editor_motion.lang) keeps the preferred
horizontal position when moving over shorter lines. The [viewport](../packages/view/core/editor_page.lang)
retains the side of a soft break that owns the caret. The same byte
offset can mean the end of one visual line or the start of the next.
The editor draws each visible paragraph from the layout used for hit
testing. Scrolls and selections can reuse the previous committed text.
A burst of edits can produce one replacement for the next frame.

## Extension boundary

Compose existing views when the component needs no local interaction
state. A [canvas](../packages/view/builders.md#canvas) records passive
drawing. A [custom control](../packages/view/widget.md) declares a state type
that determines its props and events. The [builder](../packages/view/core/builder.lang)
keeps all three types until `.into_view()`. Both an ordinary container and a
stateful control can use a [layout rule](../packages/view/custom_layout.md).
The rule assigns local child rectangles. The core handles text measurement,
clipping, focus traversal and placement in the window.

| Operation | Caller supplies | Result |
| --- | --- | --- |
| Build | Initial state, owned props, label and size | A typed builder with an optional event handler |
| Mount or refresh | Current props and a phase | Local state with an optional intrinsic size, deadline or repaint request |
| Layout | Available content area and measured children | Content size and child rectangles |
| Prepare | Bounds, clip and current props | Keyed hit regions, optional button names and popup anchors |
| Interact | Input, displayed bounds, local region key, focus and containment | Capture, focus, size, redraw, deadline and an optional event |
| Draw | Resolved paint, theme, bounds, clip and current props | Ordered platform commands |

The [button](../packages/view/core/widget.lang) and
[draggable palette](../packages/view/controls/palette.lang) use this
protocol. The palette registers one [region](../packages/view/widget.md#hit-regions)
per visible tile. Each region has a stable key and an accessible button
name. Input uses the key from the displayed frame. A pending reorder
cannot redirect the press to another color. Releasing a dragged tile on
another tile sends one reorder event with both IDs. Cancellation clears
the preview. Shift and an arrow key can request the same operation.

- Use `Capture::Click` when an ancestor carousel can cancel the press
  to start a swipe. Use `Capture::Drag` for a tile or timeline that owns
  the drag. See the [nested gesture test](../packages/view/tests/gestures.lang).
- Set `reply.effects.size` to change the intrinsic content size without an
  application message. The parent still constrains the result.
- Use `.anchor_region(key)` to keep an overlay attached to a part of the
  control. The [region test](../packages/view/tests/regions.lang) checks
  resizing, reordering and activation using the committed geometry.
- Use [`.range(read)`](../packages/view/builders.md#custom_range) for
  a slider. It supplies the displayed value, bounds and increment.

These extensions use existing scene commands. Adding a drawing operation
requires support in the renderer.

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

The [runtime adapter](../packages/view/core/control.lang) erases one
`Instance<S>` at conversion. On rebuild, the new instance checks the
previous type with `dyn_ref`. After validation, `dyn_mut` lets the new
instance take the prior state. The old instance drops the unused initial
state. The new props, region callback and range callback stay together.

The [action table](../packages/view/core/actions.lang) borrows each event
for one dispatch. The matching binding takes the payload and calls its
typed listener. A mapped subtree owns one converter for all its bindings.
The desktop collects the resulting messages before the application updates
the model. The [widget test](../packages/view/tests/widget.lang) checks
state reuse, replacement, binding renewal and events with owned payloads.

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
- In a [baseline row](../packages/view/tests/baseline.lang), align the first
  line of each measured label, button caption and field. The calculation
  includes padding and vertical centering. A child without text starts at the top.
- A [uniform grid](../packages/view/controls/grid.lang) uses the public
  layout callback. Unused cells in the last row have no hit regions.
- Keep fractional logical coordinates through placement. Round shared edges
  consistently when rasterizing.

At 480 units wide the toolbar spans 440 units. Its label receives
`440 - 28 - 12 - 104 = 296` units. The action starts at `x = 342`.
Use the same placement for drawing and hit testing. Test interactive regions
in reverse paint order with the same transforms and clip chain. Decorations
can ignore input. A popup keeps its logical owner for event routing and
focus restoration, but paints in a window overlay above the scroll clip.
Use [`.match_width()`](../packages/view/builders.md#match_width) to size a
popup to its anchor. A [tooltip](../packages/view/builders.md#tooltip)
uses a separate overlay. The hint leaves focus and pointer input with
the underlying controls.

Submit scene commands, hit geometry and semantic bounds under one frame
number. The window returns the frame number with pointer events. Keep the
previous hit snapshot until the acknowledgement arrives. Reject pointer
events for a stale frame.
Resolve a hit to a live node before dispatch. A dropped frame cannot
become the input snapshot. Resizing can invalidate geometry while the
next frame is in flight.

Use the frame number to find the geometry the user saw. Use the mounted
handle to identify the target. On pointer down, record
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
scene. The [CPU renderer](../packages/view/qt/renderer.cpp) uses a [QImage](https://doc.qt.io/qt-6/qimage.html)
as its readable target. A future GPU renderer can use intermediate textures.
The element API exposes neither a painter nor graphics API handles.

The scene contains positioned draws, [paths and affine transforms](../packages/view/platform/vector.md),
clips and compositing groups.
An ordinary container does not require an intermediate image. A group
requires isolation when its children must be processed as one image.
An ordered [command stream](../packages/view/platform/README.md) refers
to a separate UTF-8 byte pool. The renderer preserves the draw order
across clip and sampling operations.

For example, [Fieldnotes](../examples/gui_carousel/prints.lang) maps
each ridge from the illustration's coordinates into the page. It fills
one closed path and restores the previous transform. Canvas transforms
affect drawing only. Custom controls supply their interaction and
accessibility bounds in window coordinates.

An element can record a rounded clip, draw inside it and restore the
clip. The same recording API can open an isolated
group, filter its contents and composite the group. Keep group boundaries
balanced by construction. Backdrop sampling reads previous draws in the
nearest isolated target. A clip alone never starts a new target. A backend
must implement the promised in-window operations or report the missing
capability before use. Desktop window materials are outside the current protocol.

| Operation | Input | Output |
| --- | --- | --- |
| Content filter | The element and its descendants rendered together | A filtered subtree |
| Backdrop filter | Earlier pixels in the current compositing context | A filtered background under a sharp foreground |
| Opacity mask | The composed group and a grid of opacity values | A subtree that fades across the box |

[`view/effects`](../packages/view/effects.md) samples application functions
when the builder constructs an effect. A scene stores numeric profiles
and masks. The renderer samples the profile at the target scale, normalizes
the taps and filters premultiplied colors in two passes. Gaussian, box,
triangle and custom kernels use the same renderer. A mask on a kernel
mixes the filtered and original colors. It leaves foreground text sharp
when the kernel filters the backdrop.

Use this order for the toolbar. The [backdrop filter model](https://www.w3.org/TR/filter-effects-2/#BackdropFilterProperty)
provides a useful reference for the distinction between sampling and clipping.

1. Draw the scroller into the current target.
2. Read a snapshot around the toolbar. For the Gaussian kernel,
   expand the read region by `ceil(3 * sigma * scale)` device pixels per side.
   Intersect the region with the readable target.
3. Filter the snapshot. Replace pixels only within the rounded shape and
   the active output clips. Apply the translucent fill.
4. Draw the label, action and focus indicator. Apply group opacity once
   to the combined result if requested.
5. Draw later siblings and overlays. Keep them out of the earlier snapshot.

A scroll changes the toolbar's input pixels even when its bounds and style
stay constant. A change just outside the toolbar can also affect the result.
Use full redraws on invalidation. A later cache must track the
expanded read region and the versions of earlier content that contribute
to it. Do not sample the previous presented frame or read pixels from a
later sibling.

## Media as a component

A player composes video content, subtitles and ordinary controls. The
[media adapter](gui-design.md#optional-media-adapter) supplies playback.
The core provides the same scheduling, custom drawing and input operations
that the carousel and palette use.

```text
fn screen(p: &m::Player) -> View<m::Msg> {
    match ((*p).mode) {
        m::Mode::Choose => choose(p),
        _ => stack([
            video_surface(media::stream(&(*p).session)).width(layout::Length::Fill)
                .height(layout::Length::Fill).into_view(),
            header(p), warning(p), subtitle(p), transport(p),
        ]).align_x(layout::Align::Center).clip().fill(0xff070912).into_view(),
    }
}
```

The [file chooser](../packages/view/qt/dialogs/README.md#open_file) returns a
video or subtitle path. The player keeps the current session while the
chooser is open. Building the view reads a stream ID.
The adapter keeps decoded frames behind the platform boundary. Keep at
most one pending frame per stream. A newer frame ready for display can
replace it. Request paint for the affected content. Use the same frame
for all draws of that stream in one scene. Retain it until the renderer
finishes using it.

The Qt CPU renderer draws a [video frame](https://doc.qt.io/qt-6/qvideoframe.html#paint)
into the current target. The toolbar can then sample those pixels for
backdrop blur. A new frame needs no application message carrying pixels.
Only a change in intrinsic size that affects measurement requires layout.
The [player screen](../examples/gui_player/screen.lang) also redraws
when the model changes the subtitles or transport controls.

## Evidence and remaining work

Use [the combined suite](gui-design.md#verification) for the full application
paths. These smaller tests isolate the contracts between layers.

- [Geometry](../packages/view/tests/geometry.lang) checks the 440-unit
  toolbar and its text width. [Flex layout](../packages/view/tests/layout.lang)
  covers redistribution, bounds, overflow, fragments and rounded hit tests.
- [Delayed presentations](../packages/view/headless/README.md#delayed)
  separate a model change from the next frame. The [scroll test](../packages/view/tests/scrolling.lang)
  checks thumb capture, wheel reversals and a disabled slider. The
  [editor script](../examples/gui_editor/tests/in_flight.lang) checks
  that a previous frame cannot delete a newly selected paragraph.
- [Two carousels](../packages/view/tests/carousel.lang) share one clock.
  The script checks input while the active page changes, reordering,
  reduced motion and a swipe. [Frame tests](../packages/view/tests/frame.lang)
  remove pages and check timer retirement. The
  [selection test](../packages/view/tests/selected_carousel.lang) checks
  accepted and ignored requests, nested swipes and input during a pending
  reorder.
- [Qt raster tests](../packages/view/qt/renderer_tests/README.md) compare
  foreground pixels, expanded backdrop samples, clips, nested effects,
  text metrics and resource replacement at multiple scales.
- The [control gallery](../examples/gui/tests/controls.lang) checks keyboard
  input, nested controls and narrow windows. The [masked field test](../examples/gui/tests/password.lang)
  checks editing and composition through Qt.
- [Playback tests](../packages/view/qt/media/README.md#test-in-a-window) use
  a desktop media plugin and synthetic clips. The
  [player test](../examples/gui_player/tests/run.py) verifies controls,
  subtitles, seeking and the narrow layout. The standard test runs stay
  muted. A separate [Linux calibration](../packages/view/qt/tests/README.md#media-timing)
  measured the audio stream at a virtual output and sampled video on X11.
- The [window tests](../packages/view/qt/tests/README.md) exercise Qt event
  delivery, input method data and accessibility queries. The
  [signal stack fixture](../tests/fixtures/qt_signal_stack/README.md)
  isolates the original macOS foreign-call issue.

The headless backend uses approximate metrics. Use the Qt backend to
check shaping, cursor boundaries and high-DPI rendering. The
[X11 desktop checks](../packages/view/qt/tests/README.md#desktop-clients)
cover a live input method, the candidate panel and screen reader output.
They use the speech text that Orca generates. They do not measure sound
from a speaker. CPU raster time excludes input queues, model work, scene
creation, the compositor and display scanout.

### Editing and scrolling measurements

The [continuous editor probe](../examples/gui_editor/README.md#measure-continuous-editing)
inserts text at the end of one 10,000-paragraph document. The earlier
probes below edit one paragraph in a separate field and scroll the outline.
These workloads measure different paths.

The [outline probes](../examples/gui_editor/README.md#measure-edit-latency)
use a 1,000 × 700 window and a document with 10,000 paragraphs. On an
Apple M2 Pro with Qt 6.11.2, the tests alternated two native `-O2` builds
for five runs per scale. Qt used the offscreen plugin. Each table entry
is the median of five per-run percentiles.

The [scroll probe](../examples/gui_editor/README.md#measure-continuous-scrolling)
uses two workers. It measures from posting each wheel step to reading
the first committed slider position that includes that step. This
interval includes the accessibility query. It excludes device input,
the desktop compositor and display scanout.

| Input | Scale | Earlier p50 / p95 (ms) | Current p50 / p95 (ms) |
| --- | ---: | ---: | ---: |
| 120 steps of 8 units, 16 ms apart | 1× | 27 / 30 | 11 / 13 |
| 120 steps of 8 units, 16 ms apart | 2× | 27 / 29 | 14 / 17 |
| 240 steps of 46 units, 4 ms apart | 1× | 2,182 / 2,605 | 14 / 16 |
| 240 steps of 46 units, 4 ms apart | 2× | 2,103 / 2,525 | 15 / 19 |

The earlier build processed each wheel update separately and visited
inline fields during cleanup. The current build can combine adjacent
[wheel events](../packages/view/qt/README.md#event-loop) and skip
[trivial fields](implementation-decisions.md#native-values-and-calls).
In the 2× burst, the median peak backlog fell from 224 steps to 6.
The median number of presentations that advanced the outline rose
from 6 to 113. Every run reached offset 12,000 and selected paragraph
262 with the next click. These counts describe submitted frames.
The display can show fewer frames.

The edit probe uses one worker. After eight warm-up edits, it replaces
the last paragraph 40 times. The current p50 / p95 from the input method
commit to the backing store flush was 14 / 16 ms at 1× and 13 / 16 ms
at 2×.

### CPU drawing measurements

The [raster benchmark](../packages/view/qt/renderer_tests/README.md#measure-full-frame-cpu-drawing)
scrolls 36 tiles and draws 74 text runs in a 960 × 540 frame. The 888 × 68
toolbar stays in place. The glass mode adds a backdrop blur with sigma 7.
Each mode used 16 warm-up frames and 240 measured frames on an Apple M2 Pro
with Qt 6.11.2 and the offscreen plugin. The program used `-O2`.
The CMake Release build used `-O3` for the C++ renderer.

| Mode | 1× p50 / p95 (ms) | 2× p50 / p95 (ms) | 2× peak temporary buffers (bytes) |
| --- | ---: | ---: | ---: |
| Opaque toolbar | 0.67 / 0.72 | 1.58 / 2.06 | 0 |
| Isolated translucent toolbar | 1.04 / 1.16 | 3.38 / 4.19 | 8,294,400 |
| Glass toolbar | 2.38 / 2.84 | 13.12 / 14.70 | 12,406,252 |

The target image requires another 8,294,400 bytes at 2×. The temporary
buffer count includes filter weights and row storage. It excludes caches
and allocator overhead. The 2× glass p95 reached 26.28 ms under load in a
separate run. Allow time for the rest of the frame before selecting an
effect for a target display.
