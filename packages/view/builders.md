# View builders

Use `import view;` to describe the controls for one application update.
Build children with the same message type `M`. A selector consumes its
receiver. Chain selectors directly or use `(move item).selector(...)`
for a named owner. Creating a description does not open a window.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Compose | [`View`](#view-struct) · [`.into_view`](#conversion) · [`.map`](#map) · [`.key`](#key) · [`.request_focus`](#request_focus) |
| Groups | [`Layout`](#layout-struct) · [`row`](#row) · [`column`](#column) · [`stack`](#stack) · [`fragment`](#fragment) · [`container`](#container) · [`custom_layout`](custom_layout.md#custom_layout) |
| Position children | [`.spacing`](#spacing) · [`.align_x`](#align_x) · [`.align_y`](#align_y) · [`.navigation`](#layout_navigation) · [`.block_input`](#block_input) |
| Scroll | [`Scroll`](#scroll-struct) · [`scrollable`](#scrollable) · [`.horizontal`](#horizontal) · [`.both_axes`](#both_axes) · [`.offset_x`](#offset_x) · [`.offset_y`](#offset_y) · [`.on_scroll`](#on_scroll) · [`.on_scroll_xy`](#on_scroll_xy) · [`.style`](#scroll_style) |
| Content | [`Label`](#label-struct) · [`text`](#text) · [`text_owned`](#text_owned) · [`.decorative`](#decorative) · [`image`](#image) · [`svg`](#svg) · [`svg_file`](#svg_file) · [`video_surface`](#video_surface) · [`canvas`](#canvas) |
| Text layout | [`.size`](#size) · [`.bold`](#bold) · [`.wrap`](#wrap) |
| Buttons | [`Button`](#button-struct) · [`button`](#button) · [`.label`](#label_button) · [`CheckRole`](#checkrole) · [`.checkable`](#checkable) · [`.on_press`](#on_press) · [`.style`](#button_style) |
| Editing | [`Field`](#field-struct) · [`text_input`](#text_input) · [`.secure`](#secure) · [`.on_input`](#on_input) · [`.on_submit`](#on_submit) |
| Documents | [`TextEditor`](#texteditor-struct) · [`text_editor`](#text_editor) · [`.on_edit`](#on_edit) · [`.size`](#editor_size) · [`.word_wrap`](#editor_wrap) · [`.read_only`](#read_only) · [`.accept_tab`](#accept_tab) · [Document operations](document.md) |
| Custom controls | [`Custom`](#custom-struct) · [`custom`](#custom) · [`.children`](custom_layout.md#custom_children) · [`Role`](#role) · [`.role`](#custom_role) · [`.range`](#custom_range) · [`.regions`](#custom_regions) · [`.on_event`](#custom_event) |
| Geometry | [`.width`](#width) · [`.height`](#height) · [`.padding`](#padding) · [`.constraints`](#constraints) · [`.flex`](#flex) |
| Insets | [`.insets`](#insets) · [`.inset_top`](#inset_top) · [`.inset_horizontal`](#inset_horizontal) |
| Appearance | [`.theme`](#local_theme) · [Layout `.style`](#layout_style) · [`.fill`](#fill) · [`.foreground`](#foreground) · [`.rounded`](#rounded) · [`.clip`](#clip) |
| Effects | [`.opacity`](#opacity) · [`.mask`](#mask) · [`.filter`](#filter) · [`.backdrop_filter`](#backdrop_filter) · [`.blur`](#blur) · [`.backdrop_blur`](#backdrop_blur) |
| Pages | [`carousel`](#carousel) · [`selected_carousel`](#selected_carousel) · [`CarouselOptions`](#carouseloptions-struct) · [`CarouselProps`](#carouselprops-struct) · [`carousel_options`](#carousel_options) · [`.interval_ms`](#interval_ms) · [`Transition`](#transition-enum) · [`.transition`](#transition) |
| Overlays | [`Popover`](#popover-struct) · [`popover`](#popover) · [`.match_width`](#match_width) · [`.anchor_region`](#anchor_region) · [`.on_dismiss`](#on_dismiss) · [`dialog`](#dialog) · [`tooltip`](#tooltip) |
| Generic code | [`Builder`](#builder) · [`configure`](#configure) · [`Dimension`](#dimension-interface) · [`dimension`](#dimension) · [`Padding`](#padding-interface) · [`edges`](#edges) |
| Description records | [`Kind`](#kind) · [`Settings`](#settings) · [`Rule`](#rule) · [`Description`](#description) |

See the [application guide](README.md), [layout reference](layout.md),
[styles](styles.md) and [widget protocol](widget.md). The tutorials cover
[receiver selectors](../../skills/some-lang/references/01-start.md#19-receiver-selectors-on-ordinary-functions)
and [generators](../../skills/some-lang/references/05-iteration.md).
The signatures use `import /string as str;` for owned strings.
Distances use finite logical units. Colors use `0xAARRGGBB`.

## Composition

### `View` struct

Own a complete subtree and its message bindings for one build.

`struct View<M> { root: Description; descendants: Array<Description>; bindings: Array<a::Binding<M>>; }`

- `root` — Description of the top node.
- `descendants` — Children and their subtrees in preorder.
- `bindings` — Owned handlers in logical node order. The internal alias
  `a` refers to [actions](core/actions.lang). A mapped binding can cover
  several actions.

Use the builders to keep subtree lengths and bindings consistent. The
runtime consumes the view. Keep application state in the model and local
interaction state in mounted widgets.

### Conversion

Use `.into_view()` before adding unlike builders to one array. Apply
type-specific selectors first. Common [`Builder`](#builder) selectors
also work on a `View<M>`. A result annotation such as `let item: View<Msg>`
supplies `M` when the content produces no messages.

#### `label_view`

Convert passive content to a view of any message type.

`fn label_view<M>(label: Label) -> View<M> = .into_view`

**Args**
- `label` — Owned text, image, video surface or canvas.

**Returns** — A leaf view without an action.

#### `layout_view`

Finish a group of children.

`fn layout_view<M>(b: Layout<M>) -> View<M> = .into_view`

**Args**
- `b` — Owned layout.

**Returns** — The group and its child bindings.

#### `scroll_view`

Finish a vertical viewport.

`fn scroll_view<M>(v: Scroll<M>) -> View<M> = .into_view`

**Args**
- `v` — Owned viewport.

**Returns** — A view with the scroll listener, if present, before its child bindings.

#### `button_view`

Finish a button and install its optional press message.

`fn button_view<M>(@b: Button<M>) -> View<M> = .into_view`

**Args**
- `b` — Configured button.

**Returns** — An enabled button if a press message exists. Otherwise the
button is disabled.

#### `field_view`

Finish a single-line field.

`fn field_view<M>(b: Field<M>) -> View<M> = .into_view`

**Args**
- `b` — Configured field.

**Returns** — A view with the field's optional edit handler.

#### `editor_view`

Finish a continuous text editor.

`fn editor_view<M>(editor: TextEditor<M>) -> View<M> = .into_view`

**Args**
- `editor` — Configured editor.

**Returns** — A view that retains a handle to the document buffer.

#### `custom_view`

Finish a custom control.

`fn custom_view<S: Widget<P = _, E = _>, M>(@b: Custom<S, M>) -> View<M> = .into_view`

**Args**
- `b` — Configured custom widget.

**Returns** — A view with an erased [instance](widget.md#instance-struct)
and its optional event binding. The view retains the message type `M`.

#### `popover_view`

Place a popup above its anchor.

`fn popover_view<M>(v: Popover<M>) -> View<M> = .into_view`

**Args**
- `v` — Owned anchor, popup and optional dismiss message.

**Returns** — A stack with the anchor first and an overlay second.

### `map`

Convert messages from a child subtree to the parent type.

`fn map<A, B>(v: View<A>, f: fn(A) -> B) -> View<B> = .map`

**Args**
- `v` — Child view to consume.
- `f` — Owned converter. It receives each emitted message by value.

**Returns** — The same nodes with converted bindings. Mapping adds no
layout box. The converter can run for different child actions, so keep
its captured values available for later calls.

### `key`

Identify a child across changes in sibling order.

`fn key<W: Builder>(@w: W, id: i64) -> W = .key`

**Args**
- `w` — Builder or completed view.
- `id` — Stable integer unique among keyed children of this logical parent.

**Returns** — The builder with a key. Without a key, identity follows
sibling position. A change of parent, kind or custom widget state type starts
new state. Keyed children inside a fragment belong to that fragment.

**Failure** — Repeated sibling keys produce `BuildError::DuplicateKey` at
reconciliation. The previous tree remains intact.

### `request_focus`

Request keyboard focus after presentation.

`fn request_focus<W: Builder>(@w: W, ticket: i64) -> W = .request_focus`

**Args**
- `w` — A focusable control or its completed view.
- `ticket` — A value that identifies this request on this control.

**Returns** — The builder with a focus request. Mounting the control or
changing the ticket issues a request. Rebuilding with the same ticket
leaves the user's focus choice intact. A hidden or disabled control cannot
receive focus. When the request is pending, the window holds keyboard
input until the next frame with the request reaches the display. Other
windows can still process input.

Tab and Shift+Tab can scroll a mounted control into view.
A controlled viewport must apply the offset sent to its scroll handler.

See [the editor example](#example--insert-a-paragraph-break).

## Groups

### `Layout` struct

Configure a group before converting it to a view.

`struct Layout<M> { private view: View<M>; }`

The private view owns the group description and the child bindings.
Children share one message type. Use [`map`](#map) for a child with a
different message type.

### `row`

Lay out children from left to right.

`interface<C, M> fn row(items: C) -> Layout<M>;`

**Args**
- `items` — Owned `Array<View<M>>` or `Iterator<View<M>>`, including a generator.

**Returns** — A row in source order. Construction exhausts the iterator.

### `column`

Lay out children from top to bottom.

`interface<C, M> fn column(items: C) -> Layout<M>;`

**Args**
- `items` — Owned `Array<View<M>>` or `Iterator<View<M>>`.

**Returns** — A column in source order. Generate only the visible range
when a large list needs virtualization.

### `stack`

Paint several children in the same content area.

`fn stack<M>(items: Array<View<M>>) -> Layout<M>`

**Args**
- `items` — Owned children in paint order.

**Returns** — A stack. Later children appear above earlier ones. Hit
testing checks the topmost eligible child first.

### `fragment`

Insert a logical group directly into the enclosing layout flow.

`fn fragment<M>(items: Array<View<M>>) -> Layout<M>`

**Args**
- `items` — Owned children. An empty array supplies no layout items.

**Returns** — A group with its own identity scope. A nested fragment
has no layout box, clip, gap or hit region of its own. A root fragment
uses the viewport as a stack.

### `container`

Wrap one view in a box.

`fn container<M>(body: View<M>) -> Layout<M>`

**Args**
- `body` — Owned child.

**Returns** — A single-child stack for alignment, sizing and decoration.

### `spacing`

Set the gap between successive children in a linear layout.

`fn spacing<M>(@v: Layout<M>, n: i64) -> Layout<M> = .spacing`

**Args**
- `v` — Group to update.
- `n` — Nonnegative distance. The default is zero.

**Returns** — The updated group. Insets remove a child from the gap calculation.

### `align_x`

Choose horizontal placement.

`fn align_x<M>(@v: Layout<M>, alignment: layout::Align) -> Layout<M> = .align_x`

**Args**
- `v` — Group to update.
- `alignment` — [Alignment](layout.md#align). The usual default is `Start`.

**Returns** — A row with the group aligned on its main axis, or a layout
with its children aligned horizontally.

### `align_y`

Choose vertical placement.

`fn align_y<M>(@v: Layout<M>, alignment: layout::Align) -> Layout<M> = .align_y`

**Args**
- `v` — Group to update.
- `alignment` — [Alignment](layout.md#align). The usual default is `Start`.

**Returns** — A row with vertically aligned children, a column with the
group aligned on its main axis, or a stack with vertical placement.
Use [`layout::Align::Baseline`](layout.md#align) on a row to align
the first lines of text labels, button captions and input fields.

### `layout_navigation`

Move keyboard focus among controls inside a layout.

`fn layout_navigation<M>(@v: Layout<M>, mode: layout::Navigation) -> Layout<M> = .navigation`

**Args**
- `v` — Owned layout.
- `mode` — [Navigation mode](layout.md#navigation). The default is `None`.

**Returns** — A layout that handles the selected arrow keys on its buttons.
Home and End move to the first and last reachable controls. The nearest
group for the key handles it. Movement stops at a boundary. Navigation
skips disabled controls and reveals offscreen targets in scroll ports.
Tab and Shift+Tab keep the ordinary focus order.

Enter and Space activate the focused button. Single-line fields can pass
Up and Down to the group outside input method composition. Modified keys,
document editors and custom widgets keep their own input handling.

**Example — move focus before activation**

```some-lang
import view;
import /fmt/raw as out;

fn main() -> void {
    let bar = row([
        button("List").on_press(1).into_view(),
        button("Grid").on_press(2).into_view(),
    ]).navigation(layout::Navigation::Horizontal).into_view();
    out::write_i64(len(&bar.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
2
```

### `block_input`

Intercept pointer presses on otherwise empty parts of a layout.

`fn block_input<M>(@layout: Layout<M>) -> Layout<M> = .block_input`

**Args**
- `layout` — Group above another hit target.

**Returns** — The group as a hit target. Its eligible children still take
priority. A painted background alone does not claim pointer input.

## Scrollable content

### `Scroll` struct

Configure scrolling independently of the layout inside a viewport.

`struct Scroll<M> { private view: View<M>; private listener: Option<ScrollListener<M>>; }`

The private view owns the content. The optional listener receives scroll
changes. Configure child spacing and alignment before wrapping the content.

### `scrollable`

Put one view in a clipped viewport that scrolls vertically by default.

`fn scrollable<M>(body: View<M>) -> Scroll<M>`

**Args**
- `body` — Owned content measured along the selected scroll axes.

**Returns** — A viewport that stretches automatic content width.
Give each scrolling axis a bounded viewport size. A wheel event moves
the innermost viewport under the pointer first. Each axis passes unused
motion to its own ancestors. Shift converts a purely vertical wheel
event to horizontal movement. A device that supplies a horizontal
component keeps its original axes.

### `horizontal`

Use a horizontal viewport for a wide row or image.

`fn horizontal<M>(@v: Scroll<M>) -> Scroll<M> = .horizontal`

**Args**
- `v` — Viewport to configure.

**Returns** — A viewport with unbounded content width and bounded
height. It stretches automatic content height. The last direction
selector determines the scroll axes.

### `both_axes`

Enable independent horizontal and vertical scrolling.

`fn both_axes<M>(@v: Scroll<M>) -> Scroll<M> = .both_axes`

**Args**
- `v` — Viewport to configure.

**Returns** — A viewport that keeps the natural content width when
the content exceeds the available width. Rows share the same horizontal
offset. Each axis clamps independently when the viewport changes size.

### `offset_x`

Supply the requested horizontal position for a build.

`fn offset_x<M>(@v: Scroll<M>, offset: f64) -> Scroll<M> = .offset_x`

**Args**
- `v` — Viewport with horizontal scrolling enabled.
- `offset` — Finite distance from the left edge in logical units.

**Returns** — The viewport with an explicit position. Layout clamps
the offset to the available range. Omit this selector to retain the
local horizontal position across builds.

### `offset_y`

Supply the requested vertical scroll position for a build.

`fn offset_y<M>(@v: Scroll<M>, offset: f64) -> Scroll<M> = .offset_y`

**Args**
- `v` — Viewport.
- `offset` — Distance from the top of the content.

**Returns** — The viewport with an explicit position. Layout clamps the
position to the available range. Omit this selector to retain local
scroll state. Store reported positions in the model for controlled scrolling.

### `on_scroll`

Create messages when wheel input changes the scroll position.

`fn on_scroll<M>(@v: Scroll<M>, f: fn(f64) -> M) -> Scroll<M> = .on_scroll`

**Args**
- `v` — Viewport created by `scrollable`.
- `f` — Owned converter from the new absolute offset to a message.
  A [horizontal viewport](#horizontal) sends the horizontal position.
  Vertical and two-axis viewports send the vertical position.

**Returns** — The viewport with its current handler. A later binding
replaces the previous one.

### `on_scroll_xy`

Report both absolute offsets in a single message.

`fn on_scroll_xy<M>(@v: Scroll<M>, f: fn(f64, f64) -> M) -> Scroll<M> = .on_scroll_xy`

**Args**
- `v` — Viewport to observe.
- `f` — Owned converter that receives the horizontal offset first and
  the vertical offset second. Both use logical units. An inactive axis
  supplies zero.

**Returns** — A viewport with one listener. This selector and
[`.on_scroll`](#on_scroll) replace each other. Keep both offsets in
the model when it controls a two-axis viewport.

**Example — Configure a two-axis viewport**

```some-lang
import view;
import /fmt as fmt;

enum Msg { Pan(f64, f64) }

fn main() -> void {
    let body: View<Msg> = text("Plot").width(600).height(400).into_view();
    let pane = scrollable(move body).both_axes().width(240).height(160)
        .offset_x(40.0).offset_y(75.0)
        .on_scroll_xy(|x, y| Msg::Pan(x, y)).into_view();
    @(fmt::println) { len(&pane.bindings[..]) };
}
```

```output
1
```

### `scroll_style`

Choose the paint of the viewport.

`fn scroll_style<M>(@v: Scroll<M>, f: fn(&Theme) -> Paint) -> Scroll<M> = .style`

**Args**
- `v` — Viewport.
- `f` — Owned function of the resolved theme.

**Returns** — The viewport with a new paint rule. The content keeps its
own layout and style rules.

**Example — build keyed rows from a borrowed slice**

The two buttons, column and viewport form four nodes. The generator
finishes before the view leaves this function.

```some-lang
import view;
import /fmt as fmt;

enum Msg { Open(i64), Scrolled(f64) }

gen entries(ids: &[i64]) -> View<Msg> {
    for (id in ids) {
        yield button("Open").key(*id).on_press(Msg::Open(*id)).into_view();
    }
}

fn main() -> void {
    let ids = [7, 9];
    let list = column(entries(&ids[..])).spacing(6).into_view();
    let area = scrollable(move list).height(60)
        .style(|t| paint().background((*t).surface))
        .on_scroll(|y| Msg::Scrolled(y)).into_view();
    @(fmt::println) { area.root.span };
}
```

```output
4
```

## Content

### `Label` struct

Hold a passive leaf until the parent supplies its message type.

`struct Label { private root: Description; }`

The private root owns the content. Text selectors act on text labels.
Specify dimensions for images, video and drawing surfaces. The layout pass
does not open the source to discover its size.

### `text`

Copy a UTF-8 label.

`fn text(label: &[u8]) -> Label`

**Args**
- `label` — Borrowed UTF-8 bytes. A string literal is valid.

**Returns** — A text label with the inherited font size and foreground.

### `text_owned`

Transfer an owned string to a label.

`fn text_owned(value: str::String) -> Label`

**Args**
- `value` — String to consume, such as a formatted number.

**Returns** — A label that owns the string's byte storage.

### `decorative`

Omit the accessible node of a label whose parent already names the control.

`fn decorative(@label: Label) -> Label = .decorative`

**Args**
- `label` — Visible caption or decoration.

**Returns** — A label with unchanged layout and drawing. Give its parent
an [accessible name](#label_button).

### `size`

Set the text size.

`fn size(@v: Label, n: i64) -> Label = .size`

**Args**
- `v` — Text label.
- `n` — Font size from 1 through 4096. Zero selects the inherited size.

**Returns** — The label with the requested size.

### `bold`

Use bold text.

`fn bold(@v: Label) -> Label = .bold`

**Args**
- `v` — Text label.

**Returns** — The label with the bold flag set.

### `wrap`

Allow text to break across lines at its allocated width.

`fn wrap(@v: Label) -> Label = .wrap`

**Args**
- `v` — Text label in a width-constrained layout.

**Returns** — A label that can request more height after width assignment.
Without this selector, automatic line wrapping is off.

### `image`

Describe an image loaded by the backend.

`fn image(path: &[u8]) -> Label`

**Args**
- `path` — UTF-8 image path copied into the view.

**Returns** — A leaf that fits the source into the assigned rectangle
and preserves its aspect ratio.

**Failure** — Qt skips an unreadable image and reports
[resource error 21](platform/README.md#event-codes).

### `svg`

Display a static SVG document from memory.

`fn svg(source: &[u8]) -> Label`

**Args**
- `source` — A complete, self-contained UTF-8 SVG document. The label
  copies the bytes. Use `currentColor` in a fill or stroke to inherit
  the foreground color from the view.

**Returns** — A passive 20 by 20 label. Set `.width(n)` and `.height(n)`
to change the size. The renderer centers the SVG view box and preserves
its aspect ratio. Use an [icon button](controls/icons.md#icon_button) to
supply an accessible name and a press action.

**Failure** — The [Qt backend](qt/README.md#static-svg) reports
[resource error 21](platform/README.md#event-codes) if it cannot load the
drawing. The rest of the frame stays visible.

**Example — use the button color for an SVG outline**

```some-lang
import view;
import view/controls/icons as c;
import /fmt as fmt;

fn main() -> void {
    let arrow = svg(r#"<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2">
        <path d="M12 3V15M6 9L12 15L18 9M3 16V21H21V16"/>
    </svg>"#);
    let save = c::button_with_icon("Download", move arrow).on_press(1).into_view();
    @(fmt::println) { len(&save.bindings[..]) };
}
```

```output
1
```

### `svg_file`

Display a static SVG from a local file.

`fn svg_file(path: &[u8]) -> Label`

**Args**
- `path` — UTF-8 file path to copy. Qt resolves a relative path from
  the working directory when the renderer first needs the drawing.

**Returns** — A label with the same sizing and color rules as [`svg`](#svg).
If the file contents change at the same path, change the label's
[`.key(...)`](#key) to request a fresh load.

**Failure** — An unreadable file or invalid document produces the same
resource event as [`svg`](#svg).

**Example — describe a file-backed button**

Building the button copies the path. Only a rendering backend opens the file.

```some-lang
import view;
import view/controls/icons as c;
import /fmt as fmt;

fn main() -> void {
    let settings = c::icon_button("Settings", svg_file("icons/settings.svg"))
        .on_press(1).into_view();
    @(fmt::println) { len(&settings.bindings[..]) };
}
```

```output
1
```

### `video_surface`

Show the current frame of a media stream.

`fn video_surface(stream: u64) -> Label`

**Args**
- `stream` — Opaque ID from a live [media session](qt/media/).

**Returns** — A leaf that references the stream. Several leaves can share
a stream. Keep the session alive in the model. The surface draws no
video until the backend has a frame for that ID.

### `canvas`

Supply custom drawing without an input handler.

`fn canvas(draw: fn(&Drawing, &mut platform::Scene) -> void) -> Label`

**Args**
- `draw` — Owned callback. Use the borrowed drawing context and append
  balanced [drawing commands](platform/README.md#drawing-operations)
  to the scene. Keep neither borrow after the call.

**Returns** — A passive leaf clipped to its bounds. Each build supplies
the current callback. Copy model values into the callback when the model
borrow ends with the build. Use [`custom`](#custom) for retained state.

**Example — record a progress bar without opening a window**

Call the same function that the canvas uses with a known drawing area.
Three quarters of an 80-unit track gives a 60-unit fill.

```some-lang
import view;
import /fmt as fmt;

fn progress(d: &Drawing, scene: &mut platform::Scene) -> void {
    let @bar = (*d).bounds;
    bar.w = bar.w * 0.75;
    push(&mut (*scene).commands, platform::draw(1, bar, (*d).theme.accent));
}

fn main() -> void {
    let item: View<i64> = canvas(progress).width(80).height(8).into_view();
    if (!item.root.settings.box.clip || item.root.settings.box.hit) { abort(); }
    let r = platform::rect(0.0, 0.0, 80.0, 8.0);
    let d = Drawing { bounds: r, clip: r, theme: light_theme(), paint: paint(),
        focused: false, hovered: false, pressed: false };
    let @scene = platform::scene(1);
    progress(&d, &mut scene);
    @(fmt::println) { scene.commands[0].rect.w as i64 };
}
```

```output
60
```

## Buttons

### `Button` struct

Configure a single activation target.

`struct Button<M> { private view: View<M>; private message: Option<M>; }`

The private view owns the content. The optional message enables activation.

### `button`

Create a button from text or another view.

`interface<C, M> fn button(content: C) -> Button<M>;`

**Args**
- `content` — A borrowed UTF-8 slice to copy or an owned `View<M>`.
  A child view supplies visual content. It has no independent interaction
  or focus inside the button.

**Returns** — A centered button. The default theme gives it 9 units of
vertical padding, 16 of horizontal padding and radius 9. See
[density](styles.md#set_density) and [corner radius](styles.md#set_button_radius).
Add [`.on_press`](#on_press) to enable it.

### `label_button`

Name a button for accessibility.

`fn label_button<M>(@v: Button<M>, label: &[u8]) -> Button<M> = .label`

**Args**
- `v` — Button to name.
- `label` — UTF-8 name to copy.

**Returns** — A button with the new accessible name. For a text-only
button the name is also the displayed text.

### `CheckRole`

Choose the meaning of a button with a checked state.

`enum CheckRole { Checkbox, Radio, Switch }`

- `Checkbox` — Independent selection.
- `Radio` — Choice from a set. The model owns the selected key.
- `Switch` — Setting that takes effect immediately.

### `checkable`

Report the checked state of a button to accessibility clients.

`fn checkable<M>(@b: Button<M>, role: CheckRole, checked: bool) -> Button<M> = .checkable`

**Args**
- `b` — Button with a label or custom content.
- `role` — [Choice type](#checkrole).
- `checked` — Current model state.

**Returns** — A button that retains its usual activation and focus
behavior. The application supplies its appearance and handles activation.
The [form controls](controls/forms.md) supply standard indicators.

**Example — Name a checkable button once**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let caption: View<i64> = text("On").decorative().into_view();
    let action = button(move caption).label("Notifications")
        .checkable(CheckRole::Switch, true).on_press(1).into_view();
    @(fmt::println) { action.root.checked };
}
```

```output
true
```

### `on_press`

Bind a message to a completed activation.

`fn on_press<M>(@b: Button<M>, msg: M) -> Button<M> = .on_press`

**Args**
- `b` — Button to enable.
- `msg` — Owned message. A repeated selector replaces the earlier message.

**Returns** — The configured button. A release inside the captured button,
keyboard activation or an accessibility action consumes the message.
The application rebuild supplies a fresh binding.

### `button_style`

Select paint for each button status.

`fn button_style<M>(@b: Button<M>, f: fn(&Theme, ButtonStatus) -> Paint) -> Button<M> = .style`

**Args**
- `b` — Button to style.
- `f` — Owned function of the resolved theme and status. See
  [`primary`](styles.md#primary) and [`secondary`](styles.md#secondary).

**Returns** — A button with the new rule. Explicit paint selectors win
over the rule. The rule does not change the button's padding.

## Editing

### `Field` struct

Configure a single-line text editor.

`struct Field<M> { private view: View<M>; private change: Option<fn(str::String) -> M>; private submit: Option<M>; }`

The field owns the placeholder, committed value, edit handler and optional submit message.
The mounted node retains the caret, selection, composition and horizontal offset.
Left and Right move the caret in visual order. Hold Shift to extend the
selection. Either arrow alone collapses a selection toward that side.
Backspace and Delete remove the previous or next logical character when
the selection is empty. Qt keeps grapheme clusters together. A selection
can highlight several separate parts of a bidirectional line. Preedit
underlines the proposed text and leaves the committed value unchanged.

### `text_input`

Describe the editor from the current model value.

`fn text_input<M>(placeholder: &[u8], value: &[u8]) -> Field<M>`

**Args**
- `placeholder` — UTF-8 cue and accessible name. The field shows the cue
  when both the value and the composition are empty.
- `value` — Current committed UTF-8 text.

**Returns** — A field with copies of both slices. It fills the available
width, requests at least 72 units and clips the text. It remains disabled
until [`.on_input`](#on_input) supplies a handler.

### `secure`

Mask a single-line field for password entry.

`fn secure<M>(@field: Field<M>) -> Field<M> = .secure`

**Args**
- `field` — Field to consume. Use a public placeholder such as `"Password"`.

**Returns** — The field with its value and preedit masked. Each
[extended grapheme cluster](https://www.unicode.org/reports/tr29/tr29-45.html#Grapheme_Cluster_Boundary_Rules)
occupies one bullet (U+2022). The renderer, text measurement and
accessibility snapshot receive the masked text. The caret, selection
and deletion operate on whole clusters. Qt disables Copy and Cut.
Paste and [submission](#on_submit) remain available.

Calling `.secure()` again keeps the same mask. Switching between secure
and ordinary fields creates a new mounted identity. This clears focus,
the selection and preedit. Use [`.request_focus(...)`](#request_focus)
when the replacement should take focus.

The mask reveals the cluster count. The application model, field storage,
incoming input events and [`.on_input(...)`](#on_input) still contain
the original text. Avoid logging these values. Masking provides no
encryption or guarantee of memory erasure.

**Failure** — Invalid UTF-8 in the initial value aborts construction.

**Example — mask two clusters**

The base letter and its combining accent form one cluster. The emoji
forms the second. The displayed value contains two three-byte bullets.
See the [editing test](tests/password.lang) and
[Qt test](../../examples/gui/tests/password.lang).

```some-lang
import view;
import /fmt as fmt;
import /string as str;

enum Msg { Edit(str::String), Submit }

fn main() -> void {
    let sample: Array<u8> = [101, 0xcc, 0x81, 0xf0, 0x9f, 0x9a, 0x80];
    let field = text_input("Password", &sample[..]).secure()
        .on_input(|s| Msg::Edit(move s)).on_submit(Msg::Submit).into_view();
    @(fmt::println) { len(&field.root.value[..]) };
}
```

```output
6
```

### `on_input`

Convert an edit to a message.

`fn on_input<M>(@field: Field<M>, f: fn(str::String) -> M) -> Field<M> = .on_input`

**Args**
- `field` — Editor to enable.
- `f` — Owned function that consumes the complete proposed value.

**Returns** — The field with the new binding. Update the model with the
accepted value before rebuilding. Preedit stays local until commitment.
The editor removes CR, LF, U+0085, U+2028 and U+2029 from inserted and
preedit text. The preedit caret follows the retained characters.

### `on_submit`

Send a message when the user presses Enter in a single-line field.

`fn on_submit<M>(@field: Field<M>, message: M) -> Field<M> = .on_submit`

**Args**
- `field` — A field with an [input handler](#on_input).
- `message` — The message to move on submission.

**Returns** — The field with a submit action. Key repeats do not submit
again. A submit action alone does not enable editing.

**Example — map a form to the parent message type**

The row contains an editor and a button with a label. Mapping preserves
all four nodes.

```some-lang
import view;
import /string as str;
import /fmt as fmt;

enum Form { Edit(str::String), Save }
enum Msg { Changed(Form) }

fn main() -> void {
    let field = text_input("Name", "").on_input(|s| Form::Edit(move s)).on_submit(Form::Save).into_view();
    let save = button(text("Save").bold().into_view())
        .label("Save").on_press(Form::Save).style(secondary).into_view();
    let form = row([move field, move save]).spacing(8).into_view();
    let item = (move form).map(|action| Msg::Changed(move action));
    @(fmt::println) { item.root.span };
}
```

```output
4
```

## Continuous text

### `TextEditor` struct

Configure one scrollable plain text viewport.

`struct TextEditor<M> { private view: View<M>; private changed: Option<M>; }`

The view owns a [buffer handle](document.md#buffer-struct). The optional
message reports a committed change. The mounted control owns the scroll
position, drag state, preferred column and input method preedit.

### `text_editor`

Edit a whole document through one selection.

`fn text_editor<M>(label: &[u8], buffer: &document::Buffer) -> TextEditor<M>`

**Args**
- `label` — UTF-8 accessible name. The label does not appear in the text.
- `buffer` — Application-owned [`document::Buffer`](document.md#buffer-struct).
  Use a different buffer ID when replacing the document.

**Returns** — An editable viewport that fills the available space. Set a
bounded height. The default minimum size is 72 by 42 logical units.
The editor wraps at the available width and measures visible paragraphs.
The application can use [`try_with`](../../std/sync/README.md#try_with)
to inspect the document between events. Release every claim before
returning to the UI loop. A claim that blocks layout fails the run.

Enter inserts a hard break. Backspace at the start of a paragraph joins
it to the preceding paragraph. Up and Down retain the preferred horizontal
position across short lines. Home and End use visual lines. Page Up and
Page Down move by a viewport less one line. Shift extends a selection.
Double-click selects a word. Triple-click selects a visual line. Drag
past an edge to scroll. The platform supplies cut, copy, paste, undo and redo.
Preedit temporarily replaces the selection on screen. The document keeps
the committed text until the input method submits an edit.

### `on_edit`

Notify the application after an edit changes the document.

`fn on_edit<M>(@editor: TextEditor<M>, message: M) -> TextEditor<M> = .on_edit`

**Args**
- `editor` — Editor to observe.
- `message` — Owned message to deliver once per change.

**Returns** — The configured editor. Insertion, deletion, undo and redo
can send the message. Selection, scrolling and preedit do not send it.
The control updates the document before delivery. The application can
read [`last_change`](document.md#last_change) or [`modified`](document.md#modified)
without copying the text. Omit this selector to edit locally.

### `editor_size`

Set the editor's font size.

`fn editor_size<M>(@v: TextEditor<M>, n: i64) -> TextEditor<M> = .size`

**Args**
- `v` — Editor to configure.
- `n` — Font size in logical units. Use a positive size up to 4096.

**Returns** — The editor with the given font size. The default follows the theme.

### `editor_wrap`

Control automatic line breaks.

`fn editor_wrap<M>(@editor: TextEditor<M>, enabled: bool) -> TextEditor<M> = .word_wrap`

**Args**
- `editor` — Editor to configure.
- `enabled` — True by default. Use false for horizontal scrolling.

**Returns** — The editor with the new wrapping policy. The policy preserves
all hard breaks, byte offsets and undo history.

### `read_only`

Allow selection and copying without editing.

`fn read_only<M>(@editor: TextEditor<M>) -> TextEditor<M> = .read_only`

**Args**
- `editor` — Editor to protect.

**Returns** — A focusable editor that rejects changes from typing, input
methods, undo, redo, cut, paste and accessibility actions. The application
can still update the document.

### `accept_tab`

Insert a tab character when the user presses Tab.

`fn accept_tab<M>(@editor: TextEditor<M>) -> TextEditor<M> = .accept_tab`

**Args**
- `editor` — Editor to configure.

**Returns** — The editor with tab insertion enabled. Use Shift+Tab to
move focus back. The default Tab behavior moves focus forward.

### Example — Insert a paragraph break

This script starts at byte zero. End reaches the end of the first visual
line. Enter inserts a break before the original hard break.

```some-lang
import view;
import view/headless as h;
import /sync;
import /unwrap;
import /fmt/raw as out;

fn boot() -> document::Buffer {
    document::buffer(1, document::from("First\nLast").unwrap())
}
fn update(b: &mut document::Buffer, changed: bool) -> void {}
fn screen(b: &document::Buffer) -> View<bool> {
    text_editor("Notes", b).on_edit(true).size(16).request_focus(1)
        .word_wrap(true).into_view()
}
fn main() -> void {
    let backend = h::backend([h::key(7, 10, 0), h::key(7, 2, 0), h::commit("Middle")]);
    let b = application(boot, update, screen).size(240, 120).run_model(&backend).unwrap();
    let result = b.data.try_with(document::serialize).unwrap();
    out::write_bytes(&result[..]);
    out::write_bytes("\n");
}
```

```output
First
Middle
Last
```

### Example — Configure an editor and a read-only view

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let b = document::buffer(1, document::empty());
    let source: View<bool> = text_editor("Source", &b).word_wrap(false).accept_tab().into_view();
    let preview: View<bool> = text_editor("Preview", &b).read_only().into_view();
    let pair = row([move source, move preview]).into_view();
    @(fmt::println) { pair.root.span };
}
```

```output
3
```

## Custom controls

### `Custom` struct

Build a control with typed state, props and events.

```text
struct Custom<S: Widget<P = _, E = _>, M> {
    widget: Instance<S>;
    private view: View<M>;
    private listener: Option<fn(E) -> M>;
}
```

- `widget` — [Initial state, current props and callbacks](widget.md#instance-struct).
- `view` — Layout settings, accessible name and optional children.
- `listener` — Optional function that converts an event `E` to a message `M`.

Apply [`.children(...)`](custom_layout.md#custom_children) and
[`.on_event(...)`](#custom_event) in either order. Finish with
[`.into_view()`](#custom_view).

### `custom`

Supply the initial state and current props of a custom widget.

`fn custom<S: Widget<P = _, E = _>, M>(label: &[u8], state: S, props: P) -> Custom<S, M>`

**Args**
- `label` — UTF-8 accessible name to copy.
- `state` — Initial [widget state](widget.md#widget-interface) for a new mount.
  Its type determines the props and event types.
- `props` — Owned inputs for this build.

**Returns** — A hit target with the group role. A [compatible rebuild](widget.md#mount-and-refresh)
keeps the old state and uses the new props and callbacks.

### `Role`

Describe a node to accessibility clients.

`enum Role { None, Label, Button, Field, Group, Slider, Checkbox, Radio, Switch, Progress }`

`None` omits the node. `Group` is the default for custom controls.
`Slider` accepts [value requests](widget.md#valueaction). `Progress` reports
a value without taking focus. View converts the role to a
[platform semantic node](platform/README.md#semantic-struct) when recording the scene.

### `custom_role`

Change the semantic role of a custom control.

`fn custom_role<S: Widget<P = _, E = _>, M>(@c: Custom<S, M>, role: Role) -> Custom<S, M> = .role`

**Args**
- `c` — Custom control.
- `role` — [Semantic role](#role). Use `Role::None` to omit the semantic node.

**Returns** — The control with the supplied role. `Role::Slider` and
`Role::Progress` preserve a configured range. Other roles remove it. A progress
bar takes no pointer input or focus.

### `custom_range`

Expose the control as a slider with a range in its own units.

`fn custom_range<S: Widget<P = _, E = _>, M>(@c: Custom<S, M>, read: fn(&Drawing, &P) -> platform::ValueRange) -> Custom<S, M> = .range`

**Args**
- `c` — Custom control.
- `read` — Return a [range](platform/README.md#valuerange-struct)
  for the final drawing bounds and current props. The step must be
  positive. Keep the current value between the two endpoints.

**Returns** — A slider builder. Equal endpoints disable the control.
The runtime skips it during Tab traversal and cancels a captured drag
when that frame reaches the window. Match `Phase::Key(key)` for keyboard
navigation and `Phase::Value(action)` for [value requests](widget.md#valueaction).
See the [timeline](controls/timeline.lang) and [scrollbar](controls/scrollbar.lang).

**Example — handle keyboard and accessibility requests in seconds**

```some-lang
import view;
import /fmt as fmt;
import /math as math;

struct Position {}
impl interact<f64, f64>(s: &mut Position, seconds: &f64, input: &Interaction) {
    let @reply = idle::<f64>();
    let next = match ((*input).phase) {
        Phase::Key(Key::Left) => *seconds - 5.0,
        Phase::Key(Key::Right) => *seconds + 5.0,
        Phase::Value(ValueAction::Set(value)) => value,
        Phase::Value(ValueAction::Increment) => *seconds + 5.0,
        Phase::Value(ValueAction::Decrement) => *seconds - 5.0,
        _ => { return move reply; },
    };
    if (math::is_finite(next)) { reply.event = Option::Some(math::clamp(next, 0.0, 60.0)); }
    move reply
}
impl draw_widget<f64>(s: &mut Position, seconds: &f64, d: &Drawing, scene: &mut platform::Scene) {}

fn read(d: &Drawing, seconds: &f64) -> platform::ValueRange {
    platform::ValueRange { minimum: 0.0, maximum: 60.0,
        current: *seconds, step: 5.0 }
}

fn main() -> void {
    let @slider = custom::<Position, f64>("Position", Position {}, 12.0)
        .range(read).width(240).height(32);
    let input = Interaction { phase: Phase::Value(ValueAction::Increment),
        bounds: platform::rect(0.0, 0.0, 240.0, 32.0), input: widget_input(),
        inside: true, region: Option::None, displayed_range: platform::no_range(),
        focused: true, reduced_motion: false };
    let reply = interact(&mut slider.widget.state, &slider.widget.props, &input);
    let view = (move slider).into_view();
    if (view.root.role != Role::Slider) { abort(); }
    match (reply.event) {
        Option::Some(value) => { @(fmt::println) { value as i64 }; },
        _ => abort(),
    }
}
```

```output
17
```

### `custom_regions`

Replace whole-control hit testing with local targets.

`fn custom_regions<S: Widget<P = _, E = _>, M>(@c: Custom<S, M>, prepare: fn(platform::Rect, platform::Rect, &P) -> Array<Region>) -> Custom<S, M> = .regions`

**Args**
- `c` — Custom control.
- `prepare` — Receive the final bounds, clip rectangle and current props.
  Return [regions](widget.md#region-struct) in paint order. Use the same
  coordinate system as `draw_widget`. Include only the visible targets.

**Returns** — A control whose regions belong to the submitted frame.
The last matching region wins. A gap passes input to the layers below.
The [palette](controls/README.md#color-palette) uses this feature.
See the [example with two named regions](widget.md#name_region).

**Errors** — A repeated key in one control fails the run with
`RunError::View(BuildError::DuplicateKey(key))` before submission.

### `custom_event`

Convert a widget event to an application message.

`fn custom_event<S: Widget<P = _, E = _>, M>(@c: Custom<S, M>, f: fn(E) -> M) -> Custom<S, M> = .on_event`

**Args**
- `c` — Custom control.
- `f` — Owned function that takes one event of the type declared by the widget.

**Returns** — The control with the supplied binding. Without a handler the
widget can still update its local state and request drawing. An event
can own a value that has no `Copy` or `Clone` implementation.

**Example — map palette events to editor messages**

```some-lang
import view;
import view/controls/palette as colors;
import /fmt as fmt;

enum Msg { Choose(i64), Move(i64, i64) }

fn main() -> void {
    let items = colors::swatches();
    let grid = colors::palette(&items[..], 4).on_event(|event| match (event) {
        colors::PaletteEvent::Select(key) => Msg::Choose(key),
        colors::PaletteEvent::Reorder(a, b) => Msg::Move(a, b),
    }).into_view();
    @(fmt::println) { grid.root.bound };
}
```

```output
true
```

## Geometry

Use [lengths](layout.md#length) for sizing. The root takes the viewport.
Child dimensions include padding. Negative values select defaults only
where the selector explicitly permits them.

### `width`

Choose the outer width.

`fn width<W: Builder, D: Dimension>(@w: W, n: D) -> W = .width`

**Args**
- `w` — Target builder or view.
- `n` — [Dimension](#dimension-interface). Most controls default to `Auto`.

**Returns** — The same builder type with its width set.

### `height`

Choose the outer height.

`fn height<W: Builder, D: Dimension>(@w: W, n: D) -> W = .height`

**Args**
- `w` — Target builder or view.
- `n` — [Dimension](#dimension-interface). The default is `Auto`.

**Returns** — The same builder type with its height set.

### `padding`

Set the space inside all four edges.

`fn padding<W: Builder, D: Padding>(@w: W, n: D) -> W = .padding`

**Args**
- `w` — Target builder or view.
- `n` — Nonnegative [padding](#padding-interface). Use an integer for
  all sides, `[vertical, horizontal]` for opposite pairs or `layout::Edges`.

**Returns** — The builder with all four padding values replaced.

**Failure** — An array with a length other than two aborts the call.

### `constraints`

Limit the outer size during allocation.

`fn constraints<W: Builder>(@w: W, min_w: f64, min_h: f64, max_w: f64, max_h: f64) -> W = .constraints`

**Args**
- `w` — Target builder or view.
- `min_w` — Minimum width. The usual default is zero.
- `min_h` — Minimum height. The default is zero.
- `max_w` — Maximum width. A negative value removes the limit.
- `max_h` — Maximum height. A negative value removes the limit.

**Returns** — The builder with all four limits replaced. A minimum
takes priority over a smaller maximum.

### `flex`

Choose how a child shares space along the parent layout's main axis.

`fn flex<W: Builder>(@w: W, grow: f64, shrink: f64, basis: f64) -> W = .flex`

**Args**
- `w` — Child builder or view.
- `grow` — Weight for dividing surplus space.
- `shrink` — Weight multiplied by the basis when dividing a deficit.
- `basis` — Starting main-axis size before space distribution.

**Returns** — The updated child. A negative argument selects the
[default for the length](layout.md#length). Zero disables that weight
or sets a zero basis.

### `insets`

Position a child relative to its parent's content area.

`fn insets<W: Builder>(@w: W, e: layout::Edges) -> W = .insets`

**Args**
- `w` — Child builder or view.
- `e` — [Four edge distances](layout.md#edges-struct). Negative means unset.

**Returns** — The child with new insets. Any set edge removes the child
from normal flow. Opposing edges set the available span before limits apply.

### `inset_top`

Set the distance from the parent's top content edge.

`fn inset_top<W: Builder>(@w: W, n: i64) -> W = .inset_top`

**Args**
- `w` — Child builder or view.
- `n` — Top distance. Negative clears this edge.

**Returns** — The child with the other three insets unchanged.

### `inset_horizontal`

Set equal distances from the parent's left and right content edges.

`fn inset_horizontal<W: Builder>(@w: W, n: i64) -> W = .inset_horizontal`

**Args**
- `w` — Child builder or view.
- `n` — Horizontal distance. Negative clears both edges.

**Returns** — The child with the vertical insets unchanged.

## Appearance

### `local_theme`

Set a theme patch for a logical subtree.

`fn local_theme<W: Builder>(@w: W, t: Theme) -> W = .theme`

**Args**
- `w` — Root of the subtree.
- `t` — [Theme](styles.md#theme-struct) or partial patch.

**Returns** — The builder with its local patch replaced. Use
[`inherit_theme`](styles.md#inherit_theme) to combine patches first.

### `layout_style`

Choose the paint of a layout box.

`fn layout_style<M>(@b: Layout<M>, f: fn(&Theme) -> Paint) -> Layout<M> = .style`

**Args**
- `b` — Layout with a box to paint.
- `f` — Owned function of the resolved theme.

**Returns** — A layout with the new rule. Direct paint selectors have
[priority](styles.md#resolution-order) over the rule.

### `fill`

Set a background color on the builder.

`fn fill<W: Builder>(@w: W, c: u32) -> W = .fill`

**Args**
- `w` — Target builder or view.
- `c` — Packed fill color. Zero clears the fill.

**Returns** — The builder with an explicit background.

### `foreground`

Set the foreground color that children can inherit.

`fn foreground<W: Builder>(@w: W, c: u32) -> W = .foreground`

**Args**
- `w` — Target builder or view.
- `c` — Packed foreground color.

**Returns** — The builder with an explicit text color.

### `rounded`

Round the paint and hit shape.

`fn rounded<W: Builder>(@w: W, n: i64) -> W = .rounded`

**Args**
- `w` — Target builder or view.
- `n` — Nonnegative corner radius. Zero gives square corners.

**Returns** — The builder with matching paint and geometry radii.
Add [`.clip()`](#clip) to constrain children to this shape.

### `clip`

Restrict drawing and input to a box.

`fn clip<W: Builder>(@w: W) -> W = .clip`

**Args**
- `w` — Builder or view whose bounds define the clip.

**Returns** — The builder with clipping enabled. A popup can escape
this clip through the [overlay pass](#popover).

### `opacity`

Set the opacity of the complete subtree.

`fn opacity<W: Builder>(@w: W, value: f64) -> W = .opacity`

**Args**
- `w` — Root of the group.
- `value` — Opacity from 0 through 1. The default is 1.

**Returns** — The builder with group opacity. Zero still reserves space
and permits input. Remove the subtree to remove its controls.

### `mask`

Vary group opacity or filter strength across a rectangle.

`interface<W> fn mask(w: W, alpha: fn(f64, f64) -> f64) -> W = .mask`

**Args**
- `w` — A builder, a finished view or an [effect](effects.md#effect-struct).
- `alpha` — A function of local `x` and `y` in the unit square. Return a
  finite value from zero through one. The top left is `(0, 0)`.

**Returns** — The same receiver type. On a builder, the mask multiplies
the opacity of the composed subtree. It hides pixels outside the box.
On a convolution, the mask mixes the original and filtered colors.
Zero keeps the original pixel. One selects the filtered pixel.
Applying a mask to an effect replaces the previous mask on that effect.

The call samples the function on a 33 by 33 grid and releases its captures.
For a custom grid, see [`mask_grid`](effects.md#mask_grid).
Masking does not change layout or input bounds.

**Failure** — A sample outside the accepted range aborts the call.

### `filter`

Filter the element and its descendants as one image.

`fn filter<W: Builder>(@w: W, effect: fx::Effect) -> W = .filter`

**Args**
- `w` — The root of the group.
- `effect` — An owned kernel or opacity mask from
  [`view/effects`](effects.md). The view keeps the samples until replacement.

**Returns** — The builder with the effect appended. Content filters run
in declaration order. An unmasked convolution can spread color past the
box. Apply a clip on the parent to contain the result.

### `backdrop_filter`

Filter previously drawn pixels before painting this element.

`fn backdrop_filter<W: Builder>(@w: W, effect: fx::Effect) -> W = .backdrop_filter`

**Args**
- `w` — A builder or view that defines the rounded output area.
- `effect` — An owned convolution, optionally with a strength mask.

**Returns** — The builder with the backdrop filter appended. Backdrop
filters run in declaration order before the fill and content. Use a
translucent fill to keep the result visible. The nearest isolated group
limits which pixels the filter can sample. To fade the filter while
keeping text sharp, attach [`.mask`](#mask) to the kernel.

**Failure** — Passing a mask without a kernel aborts the call. Both
filter selectors use the [renderer limits](platform/README.md#drawing-operations).

### `blur`

Blur the layout and its enclosed content together.

`fn blur<M>(v: Layout<M>, n: i64) -> Layout<M> = .blur`

**Args**
- `v` — Layout to isolate.
- `n` — Nonnegative Gaussian standard deviation. Zero disables the effect.

**Returns** — For positive `n`, the result of `.filter(fx::gaussian(n as f64))`.
Zero leaves the layout unchanged.

### `backdrop_blur`

Blur earlier pixels behind a layout before painting its own content.

`fn backdrop_blur<M>(v: Layout<M>, n: i64) -> Layout<M> = .backdrop_blur`

**Args**
- `v` — Layout that defines the output shape.
- `n` — Nonnegative Gaussian standard deviation. Zero disables the effect.

**Returns** — For positive `n`, the result of
`.backdrop_filter(fx::gaussian(n as f64))`. Zero leaves the layout unchanged.

**Example — place a toolbar above scrolling content**

The stack owns two subtrees of two nodes each. The toolbar intercepts
presses inside its box, including the space around its text.

```some-lang
import view;
import view/effects as fx;
import /fmt as fmt;

fn main() -> void {
    let body: View<i64> = scrollable(text("Document").wrap().into_view())
        .height(layout::Length::Fill).into_view();
    let bar: View<i64> = container(text("Tools").size(14).into_view())
        .padding([8, 12]).inset_top(8).inset_horizontal(12)
        .rounded(10).clip().backdrop_filter(fx::gaussian(6.0)).fill(0x66ffffff)
        .block_input().into_view();
    let panel = stack([move body, move bar]).into_view();
    @(fmt::println) { panel.root.span };
}
```

```output
5
```

## Pages

### `CarouselOptions` struct

Set the local page timer and slide duration.

`struct CarouselOptions { interval: u32; duration: u32; }`

- `interval` — Milliseconds between advances. Zero disables automatic advance.
- `duration` — Milliseconds for a slide. Zero switches pages immediately.

### `CarouselProps` struct

Store the carousel settings and the optional model selection for this build.

`struct CarouselProps { options: CarouselOptions; selected: Option<i64>; }`

- `options` — Timing and transition durations in milliseconds.
- `selected` — Page key for a controlled carousel. `None` lets the carousel
  keep its own selection.

### `carousel_options`

Create the default timer and transition settings.

`fn carousel_options() -> CarouselOptions`

**Returns** — A 5000 ms interval and a 260 ms slide.

### `interval_ms`

Set the automatic advance period.

`fn interval_ms(@options: CarouselOptions, n: u32) -> CarouselOptions = .interval_ms`

**Args**
- `options` — Current settings.
- `n` — Interval in milliseconds. Use zero for manual changes only.

**Returns** — Options with the new period. Changing the period resets
the pending timer.

### `Transition` enum

Choose how the visible page changes.

`enum Transition { Instant, Slide }`

- `Instant` — Switch immediately.
- `Slide` — Move the old and new pages horizontally over 260 ms.

### `transition`

Choose a standard transition duration.

`fn transition(@options: CarouselOptions, kind: Transition) -> CarouselOptions = .transition`

**Args**
- `options` — Current settings.
- `kind` — Immediate switch or slide.

**Returns** — Options with the selected duration. Reduced motion makes
the effective duration zero.

### `carousel`

Keep one active page in a clipped stack.

`fn carousel<M>(options: CarouselOptions, pages: Array<View<M>>) -> Layout<M>`

**Args**
- `options` — Timing settings.
- `pages` — Owned pages in display order. Assign a key to each page
  when the application can reorder them.

**Returns** — A layout that stretches automatic page dimensions. The
first page starts active. Selection follows a surviving page identity.
If the selected page disappears, the first remaining page becomes active.
A horizontal swipe can advance or reverse the selection. With fewer than
two pages the timer stays off. During a slide only the selected page can
receive input, focus and accessibility actions.

### `selected_carousel`

Display the page that the application selects by key.

`fn selected_carousel<M>(options: CarouselOptions, pages: Array<View<M>>, selected: i64, on_change: fn(i64) -> M) -> Layout<M>`

**Args**
- `options` — The same timing settings as [`carousel`](#carousel).
- `pages` — Owned pages in display order. Give each direct child a unique [key](#key).
- `selected` — Page key from the model. Zero and negative keys are valid.
- `on_change` — Owned callback that converts a proposed key to a message.

**Returns** — A carousel that reads the model key on every build. If the
key is absent, the first page appears until the key returns or the model
selects another key. An empty carousel shows no page. Rebuilding, reordering
and removing pages do not send messages.

A timer or a swipe requests the adjacent page. The ends wrap. Store the
proposed key in the model to accept the request. Keep the old key to ignore
it. Either choice starts a new interval. Other builds keep the deadline
while the selected page and interval stay the same. With fewer than two
pages the carousel sends no requests.

A swipe uses the page order at pointer down. A page change or removal of
the target can cancel the swipe. Focus follows the new page after
presentation. [`.map`](#map) converts page requests and child messages.

**Errors** — An unkeyed page produces `BuildError::InvalidTree`. Repeated
keys produce `BuildError::DuplicateKey`. Validation precedes the tree update.

**Example — accept a swipe**

The model stores the selected key. A left swipe requests the next page.

```some-lang
import view;
import view/headless as h;
import /fmt as fmt;
import /unwrap;

fn boot() -> i64 { 7 }
fn update(selected: &mut i64, proposed: i64) -> void { *selected = proposed; }
fn screen(selected: &i64) -> View<i64> {
    let options = carousel_options().interval_ms(0).transition(Transition::Instant);
    selected_carousel(options, [
        text("First").key(7).into_view(),
        text("Second").key(9).into_view(),
    ], *selected, |key| key).into_view()
}

fn main() -> void {
    let b = h::backend([h::pointer(4, 120.0, 30.0), h::pointer(5, 20.0, 30.0)]);
    let last = application(boot, update, screen).size(160, 60).run_model(&b).unwrap();
    @(fmt::println) { last };
}
```

```output
9
```

## Overlays

### `dialog`

Center a modal panel over the window.

`fn dialog<M>(body: View<M>, panel: View<M>, cancel: M) -> View<M>`

**Args**
- `body` — View to dim while the dialog is open.
- `panel` — Dialog content. The window bounds constrain the panel.
- `cancel` — Message for Escape or a press outside the panel.

**Returns** — A stack that directs input to the panel. Return
`stack([move body]).into_view()` when the dialog closes to preserve the
logical parent of the body. Each modal layer remembers its own opener.
If a menu and its dialog close together, focus returns to the control
that opened the dialog when that control still accepts focus.

**Example — Confirm a change**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let body = text("Draft").into_view();
    let panel = button("Apply").on_press(true).into_view();
    let result = dialog(move body, move panel, false);
    @(fmt::println) { result.root.span };
}
```

```output
4
```

### `tooltip`

Show a short explanation when the pointer or keyboard focus enters a view.

`fn tooltip<M>(anchor: View<M>, hint: &[u8]) -> View<M> = .tooltip`

**Args**
- `anchor` — Owned view. A passive label can also show a pointer hint.
- `hint` — UTF-8 text to copy.

**Returns** — A stack with the anchor and a passive text overlay. The hint
wraps within 280 logical units and can escape a scroll clip. It follows
the anchor and stays inside the window. An anchor press, Escape or loss
of the active pointer or focus hides the hint. The hint adds no tab
stop and consumes no click. Supply the control's accessible name separately.

**Example — explain a button**

```some-lang
import view;
import /fmt/raw as out;

fn main() -> void {
    let button = button("Reset").on_press(1).into_view().tooltip("Restore defaults");
    out::write_i64(len(&button.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
1
```

### `Popover` struct

Pair a visible anchor with a popup in the window overlay.

`struct Popover<M> { private anchor: View<M>; private popup: View<M>; private dismiss: Option<M>; private region: Option<i64>; private match_width: bool; }`

The private fields own the two views, optional dismissal message, region key and width policy.
Configure the individual views before constructing the popover.

### `popover`

Open a popup while retaining its anchor in normal flow.

`fn popover<M>(anchor: View<M>, popup: View<M>) -> Popover<M>`

**Args**
- `anchor` — Owned view that determines the group's normal size.
- `popup` — Owned view measured against the window.

**Returns** — A popover builder. The popup opens below the anchor when
space permits. It can move above the anchor and stays within the window.
If aligning the left edges causes overflow, the popup aligns its right
edge with the anchor when space permits.
Use `stack([move anchor])` for the closed state to keep the same logical
parent and anchor position.

### `match_width`

Fit the popup to its anchor's measured width.

`fn match_width<M>(@v: Popover<M>) -> Popover<M> = .match_width`

**Args**
- `v` — Open popover with an anchor that occupies a layout box.

**Returns** — A popover that uses the anchor's width up to the window
width. The content can stretch or shrink before text wrapping. A fixed
child width or minimum can still cause overflow. The region key affects
placement only. By default, a popover uses its content's natural width.

**Example — line up a menu with its trigger**

```some-lang
import view;
import /fmt/raw as out;

fn main() -> void {
    let trigger = button("Files").width(180).on_press(1).into_view();
    let open = button("Open").on_press(2).into_view();
    let menu = popover(move trigger, move open).match_width().on_dismiss(3).into_view();
    out::write_i64(len(&menu.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
3
```

### `anchor_region`

Position the popup relative to one region of its anchor control.

`fn anchor_region<M>(@v: Popover<M>, key: i64) -> Popover<M> = .anchor_region`

**Args**
- `v` — Popover whose anchor is a [custom control](#custom).
- `key` — Local key returned by the anchor's [region callback](#custom_regions).

**Returns** — A popover that follows the region after layout or reordering.
If the key is absent, the runtime uses the whole anchor box. The popup
keeps its own clip and can extend outside the anchor's viewport.

**Example — attach a popup to the right edge**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let strip = custom::<ButtonState, i64>("Tools", button_state(), ())
        .regions(|r, clip, props| [
            region(42, platform::rect(r.x + r.w - 32.0, r.y, 32.0, r.h), 4.0),
        ]).width(160).height(32).into_view();
    let close = button("Close").on_press(1).into_view();
    let popup = popover(move strip, move close).anchor_region(42).into_view();
    @(fmt::println) { popup.root.span };
}
```

```output
4
```

### `on_dismiss`

Trap input in the popup and bind its dismissal action.

`fn on_dismiss<M>(@v: Popover<M>, msg: M) -> Popover<M> = .on_dismiss`

**Args**
- `v` — Open popover.
- `msg` — Owned message for Escape or an outside pointer press.

**Returns** — A modal popover. The outside press cannot activate a lower
control. Close the popup in the model when handling the message. Focus
can return to a surviving anchor after presentation. Without this binding
the popup does not restrict input to its own subtree.

**Example — put a choice above a paused carousel**

The stack, carousel, two pages, overlay and close button form six nodes.

```some-lang
import view;
import /fmt as fmt;

enum Msg { Close }

fn main() -> void {
    let timing = carousel_options().interval_ms(0).transition(Transition::Instant);
    let pages: View<Msg> = carousel(timing, [
        text("First").key(1).into_view(),
        text("Second").key(2).into_view(),
    ]).height(100).into_view();
    let close = button("Close").on_press(Msg::Close).into_view();
    let menu = popover(move pages, move close).on_dismiss(Msg::Close).into_view();
    @(fmt::println) { menu.root.span };
}
```

```output
6
```

## Generic builders

### `Builder`

Accept any receiver that exposes root settings.

`interface Builder = configure;`

The library implements the operation for `Label`, `Layout<M>`, `Scroll<M>`,
`Button<M>`, `Field<M>`, `TextEditor<M>`, `Custom<S, M>` and `View<M>`. Convert a `Popover<M>` to a view
before using common selectors.

### `configure`

Borrow the root settings of a builder.

`interface<W> fn configure(w: &mut W) -> &mut Settings;`

**Args**
- `w` — Exclusive borrow of a builder.

**Returns** — An exclusive borrow tied to `w`. Release the borrow before
moving the builder into another selector.

### `Dimension` interface

Accept a fixed length or a layout sizing rule.

`interface Dimension = dimension;`

Implement [`dimension`](#dimension) to supply another input type.

### `dimension`

Convert a sizing argument to a layout length.

`interface<T> fn dimension(value: T) -> layout::Length;`

**Args**
- `value` — Nonnegative `i64` or `f64` distance, or a `layout::Length`.

**Returns** — `Fixed` for a number. A length passes through unchanged.

### `Padding` interface

Accept an argument that describes the four padding distances.

`interface Padding = edges;`

Implement [`edges`](#edges) to supply another input type.

### `edges`

Convert a padding argument to four distances.

`interface<T> fn edges(value: T) -> layout::Edges;`

**Args**
- `value` — Uniform `i64`, owned `Array<i64>` in vertical and horizontal
  order, or explicit `layout::Edges`.

**Returns** — Four logical distances. The two-argument
[`layout::edges`](layout.md#edges) also accepts fractional distances.

**Failure** — An array must contain exactly two elements. Other lengths abort.

**Example — preserve a concrete builder in a helper**

```some-lang
import view;
import /fmt as fmt;

fn frame<W: Builder>(@item: W) -> W {
    let settings = configure(&mut item);
    (*settings).box.padding = edges([6, 12]);
    (move item).width(100).height(40)
}

fn main() -> void {
    let item = frame(button("Go").on_press(1)).style(primary).into_view();
    @(fmt::println) { item.root.settings.box.padding.left as i64 };
}
```

```output
12
```

## Description records

Use the builders for normal construction. Widget and library authors
can inspect these records before passing the view to the runtime.

### `Kind`

Identify the node category used for reconciliation.

```text
enum Kind {
    Label, Row, Column, Fragment, Stack, Container, Scroll, Button,
    Field, Image, Svg(bool), Video(u64), Custom, Carousel(CarouselProps), Overlay,
    Canvas, Editor(i64), Dialog, Tooltip
}
```

`Label`, `Image`, `Svg`, `Video` and `Canvas` supply passive content. `Row`, `Column`,
`Fragment`, `Stack`, `Container` and `Scroll` describe groups. `Button`,
`Field` and `Custom` can own interaction state. `Carousel` manages the
selected page. `Overlay` moves a popup to the window overlay pass.
The `Svg` payload is true for a file and false for inline markup.
The `Video` payload identifies a media stream. `Editor` mounts a document
by its buffer ID. `Carousel` carries the [page settings](#carouselprops-struct).
`Dialog` limits input to a modal subtree. `Tooltip` displays a passive hint.

### `Settings`

Collect the declarations that selectors change on one node.

```text
struct Settings {
    box: layout::BoxSpec; key: Option<i64>; focus: Option<i64>; theme: Theme; paint: Paint;
    size: f64; flags: u32; explicit_padding: bool; explicit_spacing: bool;
    opacity: f64; backdrops: Array<fx::Effect>; filters: Array<fx::Effect>;
    offset_x: Option<f64>; offset: Option<f64>;
}
```

- `box` — [Layout and hit geometry](layout.md#boxspec).
- `key` — Optional sibling identity.
- `focus` — Optional focus request ticket.
- `theme`, `paint` — Local theme patch and direct paint overrides.
- `size`, `flags` — Font size and [text or media bits](platform/README.md#drawing-operations).
- `explicit_padding`, `explicit_spacing` — Keep the given geometry when the
  theme changes. The respective modifiers set these flags even for zero.
- `opacity` — Constant group opacity.
- `backdrops`, `filters` — Ordered lists of backdrop and content effects.
- `offset_x`, `offset` — Optional horizontal and vertical scroll positions.

### `Rule`

Store the paint function selected for the node.

```text
enum Rule {
    Default,
    Button(fn(&Theme, ButtonStatus) -> Paint),
    Surface(fn(&Theme) -> Paint),
}
```

`Default` uses the built-in paint for the kind. `Button` resolves the
four interaction states. `Surface` resolves one paint from the theme.

### `Description`

Own the data for one node in preorder.

```text
struct Description {
    kind: Kind; settings: Settings; span: usize;
    label: Array<u8>; value: Array<u8>; password: Option<Box<masked::Value>>;
    buffer: Option<document::Buffer>;
    rule: Rule; widget: Option<control::Control>;
    painter: Option<fn(&Drawing, &mut platform::Scene) -> void>;
    layout_rule: Option<fn(&layout::Space, &mut [layout::Child]) -> layout::Size>;
    anchor_region: Option<i64>;
    bound: bool; role: Role; checked: bool;
}
```

- `kind`, `settings` — Node category and declarations.
- `span` — Number of nodes in the subtree including this node.
- `label`, `value` — Owned label, field value or image path bytes.
- `password` — Opaque source text and offsets for a [secure field](#secure).
  Only the masked bytes appear in `value`.
- `buffer` — Document buffer for a text editor.
- `rule` — Paint resolver.
- `widget` — Optional [erased control](core/control.lang) for this build.
- `painter` — Optional canvas function from the current build.
- `layout_rule` — Optional placement rule for the direct children.
- `anchor_region` — Optional target key for popup placement.
- `bound` — Whether this node consumes an action slot.
- `role` — [Semantic role](#role). `Role::None` omits this node from the semantic tree.
- `checked` — Selection state of a [checkable button](#checkable).
