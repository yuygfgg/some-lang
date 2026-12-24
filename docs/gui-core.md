# GUI core proposal

**Draft for discussion · 2026-12-25**

Keep the [view model and task boundaries](gui-design.md). Use one screen to
decide what the core must expose before adding a catalog of controls.
All API names below are proposals. The GUI packages do not exist yet.

## First screen

Scroll a palette under a fixed, rounded toolbar. The toolbar blurs the
moving palette. Its label and action stay sharp. A user can activate the
action by pointer or keyboard. A popover anchored to that action can
extend beyond the scroller. A separate package supplies the palette and
the action's appearance.

```text
fn toolbar() -> View<Msg> {
    h_flex().h(64).px(14).gap(12).items_center()
        .rounded(18).backdrop_blur(7).bg(rgba(0xf8faff99))
        .child(text("Swatches").text_size(20).flex_1())
        .child(
            pressable().key(1).on_activate(Msg::Shuffle)
                .w(104).h(36).rounded(11).bg(rgb(0x151b32))
                .hover(style().bg(rgb(0x293458)))
                .child(text("Shuffle"))
        )
}

fn view(m: &Model) -> View<Msg> {
    div().size_full()
        .child(
            v_flex().size_full().overflow_y_scroll()
                .children(swatch_rows(&(*m).colors[..]))
        )
        .child(toolbar().absolute().top(24).left(20).right(20))
}
```

The chain follows [GPUI Kit's element API](https://gpui-kit.com/docs/element/).
Keep `View<M>`, ordinary functions, typed messages and explicit moves.
Use [GPUI Base](https://gpui-kit.com/base/) as a reference for separating
interaction from appearance. Use the [paint API](https://gpui-kit.com/docs/paint/)
as a reference for custom elements.

## What belongs in the core

| Public surface | Contract |
| --- | --- |
| `div()`, `h_flex()`, `v_flex()` | Create the same kind of container. The helpers set the layout direction. |
| `.child(view)`, `.children(items)` | Append in order. A generator supplies owned views. A fragment retains a matching scope without a layout box. |
| `.w(n)`, `.h(n)`, `.px(n)`, `.gap(n)`, `.flex_1()` | Set layout properties. Here `px` sets horizontal padding. Numeric arguments use logical units. |
| `.key(id)`, `.hover(style)`, `.focus_visible(style)` | Preserve sibling identity and select style changes from interaction state. |
| `pressable()`, `.on_activate(msg)` | Share press, cancellation, keyboard activation, focus and accessibility behavior across different visuals. |
| `.rounded(r)`, `.bg(color)`, `.backdrop_blur(sigma)`, `.opacity(a)` | Describe the shape, fill, sampled background and group opacity independently. |
| `text(...)`, `canvas(...)`, custom element | Supply measured text, custom drawing or a new layout and interaction policy. |

Keep `row(xs)` and `column(xs)` as array conveniences. Reuse the same
container implementation. A modifier sets a property. A repeated assignment
to one property wins. A separate container expresses another layout or
compositing boundary. Keep `.key` for sibling matching. Route input with the
live node handle, including its generation.

An activation moves the bound message once. Rebuild the bindings after
dispatch, even if the model did not change. Process the next activation
after rebinding. Drawing can coalesce several updates. Controls that supply
a value, such as an editor, can construct a message from that value.
The [generator regression tests](../tests/fixtures/generator_callables/README.md)
cover a tree of generated views whose leaves store actions.

## Extension boundary

An application component composes views. A custom element can also
participate in the following operations through a public library interface.
An implementation may combine operations internally.

| Operation | Information available | Result |
| --- | --- | --- |
| Measure and arrange | Parent constraints, child measurements, text metrics | Requested size and child placements |
| Prepare | Final bounds, transforms, active clips and scroll offsets | Paint geometry, hit regions, overlay anchors and accessibility bounds |
| Paint | Prepared geometry and resolved style | Ordered, backend-independent scene commands |
| Handle input | Local event, mounted state and focus or capture status | State changes, invalidation requests and optional messages |

Keep temporary geometry separate from persistent state. Only the mounted
node owns long-lived interaction state. A custom element can request
pointer capture, focus, layout or repaint without borrowing the application
model across updates. A removed capture target receives cancellation.
A retired handle cannot dispatch to a new node at the same index.

Build the first pressable and a custom draggable palette with the same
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

## Layout and input share geometry

Use a horizontal or vertical main axis. Resolve fixed dimensions, padding
and gaps first. Measure content for automatic bases. Distribute positive
space by grow weight and negative space by shrink weight times the base.
Clamp to minimum and maximum sizes and redistribute the remaining space
among eligible children. Stop when all space is assigned or all candidates
have reached a limit. Keep residual overflow explicit.

- `.flex_1()` sets grow 1, shrink 1 and basis 0. A child can request a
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

## Evidence and remaining work

A temporary macOS arm64 probe used some-lang view values, a simple horizontal
layout, a hit rectangle, one ordered batch of C structs and a Qt 6.11.2
software renderer. The Rust interpreter and an optimized native build
rendered offsets 0 and 36 at scales 1 and 2. The probe compared expanded
and cropped filter inputs, checked two untouched pixels, checked foreground
pixels and verified the backdrop changed after scrolling. The final probe
omitted an optional path stroke. The [signal stack reproduction](../tests/fixtures/qt_signal_stack/README.md)
tracks a separate exit failure.

The offsets were synthetic. The probe did not exercise live input, full
flex layout, reflow, IME, screen readers, nested effects or Linux. Before
adding more controls, run the screen in a real window. Verify keyboard
activation, drag cancellation, popup clipping and focus restoration.
Use the same view and event tests on macOS and Linux. Compare frame time
and temporary surface memory at both scales before choosing a GPU path.
