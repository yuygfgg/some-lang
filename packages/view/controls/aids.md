# Search, tags and collapsible sections

Use `import view;` and `import view/controls/aids as a;` to build a search
field, label a status, remove a tag or reveal more controls. The application
owns the query, tags and expansion state.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Search | [`SearchEvent`](#searchevent) · [`search_input`](#search_input) |
| Status colors | [`Tone`](#tone) · [`ink`](#ink) · [`tint`](#tint) |
| Tags and status | [`chip`](#chip) · [`badge`](#badge) · [`icon_badge`](#icon_badge) |
| Collapsible sections | [`disclosure`](#disclosure) · [`accordion`](#accordion) |

See [message mapping](../builders.md#map), [local themes](../styles.md),
[choice lists](choices.md), [the interaction tests](../tests/aids.lang)
and the [ownership tutorial](../../../skills/some-lang/references/02-ownership.md).

## Search

### `SearchEvent`

Report edits and actions from the search field.

`enum SearchEvent { Input(str::String), Clear, Submit }`

- `Input(value)` — A committed edit. Move the owned
  [UTF-8 string](../../../std/string/README.md) into the model.
- `Clear` — The user activated the clear button. Set the model's query
  to an empty string. Send a new focus ticket to resume typing.
- `Submit` — The user pressed Enter. Read the current query from the model.

### `search_input`

Build a single-line editor with a search icon and a clear button.

`fn search_input(label: &[u8], value: &[u8], focus: Option<i64>) -> View<SearchEvent>`

**Args**
- `label` — UTF-8 placeholder and accessible field name to copy.
- `value` — Current UTF-8 query to copy. An empty query hides the clear
  button and removes it from keyboard traversal.
- `focus` — Optional [focus ticket](../builders.md#request_focus) for the
  editor. Pass `None` for normal traversal. A new ticket requests focus
  after the next frame. Keeping the same ticket preserves user navigation.

**Returns** — A full-width search field that sends [`SearchEvent`](#searchevent).
The [input field](../builders.md#text_input) retains the selection, caret
and input method preedit. Clicking the magnifier focuses the field.
The clear button uses the accessible name “Clear” followed by the label.
Tab moves focus to this button when visible. Enter or Space activates it.

**Example — return focus after a clear**

```some-lang
import view;
import view/controls/aids as a;
import /fmt as fmt;
import /string as str;
import /unwrap;

struct Model { query: str::String; clears: i64; }

fn update(m: &mut Model, event: a::SearchEvent) -> void {
    match (move event) {
        a::SearchEvent::Input(s) => { (*m).query = move s; },
        a::SearchEvent::Clear => { (*m).query = str::new(); (*m).clears += 1; },
        a::SearchEvent::Submit => { @(fmt::println) { str::as_bytes(&(*m).query) }; },
    }
}

fn screen(m: &Model) -> View<a::SearchEvent> {
    let ticket = if ((*m).clears == 0) { Option::None } else { Option::Some((*m).clears) };
    a::search_input("Find records", str::as_bytes(&(*m).query), ticket)
}

fn main() -> void {
    let @m = Model { query: str::new(), clears: 0 };
    update(&mut m, a::SearchEvent::Input(str::from("Lake").unwrap()));
    update(&mut m, a::SearchEvent::Submit);
    update(&mut m, a::SearchEvent::Clear);
    let _ = screen(&m);
    @(fmt::println) { str::byte_len(&m.query) };
}
```

```output
Lake
0
```

## Status colors

Use `import view/controls/tones as tones;` to import just the color API.
The `view/controls/aids` module re-exports the same type and functions.

### `Tone`

Choose a semantic color pair for text, icons and surfaces.

`enum Tone { Neutral, Accent, Success, Warning, Error }`

- `Neutral` — Use the foreground role for ordinary text.
- `Accent` — Use the theme accent for emphasis.
- `Success` — Use green for a completed operation.
- `Warning` — Use amber for a condition that requires attention.
- `Error` — Use red for a failure.

Use a text label to communicate the status independently of color.
The last three tones choose a light or dark ink from the brightness of
the effective theme surface.

### `ink`

Select the foreground color for a tone.

`fn ink(t: &Theme, tone: Tone) -> u32`

**Args**
- `t` — Resolved [theme](../styles.md#theme-struct) from the style function.
- `tone` — Meaning of the label or icon.

**Returns** — An ARGB color for the foreground.

### `tint`

Select the background color for a tone.

`fn tint(t: &Theme, tone: Tone) -> u32`

**Args**
- `t` — Resolved theme from the style function.
- `tone` — Same tone as the foreground.

**Returns** — An opaque ARGB color. Each RGB channel combines 90 percent
of the surface channel with 10 percent of the [ink](#ink) channel.

**Example — use the same colors on a custom surface**

```some-lang
import view;
import view/controls/tones as tones;
import /fmt as fmt;

fn notice(t: &Theme) -> Paint {
    let tone = tones::Tone::Warning;
    paint().color(tones::ink(t, tone)).background(tones::tint(t, tone))
}

fn main() -> void {
    let light = light_theme();
    let dark = dark_theme();
    @(fmt::println) { notice(&light).foreground != notice(&dark).foreground };
    @(fmt::println) { notice(&dark).fill >> 24 };
}
```

```output
true
255
```

## Tags and status

### `chip`

Display a removable tag with a separate activation target for the close icon.

`fn chip<M>(label: &[u8], remove: M) -> Layout<M>`

**Args**
- `label` — UTF-8 tag name to copy.
- `remove` — Owned message for the close button. Include the stable tag
  ID when several tags can have the same label.

**Returns** — A compact layout. The button exposes “Remove” followed by
the label. Clicking the caption leaves the tag in place. The close button
transfers the message on activation. Remove the tag from the model to
hide it. Apply a [sibling key](../builders.md#key) to each movable chip.

**Example — bind removal to a tag ID**

```some-lang
import view;
import view/controls/aids as a;
import /fmt as fmt;

enum Msg { Remove(Box<i64>) }

fn main() -> void {
    let tag = a::chip("Forest", Msg::Remove(boxed(28))).key(28).into_view();
    @(fmt::println) { len(&tag.bindings[..]) };
}
```

```output
1
```

### `badge`

Display a passive status with a text label and an optional built-in symbol.

`fn badge<M>(label: &[u8], tone: Tone) -> Layout<M>`

**Args**
- `label` — UTF-8 status text and accessible name to copy.
- `tone` — [Color pair](#tone) and symbol. Success adds a check mark.
  Warning adds an exclamation mark. Error adds a cross. Neutral and
  Accent display only the label.

**Returns** — A compact layout with one accessible text label. The badge
has no action binding or tab stop.

### `icon_badge`

Replace the built-in symbol with an application icon.

`fn icon_badge<M>(label: &[u8], tone: Tone, icon: Label) -> Layout<M>`

**Args**
- `label` — UTF-8 status text and accessible name to copy.
- `tone` — Color pair for the badge.
- `icon` — Owned [label](../builders.md#label-struct), image or canvas.
  Set the size of an image or canvas before passing it to the badge.
  The badge marks the icon as decorative.

**Returns** — A passive layout. The icon and text inherit the selected
foreground unless the icon supplies its own color.

**Example — pair a status with a priority marker**

```some-lang
import view;
import view/controls/aids as a;
import /fmt as fmt;

fn main() -> void {
    let statuses: View<i64> = row([
        a::badge("Saved", a::Tone::Success).into_view(),
        a::icon_badge("High priority", a::Tone::Accent, text("P1").bold()).into_view(),
    ]).spacing(8).into_view();
    @(fmt::println) { len(&statuses.bindings[..]) };
}
```

```output
0
```

## Collapsible sections

Each section uses one button for the arrow and title. Its accessible name
starts with “Expand” or “Collapse”. Activate it by pointer, Enter, Space
or an accessibility action. The application updates the expansion state.
Collapsing a section unmounts its body. Keep persistent values in the model.

### `disclosure`

Show one independently collapsible section.

`fn disclosure<M>(label: &[u8], expanded: bool, toggle: M, body: View<M>) -> Layout<M>`

**Args**
- `label` — UTF-8 section name to copy.
- `expanded` — True to mount the body below the header.
- `toggle` — Owned message for activation of the header.
- `body` — Owned view. A collapsed section drops this view during construction.

**Returns** — A full-width layout. An expanded section retains the body
and its message bindings.

**Example — reveal an optional action**

```some-lang
import view;
import view/controls/aids as a;
import /fmt as fmt;

enum Msg { Toggle, Reset }

fn advanced(open: bool) -> View<Msg> {
    let reset = button("Reset settings").on_press(Msg::Reset).into_view();
    a::disclosure("Advanced", open, Msg::Toggle, move reset).into_view()
}

fn main() -> void {
    let closed = advanced(false);
    let open = advanced(true);
    @(fmt::println) { "{} {}", len(&closed.bindings[..]), len(&open.bindings[..]) };
}
```

```output
1 2
```

### `accordion`

Show a keyed group with at most one expanded section.

```text
fn accordion<M>(items: &[choices::Choice], expanded: Option<i64>,
    @on_toggle: fn(Option<i64>) -> M, @body: fn(i64) -> View<M>) -> Layout<M>
```

**Args**
- `items` — Borrowed [section IDs, labels and enabled states](choices.md#choice-struct)
  in display order.
- `expanded` — ID to expand. A disabled ID, an unknown ID or `None`
  collapses all sections.
- `on_toggle` — Message constructor. The accordion calls this function
  once for each enabled header during the build. An open header receives
  `None`. A closed header receives `Some(id)`. The header sends the
  constructed message only on activation.
- `body` — View constructor. The accordion calls this function only for
  the expanded section. The argument is the stable section ID.

**Returns** — A full-width layout. Disabled headers remain visible.
Up and Down move focus through the enabled buttons in display order,
including buttons in the expanded body. An empty group has no focus targets.
The accordion releases both constructors after building the view.

**Failure** — Duplicate item IDs cause `BuildError::DuplicateKey(id)` on mount.

**Example — construct only the selected panel**

```some-lang
import view;
import view/controls/aids as a;
import view/controls/choices as c;
import /fmt as fmt;

enum Msg { Show(Option<i64>), Edit(i64) }

fn panel(id: i64) -> View<Msg> {
    button("Edit").on_press(Msg::Edit(id)).into_view()
}

fn main() -> void {
    let @sections = [c::choice(1, "Routes"), c::choice(2, "Layers"), c::choice(3, "Notes")];
    sections[1].enabled = false;
    let group = a::accordion(&sections[..], Option::Some(3), |id| Msg::Show(id), panel).into_view();
    @(fmt::println) { len(&group.bindings[..]) };
}
```

```output
3
```
