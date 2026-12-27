# Choice lists and navigation

Use `import view;` and `import view/controls/choices as c;` to select items
by ID or open a menu of commands. The application owns the selected IDs.
The mounted controls keep focus, text selection and scroll position.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Items | [`Choice`](#choice-struct) · [`choice`](#choice) |
| Visible choices | [`segmented`](#segmented) · [`tabs`](#tabs) · [`list_box`](#list_box) · [`searchable_list`](#searchable_list) · [`multi_select`](#multi_select) |
| Popup choices | [`ChoiceEvent`](#choiceevent) · [`pick_list`](#pick_list) · [`combo_box`](#combo_box) |
| Commands | [`MenuItem`](#menuitem) · [`menu_button`](#menu_button) |

See the [interaction tests](../tests/choices.lang), [independent choices](forms.md),
[popup placement](../builders.md#popover), [message mapping](../builders.md#map)
and the [ownership tutorial](../../../skills/some-lang/references/02-ownership.md).
For a large data set, use a [virtual list](virtual_list.md).

## Items

### `Choice` struct

Identify one option independently of its position.

`struct Choice { id: i64; label: str::String; enabled: bool; }`

- `id` — Stable key within this control. Zero and negative IDs are valid.
- `label` — Owned [UTF-8 text](../../../std/string/README.md) for display
  and accessibility. Labels can repeat.
- `enabled` — Set to false to keep the item visible but prevent focus
  and activation. A disabled item can still show the model's selection.

The controls borrow the slice only during construction. The view copies
the text and IDs it needs. Each visible option has a radio button role
for single selection or a checkbox role for multiple selection.
A click, an accessibility action, Enter or Space sends the ID, even when
the option is already selected.

**Failure** — Two displayed items with the same ID cause
`BuildError::DuplicateKey(id)` when the application mounts the view.

### `choice`

Create an enabled option from borrowed text.

`fn choice(id: i64, label: &[u8]) -> Choice`

**Args**
- `id` — Stable item key.
- `label` — UTF-8 caption to copy.

**Returns** — An independent [`Choice`](#choice-struct).

**Failure** — Invalid UTF-8 aborts construction.

## Visible choices

Use Tab and Shift+Tab to move focus. Use the arrow keys along the control's
axis to move between enabled items. Home and End focus the first and last
enabled items. The viewport scrolls to reveal the focused option.
Moving focus leaves the selection unchanged.

### `segmented`

Show short labels in an equal-width row.

`fn segmented(items: &[Choice], selected: Option<i64>) -> View<i64>`

**Args**
- `items` — Options in left-to-right order.
- `selected` — Active ID. A missing ID or `None` leaves the row unselected.

**Returns** — A full-width row that sends an item ID on activation.
Each segment clips its caption to the available width.
An empty row has no focus targets.

### `tabs`

Show a horizontally scrollable strip with an underline on the selected tab.

`fn tabs(items: &[Choice], selected: Option<i64>) -> View<i64>`

**Args**
- `items` — Tab titles in left-to-right order.
- `selected` — Current page ID. A missing ID or `None` hides the underline.

**Returns** — A full-width tab strip that sends an item ID on activation.
An empty strip has no focus targets. The application builds the page
content separately. Keep page data in the model to retain it across
page changes.

**Example — switch a page and a time range**

```some-lang
import view;
import view/controls/choices as c;
import /fmt as fmt;

enum Msg { Page(i64), Range(i64) }

fn screen(page: i64, range: i64) -> View<Msg> {
    let pages = [c::choice(10, "Summary"), c::choice(20, "Events")];
    let ranges = [c::choice(1, "Day"), c::choice(7, "Week"), c::choice(30, "Month")];
    let title = if (page == 10) { "Totals" } else { "Recent activity" };
    column([
        c::tabs(&pages[..], Option::Some(page)).map(|id| Msg::Page(id)),
        c::segmented(&ranges[..], Option::Some(range)).map(|id| Msg::Range(id)),
        text(title).into_view(),
    ]).into_view()
}

fn main() -> void {
    let view = screen(20, 7);
    @(fmt::println) { len(&view.bindings[..]) };
}
```

```output
2
```

### `list_box`

Show choices in a vertical scrolling list.

`fn list_box(items: &[Choice], selected: Option<i64>) -> View<i64>`

**Args**
- `items` — Options in top-to-bottom order.
- `selected` — Checked ID. A missing ID or `None` leaves all rows unchecked.

**Returns** — A full-width list that sends an item ID on activation.
The default height is 184 logical units. Use [`.height(...)`](../builders.md#height)
to change it. An empty list displays “No choices”.

**Example — keep an unavailable option visible**

```some-lang
import view;
import view/controls/choices as c;
import /fmt as fmt;

fn main() -> void {
    let @items = [c::choice(12, "Local"), c::choice(24, "Remote")];
    items[1].enabled = false;
    let list = c::list_box(&items[..], Option::Some(12)).height(96);
    @(fmt::println) { len(&list.bindings[..]) };
}
```

```output
1
```

### `searchable_list`

Keep a search field above a scrollable list of matching options.

`fn searchable_list(label: &[u8], items: &[Choice], selected: Option<i64>, query: &[u8]) -> View<ChoiceEvent>`

**Args**
- `label` — UTF-8 placeholder and accessible name for the search field.
- `items` — All options in display order, including disabled options.
- `selected` — Checked ID or `None`. A filter can hide the selected row.
- `query` — UTF-8 search text. The list uses the same
  [matching rules](#combo_box) as the combo box.

**Returns** — A full-width view with an initial height of 232 logical units.
Store each [`Search`](#choiceevent) value in the model. In the field,
press Enter to select the first enabled match or Down to focus it.
Up from that row returns focus to the field. With no enabled matches,
Enter sends no message. The list stays open after a selection.

**Failure** — Invalid UTF-8 in the query aborts construction.

**Example — keep matching results visible**

```some-lang
import view;
import view/controls/choices as c;
import /fmt as fmt;

fn main() -> void {
    let items = [c::choice(5, "North Beach"), c::choice(9, "Pine Valley")];
    let results = c::searchable_list("Find a trail", &items[..], Option::None, "PINE");
    @(fmt::println) { len(&results.bindings[..]) };
}
```

```output
2
```

### `multi_select`

Show independently checkable options in a vertical scrolling list.

`fn multi_select(items: &[Choice], selected: &[i64]) -> View<i64>`

**Args**
- `items` — Options in top-to-bottom order.
- `selected` — Borrowed IDs to check. The list ignores unknown IDs and
  treats repeated IDs as one selection.

**Returns** — A full-width list that sends the ID to toggle. The
application adds or removes that ID. The list keeps the same size
defaults and empty message as [`list_box`](#list_box).

**Example — toggle a tag without changing the other tags**

```some-lang
import view;
import view/controls/choices as c;
import /fmt as fmt;

fn toggle(ids: &mut Array<i64>, id: i64) -> void {
    for (i in 0..len(&(*ids)[..])) {
        if ((*ids)[i] == id) {
            let _ = remove(ids, i);
            return;
        }
    }
    push(ids, id);
}

fn main() -> void {
    let tags = [c::choice(1, "Read"), c::choice(2, "Starred")];
    let @ids = [1];
    toggle(&mut ids, 2);
    toggle(&mut ids, 1);
    let _ = c::multi_select(&tags[..], &ids[..]);
    @(fmt::println) { ids[0] };
}
```

```output
2
```

## Popup choices

### `ChoiceEvent`

Report a selection, a query edit or a popup action to the application.

`enum ChoiceEvent { Open, Dismiss, Select(i64), Search(str::String) }`

- `Open` — The user activated the trigger. Set `open` to true.
- `Dismiss` — The user pressed Escape or clicked outside the popup.
  Set `open` to false. Keep the selected ID.
- `Select(id)` — An enabled option was activated. Store its ID.
  Set `open` to false to close the popup.
- `Search(value)` — The search field committed an edit. Move the new
  string into the model. Pass its bytes as the next query.
  [`combo_box`](#combo_box) and [`searchable_list`](#searchable_list)
  send this event.

The trigger displays the selected caption. If no ID matches, it displays
the label. Its accessible name includes both the label and the selected
caption when available. An empty list or a list without enabled items
disables the trigger.

An open popup traps focus. When the model closes the popup, focus returns
to the trigger if it is still enabled. The popup [matches the trigger width](../builders.md#match_width).
The list scrolls when the content exceeds 224 logical
units in height or the window limits the height.

### `pick_list`

Show a trigger that opens a list of options.

`fn pick_list(label: &[u8], items: &[Choice], selected: Option<i64>, open: bool) -> View<ChoiceEvent>`

**Args**
- `label` — UTF-8 trigger name and placeholder to copy.
- `items` — Options in top-to-bottom order.
- `selected` — Current item ID or `None`.
- `open` — True when the model requests the popup.

**Returns** — A full-width trigger with an optional list. Opening the
list focuses the selected option if enabled. Otherwise focus goes to the
first enabled option. Up and Down move focus.

### `combo_box`

Add a search field to the popup and filter the options as the query changes.

`fn combo_box(label: &[u8], items: &[Choice], selected: Option<i64>, open: bool, query: &[u8]) -> View<ChoiceEvent>`

**Args**
- `label` — UTF-8 name and placeholder for the trigger and search field.
- `items` — All options in display order.
- `selected` — Current item ID or `None`. Filtering does not clear it.
- `open` — True when the model requests the popup.
- `query` — UTF-8 text from the model. An empty query shows all items.
  A nonempty query matches a contiguous sequence of
  [case-equivalent scalars](../../../std/unicode/README.md#case_equal).
  The comparison does not normalize the text or expand characters.

**Returns** — A full-width trigger with an optional searchable list.
The search field receives focus on open. Enter in the field selects
the first enabled match. Down moves focus into the results. Up from
the first enabled result returns focus to the field. If no item matches,
the list displays “No matches” and Enter has no effect.

**Failure** — Invalid UTF-8 in an open popup's query aborts construction.

**Example — handle a selection and a search edit**

The application can use one update function for either popup control.
This model clears the query on each open.

```some-lang
import view;
import view/controls/choices as c;
import /fmt as fmt;
import /string as str;
import /unwrap;

struct Model { id: Option<i64>; open: bool; query: str::String; }

fn update(m: &mut Model, event: c::ChoiceEvent) -> void {
    match (move event) {
        c::ChoiceEvent::Open => { (*m).open = true; (*m).query = str::new(); },
        c::ChoiceEvent::Dismiss => { (*m).open = false; },
        c::ChoiceEvent::Select(id) => { (*m).id = Option::Some(id); (*m).open = false; },
        c::ChoiceEvent::Search(value) => { (*m).query = move value; },
    }
}

fn screen(m: &Model, search: bool) -> View<c::ChoiceEvent> {
    let items = [c::choice(12, "Lake"), c::choice(24, "North")];
    if (search) {
        return c::combo_box("Scene", &items[..], (*m).id, (*m).open, str::as_bytes(&(*m).query));
    }
    c::pick_list("Scene", &items[..], (*m).id, (*m).open)
}

fn main() -> void {
    let @m = Model { id: Option::None, open: false, query: str::new() };
    update(&mut m, c::ChoiceEvent::Open);
    update(&mut m, c::ChoiceEvent::Search(str::from("nor").unwrap()));
    let _ = screen(&m, true);
    @(fmt::println) { str::as_bytes(&m.query) };
    update(&mut m, c::ChoiceEvent::Select(24));
    let _ = screen(&m, false);
    @(fmt::println) { m.id.unwrap() };
}
```

```output
nor
24
```

## Commands

### `MenuItem`

Describe an action, an unavailable action or a separator.

```text
enum MenuItem<M> {
    Action(i64, &[u8], &[u8], M),
    Disabled(i64, &[u8], &[u8]),
    Separator,
}
```

- `Action(id, label, hint, message)` — Use a unique, stable ID. Supply a
  UTF-8 command name and an optional UTF-8 shortcut hint. Pass `""` to
  omit the hint. Activation transfers the message to the application.
  The application handles the actual keyboard shortcut separately.
- `Disabled(id, label, hint)` — Show the same information in a muted color.
  This item accepts no input.
- `Separator` — Draw a line between groups of commands. The separator
  has no focus target or accessible action.

### `menu_button`

Attach a popup of commands to a button.

`fn menu_button<M>(trigger: Button<M>, items: Array<MenuItem<M>>, open: bool, dismiss: M) -> View<M>`

**Args**
- `trigger` — Owned button. Bind its [`.on_press(...)`](../builders.md#on_press)
  to the message that opens the menu. For an icon button, use
  [`.label(...)`](../builders.md#label_button) to give the trigger a name.
- `items` — Owned menu entries in display order. The menu copies the
  label and hint of each mounted command. It retains no borrow of either.
- `open` — True when the model requests the menu.
- `dismiss` — Owned message for Escape or a click outside the popup.

**Returns** — A view that sends the trigger, action and dismissal
messages directly. Set `open` to false in the application after an
action or dismissal. Rebuilding the menu renews all bindings.
Unsent messages drop with their bindings. A closed menu drops its
unused items and dismissal message during construction.

Up and Down move focus between enabled actions. Home and End move to
the first and last enabled actions. The popup fits the window and scrolls
on overflow. An empty menu displays “No actions”. The
[menu tests](../tests/choices_extra.lang) exercise these commands with
owned messages in a narrow window.

**Failure** — Repeated action IDs in an open menu cause
`BuildError::DuplicateKey(id)` on mount.

**Example — group file commands**

```some-lang
import view;
import view/controls/choices as c;
import /fmt as fmt;

enum Msg { Show, Hide, Rename(Box<i64>), Close }

fn file_menu(open: bool, file: i64) -> View<Msg> {
    c::menu_button(button("File").on_press(Msg::Show), [
        c::MenuItem::Action(1, "Rename", "F2", Msg::Rename(boxed(file))),
        c::MenuItem::Disabled(2, "Save", "Ctrl+S"),
        c::MenuItem::Separator,
        c::MenuItem::Action(3, "Close", "", Msg::Close),
    ], open, Msg::Hide)
}

fn main() -> void {
    let menu = file_menu(true, 17);
    @(fmt::println) { len(&menu.bindings[..]) };
}
```

```output
4
```
