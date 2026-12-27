# Tables, trees and navigation

Use `import view;` and `import view/controls/data as data;` to display
records, browse a hierarchy and navigate between pages. The application
owns selection, expansion and sort order. The controls copy UTF-8 labels
when the application builds the view.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Paths and pages | [`Crumb`](#crumb) · [`breadcrumbs`](#breadcrumbs) · [`pagination`](#pagination) |
| Hierarchies | [`TreeItem`](#treeitem) · [`TreeEvent`](#treeevent) · [`tree_view`](#tree_view) |
| Records | [`TableColumn`](#tablecolumn) · [`TableRow`](#tablerow) · [`TableSort`](#tablesort) · [`TableEvent`](#tableevent) · [`table`](#table) |

See the [ownership tutorial](../../../skills/some-lang/references/02-ownership.md),
[view builders](../builders.md) and
[headless interaction test](../tests/data.lang).
Use [virtual lists](virtual_list.md) for a large data set.

Keep each ID stable across builds. IDs can be negative or zero.
The [reconciler](../../../docs/gui-design.md#state-and-identity) rejects
duplicate sibling keys. Tab and Shift+Tab move focus. Enter and Space
activate the focused button. Home and End move to the first and last
available buttons in the current navigation group.

## Paths and pages

### `Crumb`

Identify one component of a path.

`struct Crumb { id: i64; label: &[u8]; }`

- `id` — Unique component ID within the path.
- `label` — Borrowed display name.

### `breadcrumbs`

Show the path from the root to the current location.

`fn breadcrumbs(path: &[Crumb]) -> Layout<i64>`

**Args**
- `path` — Borrowed components in display order. The last component
  identifies the current location.

**Returns** — A row of ancestor buttons followed by a plain label.
Activating an ancestor sends its ID. Left and Right move between
ancestors. An empty path produces an empty row.

**Example — count available parent locations**

```some-lang
import view;
import view/controls/data as data;
import /fmt as fmt;

fn main() -> void {
    let path = [
        data::Crumb { id: 1, label: "Library" },
        data::Crumb { id: 8, label: "Travel" },
        data::Crumb { id: 2, label: "Maps" },
    ];
    let trail = data::breadcrumbs(&path[..]).into_view();
    @(fmt::println) { len(&trail.bindings[..]) };
}
```

```output
2
```

### `pagination`

Build a bounded row of page buttons with previous and next actions.

`fn pagination(current: i64, total: i64) -> Layout<i64>`

**Args**
- `current` — One-based page number. The control clamps the displayed
  value to the available range.
- `total` — Number of pages. A nonpositive count produces an empty row.

**Returns** — A row that sends a one-based page number on activation.
The current page has a checked state. Activating it sends the same
number. The control disables each unavailable step. Left and Right
move focus without changing the page.

The row always shows the first and last pages. It uses at most seven
positions for page numbers and gaps, including both endpoints. The
control builds a constant number of buttons for any page count.

**Example — compare a single page with a long list**

```some-lang
import view;
import view/controls/data as data;
import /fmt as fmt;

fn main() -> void {
    let single = data::pagination(1, 1).into_view();
    let middle = data::pagination(50, 100).into_view();
    @(fmt::println) { "{} {}", len(&single.bindings[..]), len(&middle.bindings[..]) };
}
```

```output
1 7
```

## Hierarchies

### `TreeItem`

Describe a node in a flat preorder traversal.

`struct TreeItem { id: i64; label: &[u8]; depth: usize; expanded: bool; }`

- `id` — Unique node ID in the entire tree.
- `label` — Borrowed caption and accessible name.
- `depth` — Number of ancestors. A root has depth zero. Each child
  follows its parent or a preceding sibling's subtree.
- `expanded` — Show the node's children when true. Leaves ignore this
  field. A node has children if the next item has greater depth.

### `TreeEvent`

Request a change to the hierarchy or selection.

`enum TreeEvent { Toggle(i64, bool), Select(i64) }`

- `Toggle(id, expanded)` — Set the branch's expansion state to
  `expanded`. Keep the expansion states of nested branches.
- `Select(id)` — Select the item by ID. Keep the current expansion state.

### `tree_view`

Show the visible nodes and indent each level by 18 logical units.

`fn tree_view(items: &[TreeItem], selected: Option<i64>) -> Layout<TreeEvent>`

**Args**
- `items` — Borrowed nodes in preorder. Include the descendants of
  collapsed branches. Multiple roots are valid.
- `selected` — Selected node ID. A missing or hidden ID and
  `Option::None` leave all visible nodes unchecked.

**Returns** — A full-width column. Each branch has a disclosure button.
Each visible caption has a separate selection button. Up and Down move
between visible buttons. Collapsed descendants occupy no space and
receive no focus. An empty slice produces an empty column.

**Failure** — Construction aborts if the first depth is nonzero or the
depth increases by more than one from the preceding item.

**Example — preserve a hidden selection**

```some-lang
import view;
import view/controls/data as data;
import /fmt as fmt;

fn main() -> void {
    let @nodes = [
        data::TreeItem { id: 7, label: "Maps", depth: 0, expanded: false },
        data::TreeItem { id: 9, label: "Coast", depth: 1, expanded: false },
    ];
    let selected = Option::Some(9);
    let closed = data::tree_view(&nodes[..], selected).into_view();
    nodes[0].expanded = true;
    let open = data::tree_view(&nodes[..], selected).into_view();
    @(fmt::println) { "{} {}", len(&closed.bindings[..]), len(&open.bindings[..]) };
}
```

```output
2 3
```

## Records

### `TableColumn`

Define a shared track for a heading and its cells.

`struct TableColumn { id: i64; label: &[u8]; weight: i64; sortable: bool; }`

- `id` — Stable ID unique among columns.
- `label` — Borrowed heading text.
- `weight` — Positive share of the available width. Weights of 2 and 1
  allocate two thirds and one third of the width.
- `sortable` — Allow activation of this heading to request a sort.

### `TableRow`

Associate a record ID and accessible name with an ordered list of cells.

`struct TableRow<M> { id: i64; label: &[u8]; cells: Array<View<M>>; }`

- `id` — Stable ID unique among rows. A row and a column can share an ID.
- `label` — Borrowed accessible name for the row selection button.
- `cells` — One owned view per column in column order. A cell can have
  its own controls. The table clips drawing and input to the column.

### `TableSort`

Describe the requested or displayed order.

`struct TableSort { column: i64; descending: bool; }`

- `column` — ID of the active sortable column.
- `descending` — Use descending order when true and ascending order
  when false.

### `TableEvent`

Describe an activation owned by the table.

`enum TableEvent { Sort(TableSort), Select(i64) }`

- `Sort(order)` — Request ascending order for a new column or reverse
  the active column's order.
- `Select(id)` — Select the row with this ID.

### `table`

Build aligned headings and selectable rows with independent cell controls.

```text
fn table<M>(columns: &[TableColumn], rows: Array<TableRow<M>>, sort: Option<TableSort>,
    selected: Option<i64>, @action: fn(TableEvent) -> M) -> Layout<M>
```

**Args**
- `columns` — Borrowed column specifications in display order.
- `rows` — Owned records in display order. Apply the requested sort to
  the model before building the next view.
- `sort` — Displayed order. Use `Option::None` for unsorted data. A
  missing or nonsortable column has no active indicator.
- `selected` — Selected row ID. Use `Option::None` for no selection.
  A missing ID leaves all rows unchecked.
- `action` — Message constructor. During the build, the table calls it
  once per sortable heading and once per row. Each button owns its
  message until activation or replacement. Keep side effects in the
  application's update function.

**Returns** — A full-width column with a heading and all supplied rows.
An empty row array keeps the heading. Use Left and Right between sortable
headings. Up and Down traverse the table's focus targets. A cell button
sends its own message. Clicking a plain cell selects its row. Row and
column IDs keep focus on the same cell when the display order changes.

**Failure** — Construction aborts if a column weight is nonpositive or
a row's cell count differs from the column count.

**Example — combine sort, selection and a cell action**

The sortable heading, row and Open button each own one message.

```some-lang
import view;
import view/controls/data as data;
import /fmt as fmt;

enum Msg { Table(data::TableEvent), Open(i64) }

fn message(event: data::TableEvent) -> Msg { Msg::Table(event) }

fn main() -> void {
    let columns = [
        data::TableColumn { id: 1, label: "Title", weight: 2, sortable: true },
        data::TableColumn { id: 2, label: "Action", weight: 1, sortable: false },
    ];
    let coast = data::TableRow { id: 9, label: "Coast map", cells: [
        text("Coast").into_view(),
        button("Open").on_press(Msg::Open(9)).into_view(),
    ] };
    let sort = data::TableSort { column: 1, descending: false };
    let table = data::table(&columns[..], [move coast], Option::Some(sort),
        Option::Some(9), message).into_view();
    @(fmt::println) { len(&table.bindings[..]) };
}
```

```output
3
```
