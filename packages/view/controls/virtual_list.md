# Virtual lists

Use `import view/controls/virtual_list as virtual_list;` to access the list
API. Use `import view;` when the program also builds row views.
Build rows in a half-open index range. The range stores no references.
A row can borrow the model while constructing its view.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Fixed heights | [`fixed`](#fixed) · [`RowRange`](#rowrange) |
| Measured heights | [`Rows`](#rows-struct) · [`Error`](#error) · [`rows`](#rows) · [`visible`](#visible) |
| Read the cache | [`key_at`](#key_at) · [`height_at`](#height_at) · [`measured`](#measured) · [`top_of`](#top_of) |
| Update the cache | [`measure`](#measure) · [`invalidate`](#invalidate) · [`sync`](#sync) |
| Compose a viewport | [`windowed`](#windowed) |

See the [long-list design](../../../docs/gui-core.md#long-lists),
[layout reference](../layout.md) and [slice tutorial](../../../skills/some-lang/references/03-collections.md).
All distances use finite logical units.

The [station archive](../../../examples/gui_lists/) shows a 100,000-row table.
It keeps the heading outside the scroll viewport. The viewport and its
scrollbar share a model offset.

## Visible ranges

### `RowRange`

Describe the requested rows and the space around them.

```text
struct RowRange {
    first: usize; end: usize; before: f64; after: f64; offset: f64; total: f64;
}
```

- `first` — Index of the first row to build, including overscan.
- `end` — Exclusive end index, including overscan.
- `before` and `after` — Heights of unbuilt rows above and below the range.
- `offset` — The clamped viewport offset from the start of the content.
- `total` — The height of all rows.

### `fixed`

Compute a range for uniform rows in constant time.

`fn fixed(count: usize, row_height: f64, offset: f64, viewport: f64, overscan: usize) -> RowRange`

**Args**
- `count` — Number of rows in the complete list.
- `row_height` — Height of one row, including any gap or divider.
- `offset` — Requested vertical offset.
- `viewport` — Visible height.
- `overscan` — Extra rows to build on each side. Use zero for visible rows only.

**Returns** — A [`RowRange`](#rowrange) clipped to the list. A nonpositive
viewport or an empty list requests no rows.

**Failure** — Nonpositive row heights and nonfinite total heights abort
the call.

**Example — jump to row index 80000**

```some-lang
import /fmt/raw as out;
import view/controls/virtual_list as virtual_list;

fn main() -> void {
    let r = virtual_list::fixed(100000, 32.0, 2560000.0, 128.0, 2);
    out::write_i64(r.first as i64);
    out::write_bytes(" ");
    out::write_i64(r.end as i64);
    out::write_bytes("\n");
}
```

```output
79998 80006
```

## Variable heights

### `Rows` struct

Own an ordered key index and a Fenwick tree of row heights.

`struct Rows`

The fields are private. Each row retains its last measured height and
the corresponding width. Other widths use an estimate. A point update
or range lookup takes logarithmic time. A new order or width requires
a linear rebuild of the index. The cache owns no model data or views.

### `Error`

Identify a rejected cache construction or replacement.

`enum Error { DuplicateKey(i64), InvalidWidth, InvalidEstimate, Overflow }`

- `DuplicateKey(key)` — The same key occurred more than once.
- `InvalidWidth` — The width was nonpositive or nonfinite.
- `InvalidEstimate` — The estimate was nonpositive or nonfinite.
- `Overflow` — The total height was nonfinite.

### `rows`

Create a cache with estimated row heights.

`fn rows(keys: &[i64], width: f64, estimate: f64) -> Result<Rows, Error>`

**Args**
- `keys` — Unique stable row IDs in display order. The cache copies the IDs.
- `width` — Available row width.
- `estimate` — Height of a row before measurement.

**Returns** — An owned [`Rows`](#rows-struct) cache.

**Errors** — See [`Error`](#error).

### `visible`

Find the rows that intersect a viewport.

`fn visible(rows: &Rows, offset: f64, viewport: f64, overscan: usize) -> RowRange`

**Args**
- `rows` — Current cache.
- `offset`, `viewport`, `overscan` — Same as [`fixed`](#fixed).

**Returns** — A [`RowRange`](#rowrange) using the available measurements
and estimates. A row exactly below the viewport is excluded before overscan.

### `key_at`

Read a stable ID at an index.

`fn key_at(rows: &Rows, index: usize) -> i64`

**Args**
- `rows` — Current cache.
- `index` — Zero-based row index.

**Returns** — The ID at the requested position.

**Failure** — An index outside the list aborts the call.

### `height_at`

Read a row's effective height.

`fn height_at(rows: &Rows, index: usize) -> f64`

**Args** — Same as [`key_at`](#key_at).

**Returns** — The measurement for the current width or the height estimate.

**Failure** — An index outside the list aborts the call.

### `measured`

Check whether the cache has a measurement at the current width.

`fn measured(rows: &Rows, index: usize) -> bool`

**Args** — Same as [`key_at`](#key_at).

**Returns** — True when a measurement at this width is available.

**Failure** — An index outside the list aborts the call.

### `top_of`

Find the top of a row relative to the start of the list.

`fn top_of(rows: &Rows, index: usize) -> f64`

**Args**
- `rows` — Current cache.
- `index` — A row index or the row count for the total height.

**Returns** — Sum of the heights before `index`.

**Failure** — An index above the row count aborts the call.

### `measure`

Apply a measurement and preserve the viewport anchor.

`fn measure(rows: &mut Rows, key: i64, width: f64, height: f64, offset: f64) -> f64`

**Args**
- `rows` — Cache to update.
- `key` — ID of the measured row.
- `width` — Width used for measurement.
- `height` — New height, including any gap or divider.
- `offset` — Current vertical offset.

**Returns** — The adjusted offset. A height change above the first visible
row keeps that row and its inset in place. If the inset no longer fits,
the row starts at the top of the viewport. Unknown keys, stale widths,
invalid heights and nonfinite totals leave the cache and offset unchanged.

### `invalidate`

Forget one measurement after its content changes.

`fn invalidate(rows: &mut Rows, key: i64, offset: f64) -> f64`

**Args** — Same as [`measure`](#measure) without width or height.

**Returns** — The adjusted offset after restoring the estimate.
An unknown key leaves the offset unchanged.

### `sync`

Replace the order and available width in one operation.

`fn sync(rows: &mut Rows, keys: &[i64], width: f64, offset: f64) -> Result<f64, Error>`

**Args**
- `rows` — Cache to update.
- `keys` — New key order. The cache copies the IDs.
- `width` — New available width.
- `offset` — Current vertical offset.

**Returns** — The adjusted offset. Rows retain their last measurement by key.
If the anchor was removed, the cache keeps the previous offset within
the new content. Use [`visible`](#visible) to clamp it to the viewport.

**Errors** — A duplicate key, invalid width or nonfinite total leaves the
original cache intact.

**Example — preserve the first visible key through a measurement and reorder**

```some-lang
import /fmt/raw as out;
import /unwrap;
import view/controls/virtual_list as virtual_list;

fn main() -> void {
    let @cache = virtual_list::rows(&[11, 22, 33, 44, 55], 160.0, 20.0).unwrap();
    let y = virtual_list::measure(&mut cache, 11, 160.0, 35.0, 41.0);
    let moved = virtual_list::sync(&mut cache, &[44, 33, 11, 55], 160.0, y).unwrap();
    let r = virtual_list::visible(&cache, moved, 40.0, 0);
    out::write_i64(y as i64);
    out::write_bytes(" ");
    out::write_i64(moved as i64);
    out::write_bytes(" ");
    out::write_i64(virtual_list::key_at(&cache, r.first));
    out::write_bytes("\n");
}
```

```output
56 21 33
```

## Composition

### `windowed`

Compose the requested rows with empty boxes for the unbuilt space.

`fn windowed<M>(range: RowRange, items: Array<View<M>>) -> Layout<M>`

**Args**
- `range` — Result of [`fixed`](#fixed) or [`visible`](#visible).
- `items` — Owned views for `range.first..range.end` in order. Set each
  row's height to the extent used in the range and use its stable key.

**Returns** — A fill-width column. The two empty boxes emit no labels
or actions. A fragment gives the built rows one logical parent. Keep the
outer column's spacing at zero.

**Failure** — A reversed range or an item count that differs from the
requested range aborts the call.

**Example — build only the visible actions**

```some-lang
import /fmt/raw as out;
import view;
import view/controls/virtual_list as virtual_list;

enum Msg { Pick(i64), Scroll(f64) }

fn scrolled(y: f64) -> Msg { Msg::Scroll(y) }

fn main() -> void {
    let range = virtual_list::fixed(100000, 32.0, 2560000.0, 128.0, 0);
    let @items = array::<View<Msg>>();
    for (i in range.first..range.end) {
        let id = i as i64;
        push(&mut items, button("Open").height(32).key(id).on_press(Msg::Pick(id)).into_view());
    }
    let body = virtual_list::windowed(range, move items).into_view();
    let port = scrollable(move body).offset_y(range.offset).on_scroll(scrolled).into_view();
    out::write_i64(len(&port.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
5
```

The four visible buttons and the scroll callback supply five bindings.
Store the new scroll offset in the application model before the next build.
The [tests](tests/virtual_list.lang) also exercise empty ranges, width changes,
duplicate keys and stale measurement replies.
