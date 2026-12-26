# Plain text documents

Use `import view;` to access `document::Document` and the
[multiline editor](builders.md#text_editor). The application owns the
document through a shared buffer. The document keeps the text, selection
and undo history when the application removes the editor from the view.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Create a document | [`Document`](#document-struct) · [`empty`](#empty) · [`from`](#from) |
| Share with a view | [`Buffer`](#buffer-struct) · [`buffer`](#buffer) · [`try_with`](../../std/sync/README.md#try_with) |
| Read text | [`count`](#count) · [`length`](#length) · [`start`](#start) · [`locate`](#locate) · [`paragraph`](#paragraph) · [`slice`](#slice) |
| Save | [`serialize`](#serialize) · [`modified`](#modified) · [`mark_saved`](#mark_saved) |
| Find and select | [`Selection`](#selection-struct) · [`find`](#find) · [`selection`](#selection) · [`select`](#select) |
| Edit | [`replace`](#replace) · [`type_text`](#type_text) · [`Change`](#change-struct) · [`revision`](#revision) · [`last_change`](#last_change) |
| History | [`can_undo`](#can_undo) · [`undo`](#undo) · [`can_redo`](#can_redo) · [`redo`](#redo) |
| Layout | [`configure`](#configure) · [`reset_heights`](#reset_heights) · [`measured`](#measured) · [`height`](#height) · [`set_height`](#set_height) · [`top`](#top) · [`at_y`](#at_y) |

Read the [UTF-8 tutorial](../../skills/some-lang/references/03-collections.md#34-byte-representation-of-text)
and the [shared storage guide](../../skills/some-lang/references/10a-sharing.md).
Use [`text_input`](builders.md#text_input) for a single line.

## Document ownership

### `Document` struct

Own the paragraphs, selection, edit history and layout measurements.

`struct Document`

All fields are private. Each hard line break ends one paragraph. An empty
document has one empty paragraph. A final line break adds an empty
paragraph at the end. Soft wrapping changes the height of a paragraph
without changing the text.

All offsets count UTF-8 bytes from zero. Each hard break counts as one LF
byte. Ranges include the first byte and exclude the end position. Use
[serialization](#serialize) to recover the original file endings.

The paragraph tree indexes row numbers, byte offsets and heights.
Lookups take logarithmic time. An edit replaces the affected paragraphs
and keeps the others, including their measurements. Editing one long
paragraph can still require copying and measuring that whole paragraph.

### `empty`

Create an empty document with the caret at byte zero.

`fn empty() -> Document`

**Returns** — A saved document with LF line endings and empty history.

### `from`

Read a UTF-8 file into a new document.

`fn from(data: &[u8]) -> Result<Document, utf8::Utf8Error>`

**Args**
- `data` — Borrowed UTF-8 file bytes. The document copies the text.

**Returns** — A saved document with the caret at byte zero and empty
history. The reader recognizes LF, CRLF, CR, NEL, U+2028 and U+2029.
New breaks use the first ending in the file. A file without a break
uses LF.

**Errors** — Invalid UTF-8 returns the byte offset of the first malformed
sequence in the input file.

### `Buffer` struct

Share a document with an editor under a stable identity.

`struct Buffer { id: i64; data: Shared<Document>; }`

- `id` — Application key. Keep it stable for this document. Choose a
  different key when replacing the document in the same editor.
- `data` — Shared owner of the document. Cloning a buffer retains the
  same document, selection and history.

Each mounted editor keeps its own scroll position and input method
preedit. Editors that share a buffer also share the selection. Bind
[`.on_edit(...)`](builders.md#on_edit) when a change in one window
must rebuild other views of the same text.

The UI task needs exclusive access while processing input and measuring
text. Keep claims short. Release each claim before returning from
`update` or `view`. Send owned file bytes to a worker for asynchronous
saving. Do not hold a claim while waiting for file I/O.

### `buffer`

Transfer a document into shared storage.

`fn buffer(id: i64, d: Document) -> Buffer`

**Args**
- `id` — Stable document key.
- `d` — Document to move into the buffer.

**Returns** — One handle. The last handle or active claim keeps the
document alive.

**Example — Read an edit through a second handle**

```some-lang
import view;
import /sync;
import /unwrap;
import /fmt as fmt;

fn main() -> void {
    let file = document::buffer(7, document::empty());
    let edit = clone(&file);
    let _ = edit.data.try_with_mut(|d| document::type_text(d, "one\ntwo", 10)).unwrap();
    let n = file.data.try_with(|d| document::count(d)).unwrap();
    @(fmt::println) { n };
}
```

```output
2
```

## Read text

### `count`

Count the paragraphs.

`fn count(d: &Document) -> usize`

**Args**
- `d` — Document to inspect.

**Returns** — At least one paragraph, including empty paragraphs.

### `length`

Count the bytes in the document with LF endings.

`fn length(d: &Document) -> usize`

**Args**
- `d` — Document to inspect.

**Returns** — The insertion offset at the end of the text. File bytes
can occupy more space.

### `start`

Locate the first byte of a paragraph.

`fn start(d: &Document, i: usize) -> usize`

**Args**
- `d` — Document to inspect.
- `i` — Paragraph index from zero through `count(d)`.

**Returns** — The start offset. The index `count(d)` returns `length(d)`.

**Failure** — An index above `count(d)` aborts the call.

### `locate`

Find the paragraph containing a byte offset.

`fn locate(d: &Document, offset: usize) -> usize`

**Args**
- `d` — Document to inspect.
- `offset` — Byte offset in the text with LF endings.

**Returns** — The zero-based paragraph index. A break belongs to the
preceding paragraph. An offset at or past the end returns the last index.

### `paragraph`

Borrow one paragraph without its ending.

`fn paragraph(d: &Document, i: usize) -> &[u8]`

**Args**
- `d` — Document that owns the bytes.
- `i` — Paragraph index below `count(d)`.

**Returns** — A UTF-8 slice. Finish reading it before modifying the document.

**Failure** — An index outside the document aborts the call.

### `slice`

Copy a byte range with LF endings.

`fn slice(d: &Document, first: usize, end: usize) -> Array<u8>`

**Args**
- `d` — Source document.
- `first` — Start offset on a UTF-8 character boundary.
- `end` — Exclusive end offset on a UTF-8 character boundary.

**Returns** — Owned UTF-8 bytes. Equal endpoints produce an empty array.

**Failure** — A reversed range, an offset above `length(d)` or a split
UTF-8 character aborts the call.

**Example — Locate a paragraph in a CRLF file**

```some-lang
import view;
import /fmt as fmt;
import /unwrap;

fn main() -> void {
    let d = document::from("one\r\ntwo\r\n").unwrap();
    let row = document::locate(&d, 4);
    let value = document::slice(&d, 0, 7);
    @(fmt::println) { "{} {}", row, document::start(&d, row) };
    @(fmt::println) { document::paragraph(&d, row) };
    @(fmt::println) { &value[..] };
}
```

```output
1 4
two
one
two
```

## Saving

### `serialize`

Copy bytes for a UTF-8 file.

`fn serialize(d: &Document) -> Array<u8>`

**Args**
- `d` — Source document.

**Returns** — Owned file bytes. New breaks use the document preference.
Existing breaks retain their original endings, including mixed endings.
If an edit puts a lone CR directly before a lone LF, serialization writes
CRLF then LF to preserve both breaks. The function adds no trailing break.
It leaves the saved state unchanged.

### `modified`

Check whether the current history position differs from the saved position.

`fn modified(d: &Document) -> bool`

**Args**
- `d` — Document to inspect.

**Returns** — True after an edit away from the saved position. Undo or
redo can return to that position. Selection changes have no effect.

### `mark_saved`

Record the current history position as saved.

`fn mark_saved(d: &mut Document) -> void`

**Args**
- `d` — Document whose current text was saved successfully.

**Effect** — Clear the modified state and end the current typing group.
For asynchronous writes, check the document ID and [revision](#revision)
against the snapshot that the worker wrote before calling this function.

**Example — Check the bytes before marking a save**

```some-lang
import view;
import /bytes as bytes;
import /fmt as fmt;
import /unwrap;

fn main() -> void {
    let @d = document::from("one\r\n").unwrap();
    let _ = document::replace(&mut d, 4, 4, "two\n");
    let file = document::serialize(&d);
    if (!bytes::equal(&file[..], "one\r\ntwo\r\n")) { abort(); }
    document::mark_saved(&mut d);
    @(fmt::println) { document::modified(&d) };
}
```

```output
false
```

## Find and select

### `Selection` struct

Describe a directional selection with two UTF-8 byte offsets.

`struct Selection { anchor: usize; cursor: usize; }`

- `anchor` — Fixed end when extending a selection.
- `cursor` — Active end. It can precede the anchor. Equal offsets place
  a caret.

### `find`

Find the first literal match at or after a byte offset.

`fn find(d: &Document, needle: &[u8], from: usize) -> Option<Selection>`

**Args**
- `d` — Document to search.
- `needle` — Nonempty UTF-8 text. Use LF to match a hard break.
- `from` — Start offset on a UTF-8 character boundary.

**Returns** — A forward selection or `None` for invalid input or no match.
The search is case sensitive. It can match across paragraphs. It stops
at the end and leaves the selection unchanged.

### `selection`

Read the current selection.

`fn selection(d: &Document) -> Selection`

**Args**
- `d` — Document to inspect.

**Returns** — Both endpoints, including their direction.

### `select`

Set the selection or move the caret.

`fn select(d: &mut Document, anchor: usize, cursor: usize) -> bool`

**Args**
- `d` — Document to update.
- `anchor` — Fixed offset on a UTF-8 character boundary.
- `cursor` — Active offset on a UTF-8 character boundary.

**Returns** — True after setting both endpoints and ending the typing
group. An offset past the end or inside a UTF-8 character returns false
and leaves the document unchanged.

**Example — Select a match across a paragraph break**

```some-lang
import view;
import /fmt as fmt;
import /unwrap;

fn main() -> void {
    let @d = document::from("east\r\nwest").unwrap();
    let hit = document::find(&d, "st\nwe", 0).unwrap();
    let _ = document::select(&mut d, hit.anchor, hit.cursor);
    let s = document::selection(&d);
    @(fmt::println) { "{} {}", s.anchor, s.cursor };
}
```

```output
2 7
```

## Editing

### `replace`

Replace a range as one undo step.

`fn replace(d: &mut Document, first: usize, end: usize, insertion: &[u8]) -> bool`

**Args**
- `d` — Document to edit.
- `first` — First byte to replace.
- `end` — Exclusive end. Use `first` to insert without removing text.
- `insertion` — UTF-8 text. Use an empty slice to delete the range.

**Returns** — True when the text changes. A valid replacement places
the caret after the inserted text. A replacement with identical text
returns false and still moves the caret.

**Failure** — Invalid UTF-8 or an invalid range returns false and leaves
the document unchanged. The range must satisfy the [slice rules](#slice).

### `type_text`

Replace the selection with committed keyboard input.

`fn type_text(d: &mut Document, data: &[u8], time_ms: u64) -> bool`

**Args**
- `d` — Document to edit.
- `data` — Committed UTF-8 bytes. Keep input method preedit text outside
  the document.
- `time_ms` — Input timestamp in monotonic milliseconds.

**Returns** — The same result as [`replace`](#replace). Adjacent
insertions without hard breaks merge into one history step if each
timestamp is at most 750 ms after the previous one. Replacing a selection,
moving the caret explicitly or saving ends the typing group.

### `Change` struct

Describe the last change in bytes with LF endings.

`struct Change { start: usize; removed: usize; inserted: usize; }`

- `start` — First changed offset.
- `removed` — Number of bytes removed at `start` in the previous revision.
- `inserted` — Number of bytes now present in their place.

### `revision`

Read the sequence number of the current text.

`fn revision(d: &Document) -> u64`

**Args**
- `d` — Document to inspect.

**Returns** — Zero initially. Every content change advances the number,
including undo and redo. Selection and measurement updates leave it unchanged.

### `last_change`

Read the range changed by the most recent edit, undo or redo.

`fn last_change(d: &Document) -> Change`

**Args**
- `d` — Document to inspect.

**Returns** — All zeros before the first edit. Each keystroke reports
its own range even when history merges adjacent insertions. Apply this
range only to the immediately preceding revision. Read a fresh snapshot
if the consumer missed an intermediate revision.

## History

The document retains the last 256 undo steps. A new edit after undo
discards the redo branch. Each step owns the displaced text and records
both selection directions.

### `can_undo`

Check for an earlier history step.

`fn can_undo(d: &Document) -> bool`

**Args**
- `d` — Document to inspect.

**Returns** — True if undo can change the document.

### `undo`

Reverse the last edit or typing group.

`fn undo(d: &mut Document) -> bool`

**Args**
- `d` — Document to edit.

**Returns** — True after restoring the previous text and selection.
An empty history returns false.

### `can_redo`

Check for an undone history step.

`fn can_redo(d: &Document) -> bool`

**Args**
- `d` — Document to inspect.

**Returns** — True if redo can change the document.

### `redo`

Reapply the last undone edit or typing group.

`fn redo(d: &mut Document) -> bool`

**Args**
- `d` — Document to edit.

**Returns** — True after restoring the edited text and selection.
An empty redo branch returns false.

**Example — Undo a group and inspect its change**

```some-lang
import view;
import /fmt as fmt;

fn main() -> void {
    let @d = document::empty();
    let _ = document::type_text(&mut d, "a", 10);
    let _ = document::type_text(&mut d, "b", 40);
    let _ = document::undo(&mut d);
    let change = document::last_change(&d);
    @(fmt::println) { "{} {}", document::revision(&d), change.removed };
    let _ = document::redo(&mut d);
    @(fmt::println) { document::paragraph(&d, 0) };
}
```

```output
3 2
ab
```

## Paragraph measurements

The editor maintains a single height index per document. Use the following
operations for custom text layout. All dimensions use logical units.
New documents estimate one unit per paragraph until the first configuration.

### `configure`

Select the active text layout parameters.

`fn configure(d: &mut Document, width: f64, size: f64, flags: u32, estimate: f64) -> void`

**Args**
- `d` — Document with the height index.
- `width` — Available line width. Use zero for unwrapped text.
- `size` — Positive font size.
- `flags` — [Text layout flags](platform/README.md#textrequest-struct).
- `estimate` — Positive estimated paragraph height before measurement.

**Effect** — Keep measurements if all parameters match. Otherwise invalidate
the index in constant time. Each later query uses the estimate until the
affected paragraph receives a new measurement.

**Failure** — A nonpositive estimate or nonfinite estimated total aborts
the call.

### `reset_heights`

Discard measurements after an external font or layout change.

`fn reset_heights(d: &mut Document, estimate: f64) -> void`

**Args**
- `d` — Document with the height index.
- `estimate` — Positive default paragraph height.

**Effect** — Update the estimate and invalidate all measurements, even
when the estimate is unchanged.

**Failure** — A nonpositive estimate or nonfinite estimated total aborts
the call.

### `measured`

Check whether one paragraph has a current height measurement.

`fn measured(d: &Document, i: usize) -> bool`

**Args**
- `d` — Document to inspect.
- `i` — Paragraph index below `count(d)`.

**Returns** — True if the active configuration has a measurement for the
current paragraph text.

**Failure** — An invalid index aborts the call.

### `height`

Read one effective paragraph height.

`fn height(d: &Document, i: usize) -> f64`

**Args**
- `d` — Document to inspect.
- `i` — Paragraph index below `count(d)`.

**Returns** — The measured height or the estimate.

**Failure** — An invalid index aborts the call.

### `set_height`

Store the measured height of a paragraph.

`fn set_height(d: &mut Document, i: usize, h: f64) -> void`

**Args**
- `d` — Document with the active configuration.
- `i` — Paragraph index below `count(d)`.
- `h` — Positive finite height, including all wrapped lines.

**Effect** — Adjust the cumulative heights above later paragraphs.
Ignore an invalid index or height.

### `top`

Locate a paragraph vertically.

`fn top(d: &Document, i: usize) -> f64`

**Args**
- `d` — Document to inspect.
- `i` — Paragraph index from zero through `count(d)`.

**Returns** — Distance from the document origin to the top edge.
Use `count(d)` for the total height.

**Failure** — An index above `count(d)` aborts the call.

### `at_y`

Find the paragraph at a vertical coordinate.

`fn at_y(d: &Document, y: f64) -> usize`

**Args**
- `d` — Document to inspect.
- `y` — Finite distance from the document origin.

**Returns** — The paragraph whose top edge is at or above `y` and whose
bottom edge is below it. Coordinates outside the document clamp to the
first or last paragraph.

**Example — Locate a row after measuring wrapped text**

```some-lang
import view;
import /fmt as fmt;
import /unwrap;

fn main() -> void {
    let @d = document::from("one\ntwo\nthree").unwrap();
    document::configure(&mut d, 160.0, 15.0, 16, 20.0);
    document::set_height(&mut d, 0, 40.0);
    let row = document::at_y(&d, 50.0);
    @(fmt::println) { "{} {}", row, document::top(&d, row) as usize };
}
```

```output
1 40
```
