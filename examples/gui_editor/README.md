# Margins

Edit a UTF-8 text file in one continuous, scrollable document. Start with
an empty buffer or pass a file path. The [paragraph demo](#paragraph-demo)
remains available as a separate entry.

## Run

Install the [Qt backend dependencies](../../packages/view/qt/README.md#dependencies).
On Linux, install the Qt DBus development files and a desktop file chooser
portal. See [file dialogs](../../packages/view/qt/dialogs/README.md).
Run these commands from the repository root.

```sh
cargo build --locked --release --bin some-lang
target/release/some-lang build --manifest-path examples/gui_editor/some.toml -O2 -o /tmp/margins
/tmp/margins
```

Use `/tmp/margins /path/to/notes.txt` to open an existing file on startup.
You can also select **Open** or drop a local file into the window. If you
drop several files, Margins opens the first one.

1. Press Enter to split a paragraph.
2. Press Backspace at the start of a paragraph to join the two paragraphs.
3. Hold Shift while moving the caret to select a range across lines.
4. Select **Find** to search for literal text. Press Enter for the next match.
5. Press Escape to return to the selection. Type to replace the selected text.
6. Select **Save** to write the document.

Use Command on macOS and Ctrl on Linux. The shortcuts are N for New,
O for Open, S for Save, Shift+S for Save As, F for Find and W for Close.
Use the system editing shortcuts to undo, redo, select, copy, cut or paste.
**Unwrap** removes soft breaks. **Wrap** restores them. Narrow windows
hide some toolbar actions. The shortcuts still work.

The window title marks unsaved changes with an asterisk. New, Open and
Close ask whether to save, discard or cancel when the document has edits.
A failed save keeps the buffer open. The dialog offers **Cancel** and
**Save As**, even in a narrow window. **Save** checks the previous
contents before replacing a known file. This check does not lock out
concurrent writers. **Save As** writes to the destination you accept in
the file chooser. Choose a new name to keep both versions.

[workspace.lang](workspace.lang) builds the editor and the confirmation
dialog. [notebook.lang](notebook.lang) owns the document, file jobs and
search. [files.lang](files.lang) reads a file with [`/io`](../../std/io/README.md#read_file)
and saves a snapshot with [`/fs`](../../std/fs/README.md#write_atomic_if_unchanged).
The [document library](../../packages/view/document.md)
preserves existing line endings. The editor counts each hard break as
one byte in the status bar.

## Measure continuous editing

The [continuous probe](tests/continuous.lang) loads 10,000 paragraphs into
one editor. It jumps to the last paragraph and inserts one byte at a time.
After eight warm-up edits it reports the median and 95th percentile of 40
intervals from the Qt input method commit to the matching backing store
flush. The script checks the text after each presentation. It excludes the
desktop compositor and physical display.

```sh
target/release/some-lang build examples/gui_editor/tests/continuous.lang \
    --manifest-path examples/gui_editor/qt-test.toml -O2 -o /tmp/margins-continuous
QT_QPA_PLATFORM=offscreen QT_SCALE_FACTOR=1 SOME_WORKERS=1 /tmp/margins-continuous
QT_QPA_PLATFORM=offscreen QT_SCALE_FACTOR=2 SOME_WORKERS=1 /tmp/margins-continuous
```

## Paragraph demo

The separate outline example keeps a 10,000-paragraph working copy of
*The tide ledger* in memory. Closing this example discards all edits.

```sh
target/release/some-lang build --manifest-path examples/gui_editor/some.toml \
    --entry paragraphs -O2 -o /tmp/margins-paragraphs
/tmp/margins-paragraphs
```

1. Select a paragraph in the outline. The preview shows the selection in teal
   and up to three following paragraphs.
2. Click the field below the preview to change the paragraph. The preview wraps the text as you type.
3. Click **+ Paragraph** to insert a blank paragraph after the selection.
4. Use **Move up** or **Move down** to change its position.
5. Click **Delete** to remove the selected paragraph. The document always keeps at least one paragraph.
6. Use **Undo** and **Redo** to step through the last 100 changes. Each text commit counts as one change.
7. Click **Last** to reach the final paragraph.
8. Drag the scrollbar or use the wheel to browse the outline.

Each paragraph uses one single-line field. A selection stays within that
paragraph. Use the add button for a paragraph break. A narrow window moves
the outline above the preview and shortens the button labels.

[document.lang](document.lang) owns the paragraph order, text and history.
[editor.lang](editor.lang) builds the window with a
[virtual list](../../packages/view/controls/virtual_list.md) and
[a text field](../../packages/view/builders.md#text_input).
[paragraphs.lang](paragraphs.lang) starts the Qt backend for this demo.

## Test

The [notebook test](tests/notebook.lang) drops a temporary file into the
window, searches the document, replaces a match and saves. It cancels a
close and creates a conflict with an external write. It checks both
versions before it restores the previous file and saves on exit. The
[file test](tests/files.lang) checks the same conflict at the file API.
Both tests use disposable working directories under the test runner.

The paragraph model and headless tests cover reordering, history, stale edits,
UTF-8 excerpts and the scroll position after a resize. The [delayed
presentation test](tests/in_flight.lang) changes the selection, sends
input to the old controls, scrolls a focused row away and adds a paragraph
at the end. The Qt test edits a new
paragraph, applies undo and redo, moves the paragraph, resizes the window
and checks deletion and restoration. Both commands include the interpreter
and native builds at `-O0` and `-O2`. Use a fresh directory for the PNGs.

```sh
python3 tools/test-gui.py --only gui_editor --native
python3 tools/test-gui.py --qt --only qt/gui_editor --native --captures /tmp/margins-frames
```

## Measure edit latency

This probe uses the paragraph demo.

The [probe](tests/latency.lang) alternates two replacements at paragraph
10,000. It waits for each replacement to appear in the field and preview.
After eight warm-up edits it reports the 50th and 95th percentiles of
40 edits in milliseconds. It uses the nearest rank for each percentile.
The interval starts at the Qt input method
commit and ends at the backing store flush. It includes event delivery,
the model update, layout and CPU drawing. It excludes physical keyboard
input, the desktop compositor and display scanout.

```sh
target/release/some-lang build examples/gui_editor/tests/latency.lang \
    --manifest-path examples/gui_editor/qt-test.toml -O2 -o /tmp/margins-latency
QT_QPA_PLATFORM=offscreen QT_SCALE_FACTOR=1 SOME_WORKERS=1 /tmp/margins-latency
QT_QPA_PLATFORM=offscreen QT_SCALE_FACTOR=2 SOME_WORKERS=1 /tmp/margins-latency
```

To record elapsed time and peak resident memory, prefix a build or execution
command with `/usr/bin/time -l` on macOS or `/usr/bin/time -v` on Linux.
Put environment assignments before the time command.

## Measure continuous scrolling

This probe scrolls the outline in the paragraph demo.

The [scroll probe](tests/scroll.lang) uses the same editor and a private
Qt window. An independent task sends wheel events over the outline.
Use two workers so the sender can run while the UI task builds a frame.
Run this probe separately from the functional tests.

```sh
target/release/some-lang build examples/gui_editor/tests/scroll.lang \
    --manifest-path examples/gui_editor/qt-test.toml -O2 -o /tmp/margins-scroll
QT_QPA_PLATFORM=offscreen QT_SCALE_FACTOR=1 SOME_WORKERS=2 /tmp/margins-scroll
QT_QPA_PLATFORM=offscreen QT_SCALE_FACTOR=2 SOME_WORKERS=2 /tmp/margins-scroll
```

The steady phase requests 120 steps of 8 logical pixels at 16 ms intervals.
After the scrollbar reaches 960, the burst requests 240 steps of 46 logical
pixels at 4 ms intervals. The sender targets absolute deadlines. Each step
uses its actual posting time. The probe checks the final offset of 12,000
and clicks the first fully visible row. Expect `selected=262`.

At each presentation the probe reads the scrollbar through Qt's
accessibility interface. The model can be ahead of the displayed position.
The report uses cumulative displayed displacement, so a frame can account
for several original wheel events.

| Field | Meaning |
| --- | --- |
| `posted` | Number of original wheel events from the sender. |
| `delivered` | Number of wheel events that reached the UI task after queue coalescing. |
| `frames` | Number of presentations that advanced the scrollbar. |
| `peak outstanding` | Largest number of posted steps still awaiting observation just before a progress sample. |
| `flush interval` | Time between consecutive backing store flushes that advanced the scrollbar. |
| `wheel to observation` | Time from posting a wheel event to observing the first committed scrollbar value that includes its movement. |

The timing rows give the 50th and 95th percentiles in milliseconds.
Observation time includes the accessibility query and UI queue delay.
The probe excludes physical input and display scanout. A checkpoint
that stalls for 60 seconds aborts the probe.
