# Station archive

Browse 100,000 simulated readings from eight weather stations. The table
keeps its heading and footer in place while you scroll. Only the visible
rows and at most one extra row on each side have controls.

## Run

Install the [Qt backend dependencies](../../packages/view/qt/README.md#dependencies).
Run these commands from the repository root.

```sh
cargo build --locked --release --bin some-lang
target/release/some-lang build --manifest-path examples/gui_lists/some.toml -O2 -o /tmp/station-archive
/tmp/station-archive
```

1. Select a row to see its ID and station in the footer.
2. Click **Go to ID** to jump to reading 80000. Enter any ID from 1 to
   100000 to choose a different reading.
3. Click **Oldest first** to reverse the order. The top reading stays in
   place when enough rows follow it.
4. Drag the scrollbar or use the wheel to scroll. With the scrollbar
   focused, use the arrow keys, Home or End.
5. Resize the window. Narrow windows omit columns and toolbar actions.
6. Close the window to exit.

[archive.lang](archive.lang) builds the table with the
[virtual list](../../packages/view/controls/virtual_list.md).
[records.lang](records.lang) computes one sample at a time from its stable
ID. [main.lang](main.lang) starts the Qt window.

## Test

The model and [headless](../../packages/view/headless/) tests need no Qt
installation. The tests check row limits, the input field, wheel events,
dragging, resize behavior and the final visible rows.

```sh
target/release/some-lang build --manifest-path examples/gui_lists/tests.toml --entry model -O0 -o /tmp/station-model
/tmp/station-model
target/release/some-lang build --manifest-path examples/gui_lists/tests.toml --entry headless -O0 -o /tmp/station-headless
SOME_WORKERS=1 /tmp/station-headless
```

To check the same script in the interpreter, raise the instruction budget.
This run can take several minutes.

```sh
SOME_WORKERS=1 target/release/some-lang run --instruction-limit 50000000 --manifest-path examples/gui_lists/tests.toml --entry headless
```

The Qt test sends a wheel event, selects reading 80000, switches to the
dark theme and resizes the window. It closes the window after the last
frame. Supply up to three PNG paths to save the initial, dark and narrow
views from the renderer. A successful test exits with status zero.

```sh
target/release/some-lang build --manifest-path examples/gui_lists/qt-test.toml -O2 -o /tmp/station-test
QT_QPA_PLATFORM=offscreen SOME_WORKERS=1 /tmp/station-test /tmp/light.png /tmp/dark.png /tmp/narrow.png
```
