# Swatches, Counter, Scoreboard and Reading Room

[Swatches](swatches.lang) opens a palette with 24 colors. [Counter](counter.lang)
shows the same application loop with three buttons and one integer.
[Scoreboard](scoreboard.lang) shares a counter between two windows.
[Reading Room](forms.lang) uses five form controls to adjust a reading view.

## Run

Install the [Qt backend dependencies](../../packages/view/qt/README.md#dependencies).
Run these commands from the repository root.

```sh
cargo build --locked --release --bin some-lang
target/release/some-lang build --manifest-path examples/gui/some.toml --entry swatches -O2 -o /tmp/swatches
/tmp/swatches
```

1. Select a tile. The inspector shows its color and name.
2. Edit the name. The name stays with the color when the order changes.
3. Drag a tile onto another tile. Alternatively, focus the grid with Tab.
   Use the arrow keys to select a tile. Hold Shift while pressing an arrow
   key to move it.
4. Select **View** to change the grid density, switch themes or restore
   the original order. Escape closes the menu.
5. Select **Shuffle**. Scroll the colors under the translucent toolbar.
6. Narrow the window. The inspector moves below the grid.

Close the window to discard the changes. To run the smaller example, use
the following commands.

```sh
target/release/some-lang build --manifest-path examples/gui/some.toml --entry counter -O2 -o /tmp/counter
/tmp/counter
```

Use **+** and **-** to change the count. Select **Reset** to return to zero.
Use Tab and Shift+Tab to move focus. Press Enter or Space to activate a button.

## Share a score between two windows

```sh
target/release/some-lang build --manifest-path examples/gui/some.toml --entry scoreboard -O2 -o /tmp/scoreboard
/tmp/scoreboard
```

The board opens beside the controls when the desktop permits it.
You can move either window without moving the other.

1. Select **Add point** on the board. Both windows show the new score.
2. Select **Full screen** on the board to fill the display.
3. Select **Restore** to return to the regular window.
4. Close the board. The controls stay open.
5. Select **Show board**. The new window shows the same score.
6. Close the controls with a nonzero score. The controls ask for confirmation.
7. Select **Continue** to keep the score or **Discard** to close both windows.

[score.lang](score.lang) owns the shared model, the two views and the
confirmation state. The score stays in memory until the application exits.

## Try the form controls

```sh
target/release/some-lang build --manifest-path examples/gui/some.toml --entry forms -O2 -o /tmp/reading-room
/tmp/reading-room
```

1. Turn on **Dark mode** to change the theme.
2. Drag the **Page** slider to change the passage. The progress bar tracks the page.
3. Use the arrow keys while the slider has focus to move by one page.
4. Select **Monospace** to use a fixed-width font.
5. Clear **Show page numbers** to hide the counter.

See [forms.lang](forms.lang) for the reader model and layout.
The [form controls](../../packages/view/controls/forms.md) use standard
button activation, canvas drawing and custom widgets.

## Build a macOS application

Install the Xcode Command Line Tools. Put `qtpaths6` on `PATH`. Its Qt
installation must include `macdeployqt6`, Cocoa and JPEG support. The
[player](../gui_player/) also needs Qt Multimedia and its Darwin plugin.
Build the release compiler as shown above. Run this command from the
repository root.

```sh
python3 tools/package-gui.py counter --output /tmp/gui-apps
```

Double-click `/tmp/gui-apps/Counter.app` in Finder. The tool compiles with
`-O2`, bundles the required libraries and plugins, and verifies the ad hoc
signature. Use the app locally. The tool does not notarize it.

Choose `counter`, `scoreboard`, `forms`, `swatches`, `gallery`, `effects`, `archive`, `player` or `editor`.
Omit `--output` to use the example's `build` directory. The tool refuses
to replace an existing app. To reuse a binary built with the same Qt
version, add `--binary /tmp/counter` to the counter command.

## Where to look

[The palette application](library.lang) owns the color names, selection,
order and appearance. [The palette control](../../packages/view/controls/palette.lang)
owns drag and keyboard interactions. [The counter](count.lang) shows how
to build a view and handle a message. Both programs use the
[view library](../../packages/view/README.md).

Run the window tests without interacting with the desktop.

```sh
python3 tools/test-gui.py --qt --only qt/gui --native
```

The tests activate controls through Qt, check the resulting models and
verify the captured frames. They also exercise [bidirectional text](tests/bidi.lang),
[background work](tests/jobs.lang) and [two readers with a timer](tests/subscription.lang)
with one worker. Add `--captures /tmp/gui-frames` to keep the example
images under a new directory for each test and execution mode.
