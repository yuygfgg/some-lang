# Desktop examples

[Control gallery](controls.lang) groups interactive controls into six tabs.
[Icon gallery](icons.lang) shows scalable symbols and custom SVG buttons.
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

## Explore the control gallery

```sh
target/release/some-lang build --manifest-path examples/gui/some.toml --entry controls -O2 -o /tmp/control-gallery
/tmp/control-gallery
```

1. On **Choices**, open **Destination** and type `pine`.
   Press Enter to select Pine Valley. Remove a map layer with its chip.
2. On **Values**, adjust **Level**. The vertical slider and both progress
   indicators follow the same value. Turn on **Indeterminate progress**
   to replace the ring with a spinner.
3. On **Calendar**, choose a day. The date picker shows the same date.
4. On **Records**, drag the divider, open a collection or sort the table by distance.
5. On **Colors**, adjust the hue or transparency. Use the popup to preview
   another color. Select **Cancel** to keep the previous color.
6. On **Inputs**, filter the destinations. The list and trip planner share
   the same selection.
7. Select **Examples** to fill the masked field. Use sample text only.
   Select **Show text** to see the characters.
8. Switch to **Dark mode**. Select **Reset** to restore the initial settings.

The gallery keeps changes in memory until the window closes.
[controls.lang](controls.lang) contains the model and pages.
[records.lang](records.lang) implements filtering, sorting and paging.
See the [control reference](../../packages/view/controls/README.md)
for individual imports and examples.

## Try the icon gallery

The gallery loads 35 bundled [SVG files](../../packages/view/controls/icons/)
and one inline drawing with [Qt Svg](../../packages/view/qt/README.md#static-svg).

```sh
target/release/some-lang build --manifest-path examples/gui/some.toml --entry icons -O2 -o /tmp/icon-gallery
/tmp/icon-gallery
```

1. Select a symbol to see it at five sizes.
2. Use the arrow keys to move focus in the grid. Press Enter to select.
3. Select **Download** to preview the arrow. The example transfers no files.
4. Select **Custom SVG** to preview a layered symbol.
5. Toggle **Dark mode**. The foreground changes. The orange and green parts
   keep their colors.

[icons.lang](icons.lang) contains the button examples and the inline SVG.
See the [icon reference](../../packages/view/controls/icons.md) to use the
same buttons in another application.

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
installation must include `macdeployqt6`, Qt Svg, Cocoa and JPEG support. The
[player](../gui_player/) also needs Qt Multimedia and its Darwin plugin.
Build the release compiler as shown above. Run this command from the
repository root.

```sh
python3 tools/package-gui.py counter --output /tmp/gui-apps
```

Double-click `/tmp/gui-apps/Counter.app` in Finder. The tool compiles with
`-O2`, bundles the required libraries and plugins, and verifies the ad hoc
signature. Use the app locally. The tool does not notarize it.

Choose `counter`, `scoreboard`, `forms`, `controls`, `icons`, `swatches`, `gallery`, `effects`, `archive`, `player` or `editor`.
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

To compare the 11 gallery frames across the interpreter and both native
builds, run the following command.

```sh
python3 tools/test-gui.py --qt --only qt/gui/controls --native --captures /tmp/control-frames
```
