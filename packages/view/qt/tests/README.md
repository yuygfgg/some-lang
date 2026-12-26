# Qt window tests

Run these commands from the repository root after building the compiler.
Install the [backend dependencies](../README.md#dependencies) first.

```sh
cargo build --locked --release --bin some-lang
python3 packages/view/qt/tests/run.py
```

The script runs the Rust interpreter and native builds at `-O0` and `-O2`.
It uses one worker and the Qt offscreen plugin by default. Each run opens a
test window, submits five frames and requests an orderly close. A successful
run prints the platform, execution mode, scale and PNG dimensions. The test
package retains the submitted raster image. It never captures the desktop.

The offscreen tests ignore host scale and DPI overrides. The window test
checks the PNG against the requested scale and a 320 × 240 logical window.
Native display servers can resize the window or apply another display
scale. On those platforms the test reports the resulting PNG size.

Offscreen tests also close a hidden window with a frame pending. Separate
cases submit an invalid drawing sequence, split a UTF-8 character in a
document replacement and exceed the input byte limit.
Each case checks that the window exits and releases the waiting task.
The final case runs eight application lifetimes in a single process.
The script configures two virtual screens in a temporary directory.
The offscreen plugin keeps the display and clipboard private.

Use `--backend run` for a quick check. Repeat `--scale` to test specific Qt
scale multipliers. `--timeout` sets a per-command timeout in seconds.
To repeat the native test with three workers, run the following command.

```sh
python3 packages/view/qt/tests/run.py --backend O2 --workers 3
```

## Combined GUI suite

The [suite runner](../../../../tools/test-gui.py) discovers the headless tests
from project manifests. Use `--qt` for offscreen windows, pixel checks and
the example applications. Use `--media` for Qt Multimedia and the player.
Media tests require FFmpeg with the libx264 and AAC encoders and a desktop session.
The runner requires Python 3.11 or later. It uses temporary directories
for executables and images. Add `--captures DIR` to keep the example
frames under `DIR/<test>/<mode>`. Use a fresh destination for each run.
The runner saves only PNG files from the test windows.

```sh
python3 tools/test-gui.py --qt --media --list
python3 tools/test-gui.py --only view/tests
python3 tools/test-gui.py --qt --only qt --native
python3 tools/test-gui.py --media --only media --backend O2
python3 tools/test-gui.py --qt --only qt/gui --backend O2 --captures /tmp/gui-frames
```

By default the interpreter runs each test. `--native` adds `-O0` and `-O2`.
Use `--backend` for one execution mode. Repeat `--only` to select several
groups or tests. A failure does not prevent the remaining tests from running.

When several execution modes run together, the runner compares the PNG
files from each fixed offscreen checkpoint against the first successful
mode. The files must match byte for byte within that run. Use `--captures`
to inspect differences. The player checks decoded frames and control
positions separately because playback time can vary.

## Native display servers

Use the desktop platform plugin to exercise real window integration.
Desktop runs skip clipboard tests by default. Use `--private-clipboard` only
on an isolated display. The test overwrites the contents of that clipboard.

```sh
python3 packages/view/qt/tests/run.py --platform cocoa
python3 packages/view/qt/tests/run.py --platform wayland
python3 packages/view/qt/tests/run.py --platform xcb
```

Run the first command on macOS. Run the other commands in the corresponding
Linux desktop session. Use Xvfb and a headless Weston compositor on Linux CI
hosts without a physical screen.

```sh
xvfb-run -a python3 packages/view/qt/tests/run.py --platform xcb --private-clipboard
```

Use [wayland.sh](wayland.sh) to start a private Weston compositor. Use
a Weston build that accepts `--renderer=pixman`, such as Weston 14 or
16. The wrapper returns the test command's exit status and stops the compositor.
The first command works without a display. The second gives Weston an
input seat through Xvfb for the clipboard tests.

```sh
packages/view/qt/tests/wayland.sh \
    python3 packages/view/qt/tests/run.py --platform wayland
xvfb-run -a packages/view/qt/tests/wayland.sh --x11 \
    python3 packages/view/qt/tests/run.py --platform wayland --private-clipboard
```

## Coverage

[window.lang](window.lang) checks setup failure, waiter replacement, text
measurement, frame ownership and ordering, image load errors, timers and
the close handshake.
[driver.cpp](driver.cpp) sends pointer, wheel, keyboard and input method
events to the actual Qt window. It queries the semantic tree and verifies
selection across a character that occupies two UTF-16 code units. The
offscreen run checks copy, cut and paste on its private clipboard.

Both desktop and offscreen runs check native document start and end
shortcuts in a text field. After moving focus to a slider, they verify
physical Home and End presses and releases, with and without Control.
The tests also check a burst of wheel events. They
verify total motion, reversals, active axes, position changes, modifiers,
gesture boundaries and intervening key events. They also test accessible
group activation, slider values, step requests and disabled controls.

[lifecycle.lang](lifecycle.lang) checks cancellation before startup, hidden
and exposed window updates, one-shot timers and a measurement request that
can race with shutdown. It repeats the wheel and control checks in a
virtual desktop session.
The test blocks display update events after an idle refresh. It submits
two scenes through the backend. The first must appear during the block.
The second must wait for the next refresh. The worker checks presentation
events at each step.
The window moves between virtual screens at 96 and
144 DPI. Each move checks the new scale, raster size and accessible text
geometry. [lifecycle.cpp](lifecycle.cpp) sends combined edit, selection and
preedit events. The checks cover focus loss, non-text clipboard data,
separator-only and mixed text pastes, UTF-16 surrogate pairs and disabled
fields. At both scales the test matches
each Latin and Hebrew character to its screen rectangle. It compares the
input method's selection anchor with the measured caret position.

The multiline check selects across paragraphs and reads the selection
through the input method and accessibility interfaces. It replaces a
supplementary character, retains the document for a read-only frame
and tests Copy. It also checks hidden paragraphs, a request to scroll
to a substring, multiline paste, key bindings and click counts.
Two windows use the same field ID to verify that only the window
with keyboard focus accepts an input method commit.

The [input tests](editor.cpp) check right and middle pointer buttons,
cursor shape, function keys, letter keys and a Control+Alt text commit.
They send Qt drag events with synthetic paths. A mixed local and remote
drop must deliver no paths. The tests enable and disable drops on a live
window.

The [multiline application](../../../../examples/gui/tests/multiline.lang)
checks the model, input method and accessible text after each edit.
It cuts one displayed selection twice, restores the selection through
undo and redo, commits composed text across paragraphs and deletes a
joined emoji in one step. Its captured frames include a word-wrapped
selection and a selection scrolled away from the caret. The final
click uses the displayed paragraph coordinates during composition.

The offscreen test installs a process-local accessibility update handler.
It checks the target ID for reorder, name, location, state, focus, text,
selection, caret and numeric value notifications. It compares text positions
with the current accessible field. It checks group focus and activation,
slider queries, step requests and absolute values. The tests also toggle
checkboxes, radio buttons and switches. They verify that progress values
are read-only. Disabled controls must
reject those requests. The test restores the previous handler and
activation state. If the offscreen plugin cannot activate notifications,
the test reports that limitation and still checks the accessible tree.

The [Scoreboard test](../../../../examples/gui/tests/windows.lang) changes
the score in an additional window. It hides the board with work pending
and checks that the main window still updates. It closes and reopens the
board, checks the new frame sequence and switches to fullscreen and back.
It cancels a main window close before confirming a second request.
The test saves the two windows as `controls.png` and `board.png`.
A separate offscreen window checks the size limits and all four window
modes without submitting a frame.

The [counter integration test](../../../../examples/gui/tests/smoke.lang) uses
[driver.lang](driver.lang) to locate a button by its accessible name. The
driver sends a mouse press and release at the center of that button. This
works when a window manager changes the size before the first frame.
The test checks the committed label before and after the click. A model
can change while the window still shows an earlier frame.
The driver accepts UTF-8 text for composition and commit. A composition
cursor must point to a UTF-8 byte boundary.

These probes exercise Qt APIs. They can check the cursor rectangle
without opening an input method's candidate panel.

## macOS results on 2026-12-26

The Cocoa window test passed with Qt 6.11.2 on Apple silicon. The
interpreter and native builds at `-O0` and `-O2` each ran at both scale
multipliers. On the 2× display the 320 × 240 window produced images of
640 × 480 and 960 × 720 pixels. These tests left the desktop clipboard
unchanged.

## Linux results on 2026-12-26

Two isolated QEMU guests ran the window test and the counter on Weston
Wayland and Xvfb X11. Both passed with scale multipliers of 1 and 1.5.

| Guest | Execution path |
| --- | --- |
| Debian 13 x86-64, Qt 6.8.2, Weston 14 | Linux ELF, window at `-O0` and `-O2`, counter at `-O2` |
| Alpine 3.25.1 arm64, Qt 6.12.1, Weston 16 | Rust interpreter on macOS with the Linux C host in the guest |

A temporary macOS compiler build produced Linux objects. CMake compiled
the Qt shims and linked the ELF programs inside Debian. These runs tested
the Linux backend. They did not build the compiler inside either guest.

On Alpine, the Linux C host ran the wheel, clipboard, input method and
accessibility checks on both displays. X11 produced 320 × 240 and 480 × 360
images. The Weston kiosk shell gave each window the full output. After
rounding, the corresponding images measured 1024 × 600 and 1025 × 600.
The offscreen lifecycle, hidden window, render error and overflow tests
passed with three workers.

The [Swatches test](../../../../examples/gui/tests/interaction.lang) passed
on X11 with Noto CJK and Noto Emoji. The bidirectional text and subscription
tests passed on Wayland at 1.5×. The [raster test](../renderer_tests/README.md)
exposed a line width error with DejaVu Sans. The corrected renderer
passed the original check and the new font-dependent wrapping checks.

Debian also passed copy, cut and paste on isolated displays. The
[player](../../../../examples/gui_player/tests/run.py) passed the frame checks
after pause, seek, rewind and resize on both display servers. The source
was a silent 960 × 540 H.264 clip at 12 fps. For the separate
[playback test](../media/tests/playback.py), use `--low-rate` on
slow virtual machines. Under software emulation the first paint of the
two-second 720p clip could take longer than the clip itself.

### Desktop clients

Run [desktop.py](desktop.py) on Linux with one or both interactive
examples. Each check starts a separate Xvfb display, D-Bus session and
temporary home. The driver sets the input engine only in that session.
The application must open the window in the process that the driver starts.

Install Python 3, PyGObject, the AT-SPI 2 and GDK 3 bindings, Python
Xlib, Xvfb with XTEST, `xvfb-run`, `xauth`, `dbus-run-session`, `gdbus`,
the AT-SPI registry and the Qt XCB plugin. Swatches also requires the
Qt IBus plugin, IBus with its GTK 3 panel, libpinyin, `gsettings`, dconf
and a font with Chinese glyphs. The input test reads the preedit and
caret rectangle from `qt.qpa.input.methods` debug messages. Use a build
that emits these messages, such as Qt 6.12.1.

```sh
target/release/some-lang build --manifest-path examples/gui/some.toml --entry counter -O2 -o /tmp/counter
target/release/some-lang build --manifest-path examples/gui/some.toml --entry swatches -O2 -o /tmp/swatches
python3 packages/view/qt/tests/desktop.py --counter /tmp/counter \
    --swatches /tmp/swatches --output /tmp/view-desktop
```

The driver runs at 1× and 1.5×. Pass `--scale 1` for a single scale.
Omit `--output` to discard the application logs and private display images.

The Alpine X11 guest ran the original application entry points on a private
Xvfb display with a private D-Bus session. These runs used the Linux Qt
host and the macOS interpreter. The applications did not link the Qt test
driver. An external AT-SPI 2.62.2 client found the windows by process ID.

- At 1× and 1.5×, the client activated **+** and **Reset** in Counter. It
  read back 0, 1 and 0 from the label.
- In Swatches, the client focused **Color name** and selected `Cobalt`.
  The X server sent the five keys in `nihao` to IBus 1.5.35 with
  libpinyin 1.16.6. During composition, the field showed the preedit.
  AT-SPI still reported the selected original text. Space committed
  U+4F60 U+597D. The panel closed. The client read the new value, an empty
  selection and a caret offset of two characters.

The upper left corner of the candidate panel met the lower left corner
of the caret at both scales. The coordinates below are X11 pixels.

| Scale | Caret x, y | Caret width, height | Candidate panel x, y |
| --- | --- | --- | --- |
| 1× | 807, 464 | 1, 22 | 807, 486 |
| 1.5× | 1163, 662 | 2, 33 | 1163, 695 |

The driver waits for a caret update after each key. During a burst of
input, this IBus panel can keep its previous position until the next
candidate change. The same behavior occurred with an IBus client that
called `set_cursor_location` without running Qt.

The guest also ran Orca 51.2 without a sound device. The checks used
Orca's speech output log. Tab announced the Counter buttons in order.
Shift+Tab returned to **Reset**. After an increment, Orca received a
name change for the static count. It did not announce that unfocused
label automatically. On returning to **Color name**, Orca announced the
edited value. In Margins, Orca announced the **Scroll position** slider
and its value. Down changed the value to 46. Up returned it to 0.
Orca announced both changes.

With Orca active, the AT-SPI client reported an invalid `siisa{sv}`
signature on some `ChildrenChanged` events. An independent Qt 6.12.1
Widgets program reproduced the warning with `QAccessible::ObjectReorder`.
The client could still query the updated tree. Clients that rely on
that notification can miss a change.

### Media timing

The [local player](../../../../examples/gui_player/README.md) ran under the
macOS interpreter with the Linux Qt 6.12.1 host, XCB and the Qt FFmpeg
backend. The guest used one PulseAudio null sink and no sound device.
An external client pressed **Unmute**, **Mute** and **Unmute** through
AT-SPI. It sampled the X11 window and the monitor of the virtual sink.

The H.264 test video used 480 × 270 color bars at 25 frames per second.
A white square appeared for the first 200 ms of each second. A matching
1 kHz calibration pulse occupied the same interval in both channels
of a 48 kHz signed 16-bit PCM stream.

| Phase | 10 ms audio windows | Peak RMS relative to full scale | Median monitor delay after flash |
| --- | ---: | ---: | ---: |
| Initial mute | 355 | 0 | No audio onset |
| First unmute | 465 | 0.297 | 24.69 ms |
| Second mute | 355 | 0 | No audio onset |
| Second unmute | 466 | 0.297 | 26.74 ms |

Each unmuted phase produced five pulses and five corresponding flashes.
The monitor followed the flash by 23.69 to 29.35 ms across all ten pairs.
The measurements include mixer delay and the audio read interval.
They exclude physical display and speaker latency.

Two further runs used the same clip generator and a newer build of the
player. The first run shared the host with a second guest for part of
the test. The repeat used one guest. The table gives the observed delay
from the first white X11 sample to the corresponding audio window.

| Run | Phase | Paired onsets | Median (ms) | Range (ms) |
| --- | --- | ---: | ---: | ---: |
| Two guests | First unmute | 4 | 22.55 | 19.44 to 26.99 |
| Two guests | Second unmute | 4 | 95.92 | 76.57 to 146.75 |
| One guest | First unmute | 5 | 60.92 | 59.59 to 64.26 |
| One guest | Second unmute | 4 | 50.28 | 48.17 to 65.63 |

Both runs produced zero RMS during mute and a peak window RMS of 0.297
after unmute. The guest reported zero output streams after the player
closed. Using audio sample counts to estimate arrival times in the last
run gave medians of 49.41 and 47.68 ms. One interval between pulses
contained 48,813 samples instead of 48,000. That difference accounts for
16.94 ms. These observations do not identify a single cause for the
variation or establish a synchronization bound.
