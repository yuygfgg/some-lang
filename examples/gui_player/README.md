# Local video player

Use the [Qt desktop backend](../../packages/view/qt/) and the optional
[media adapter](../../packages/view/qt/media/) to play a local file. Install
Qt 6.5 or later with Core, Gui, Svg, Multimedia and a decoder for the video format.
On Linux, install Qt DBus and a [desktop file chooser portal](../../packages/view/qt/dialogs/README.md).
Make Qt visible to CMake. Run the commands below from the repository root.

## Run

Build the native player for an interactive session.

```sh
cargo build --locked --release --bin some-lang
target/release/some-lang build --manifest-path examples/gui_player/some.toml -O2 -o /tmp/video-player
/tmp/video-player
```

Select **Open video** and choose a file in the system file chooser.
Playback starts muted. To switch videos, select **Open file** or press
Command+O on macOS or Ctrl+O on Linux. Cancelling the chooser leaves
the current session running. A paused video stays paused.

Select **Subtitles** to choose a SubRip (`.srt`) file during playback.
You can replace the track without restarting the video. A new video
starts without the previous track.

You can also pass a video path and an optional subtitle path at startup.

```sh
/tmp/video-player /path/to/video.mp4 /path/to/subtitles.srt
```

The player accepts numbered SubRip cues in time order with no overlap.
Use `HH:MM:SS,mmm --> HH:MM:SS,mmm` for each time range. Separate cues
with an empty line. The player displays plain text and accepts subtitle
files up to 2 MiB. If a new track fails to load, the player keeps the
previous track and shows an error.

Select **Unmute** to enable sound. Select **Pause**
to stop at the current frame. Drag the timeline to preview a position.
Release to seek. With the timeline focused, use Left or Right to move
five seconds, or hold Shift to move one second. Home and End select the
start and end. Space toggles playback. **CC** switches a loaded subtitle
track on and off.

For a short interpreter session, set a larger finite instruction budget.
The [command-line limit](../../docs/cli.md#exit-codes) includes work on each
UI event. Reaching the budget ends the session.

```sh
target/release/some-lang run --manifest-path examples/gui_player/some.toml --instruction-limit 100000000
```

## Verify

Install FFmpeg with the `gradients` source and `libx264` encoder. Use a
desktop session for real decoding. The test generates a silent clip and
a subtitle file. It captures the submitted images from the test window.
It checks the file chooser, cancellation, playback, pause, dragging, keyboard seeking, captions,
compact layout and shutdown. Each successful run prints its backend and exits.

```sh
python3 examples/gui_player/tests/run.py --backend O2
target/release/some-lang run examples/gui_player/tests/captions.lang
```

Omit `--backend O2` to include the interpreter. Add `--keep /tmp/player-preview`
to save the generated clip and frames in a new directory. Use
`--form-only` for an offscreen check without video playback. Add
`--low-rate` for smaller video frames on a software emulator.

## Implementation

[The entry point](player.lang) connects the application to Qt.
[The model](model.lang) owns the session and handles playback events and
[file chooser responses](../../packages/view/qt/dialogs/README.md#response).
[The screen](screen.lang) layers the status, [subtitles](captions.lang)
and blurred controls above the video. [The timeline](../../packages/view/controls/timeline.md)
keeps drag state in the mounted control between model updates.
