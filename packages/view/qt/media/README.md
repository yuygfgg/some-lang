# Playback with `view/qt/media`

Use `import view/qt/media as media;` to play local files in a [Qt window](../).
Keep one session in the application model. Pass `media::stream(&session)` to
`video_surface` when building a view. Multiple surfaces can show the same stream.
The Qt adapter owns the decoder and audio output. The window paints the latest
frame below the controls. Bind a [timeline](../../controls/timeline.md)
to seek without exposing the decoder to the widget.

Add [`view`](../../README.md#dependency-and-imports) to the project manifest.
Install Qt 6.5 or later with Qt
Multimedia and a playback plugin that supports the source format. A program
that imports only `view/qt` needs Qt Core, Gui and Svg.

## Quick lookup

| Task | API |
| --- | --- |
| Own a source | [Session](#session), [new](#new), [open](#open), [stream](#stream), [close](#close) |
| Control playback | [play](#play), [pause](#pause), [stop](#stop), [seek](#seek) |
| Set sound levels | [volume](#volume), [mute](#mute) |
| Read an event | [Status](#status), [Notice](#notice-struct), [notice](#notice) |

[Player example](../../../../examples/gui_player/) · [Setup example](#example--configure-a-session) · [Event example](#example--ignore-a-retired-source) ·
[Playback test](#test-in-a-window) · [Platform protocol](../../platform/) ·
[Thread ownership](../../../../skills/some-lang/references/11-ffi.md#114-managing-external-resources-with-ownership)

## Session lifetime

### Session

`struct Session` owns a source binding and its sound settings.

The private fields store the current stream ID, gain and mute state. A new
session has no source. Each accepted open request assigns a fresh ID. Keep
the session alive while the source plays. Removing a surface does not stop
playback. Dropping the session queues a close request. The window releases
all remaining players at shutdown.

### new

Create a muted session without opening a file.

`fn new() -> Session`

**Returns** — A session with gain 1.0 and stream ID 0. The caller owns the session.

### open

Queue a request to replace the current source.

`fn open(s: &mut Session, path: &[u8]) -> bool`

**Args**
- `s` — The session to update. Wait for the Qt window to become ready before calling.
- `path` — A nonempty UTF-8 local file path without a zero byte. Relative paths
  use the process working directory. The adapter copies the path during the call.

**Returns** — `true` when the platform accepts the request. Use [stream](#stream)
to bind surfaces to the new ID. Call [play](#play) to start playback. Commands
can follow the open request before decoding finishes.

**Failure** — An invalid path encoding, an empty path or an unavailable
window returns `false` and preserves the current binding. After acceptance,
an inaccessible file or decoder failure produces [Status::Failed](#status).
The old binding is retired even if the new decoder fails.

### stream

Read the ID for the current source.

`fn stream(s: &Session) -> u64`

**Args**
- `s` — The session that owns the source.

**Returns** — An opaque ID, or 0 if the session has no binding. Copying an ID
does not extend the session lifetime.

### close

Retire a binding and queue the release of its player.

`fn close(s: &mut Session) -> bool`

**Args**
- `s` — The session to close. Its gain and mute settings survive.

**Returns** — `true` for an accepted request or a session without a binding.

**Failure** — If the window has stopped accepting requests, the call returns
`false`. The local ID resets to 0 in either case. Window shutdown releases the player.

## Playback commands

Commands run on the Qt application thread in queue order. Check [notice](#notice)
for asynchronous changes. A queued command can have no effect if the source
cannot perform it.

### play

Start or resume the source.

`fn play(s: &Session) -> bool`

**Args**
- `s` — A session with an accepted open request.

**Returns** — `true` when the window accepts the command.

**Failure** — No current binding or an unavailable window returns `false`.

### pause

Pause the current source.

`fn pause(s: &Session) -> bool`

**Args**
- `s` — The session to pause.

**Returns** — `true` when the window accepts the command.

**Failure** — No current binding or an unavailable window returns `false`.

### stop

Stop playback and keep the source bound.

`fn stop(s: &Session) -> bool`

**Args**
- `s` — The session to stop.

**Returns** — `true` when the window accepts the command.

**Failure** — No current binding or an unavailable window returns `false`.

### seek

Request a position relative to the start of the file.

`fn seek(s: &Session, position_ms: i64) -> bool`

**Args**
- `s` — A session with a seekable source.
- `position_ms` — The requested position in milliseconds, at least 0.

**Returns** — `true` when queued. The decoder determines the actual position.

**Failure** — A negative position, no binding or an unavailable window returns `false`.

## Sound settings

### volume

Set the linear gain for this and subsequent sources.

`fn volume(s: &mut Session, gain: f64) -> bool`

**Args**
- `s` — A session, including a newly created one.
- `gain` — A value from 0.0 for silence to 1.0 for full volume. The default is 1.0.

**Returns** — `true` when the setting is stored. Changing gain preserves mute.

**Failure** — An invalid gain or a rejected command for an active binding
returns `false` and preserves the previous gain.

### mute

Enable or disable sound without changing gain.

`fn mute(s: &mut Session, muted: bool) -> bool`

**Args**
- `s` — A session, including a newly created one.
- `muted` — Use `true` for silence. The default is `true`.

**Returns** — `true` when the setting is stored.

**Failure** — If the window rejects the command for an active binding, the
call returns `false` and preserves the previous setting.

### Example — configure a session

A session can store sound settings before the window starts.

```some-lang
import /fmt as fmt;
import view/qt/media as media;

fn main() -> void {
    let @s = media::new();
    if (!media::volume(&mut s, 0.4)) { abort(); }
    if (!media::mute(&mut s, true)) { abort(); }
    @(fmt::println) { media::stream(&s) };
}
```

```output
0
```

## Playback events

### Status

`enum Status` identifies a notification for one source binding.

| Variant | Meaning |
| --- | --- |
| `Loading` | The platform started opening the source. |
| `Ready` | The media backend loaded the source. |
| `Playing` | Playback started or resumed. |
| `Paused` | Playback paused. |
| `Stopped` | Playback stopped. |
| `Position` | The latest position is available. The adapter coalesces changes over about 100 ms. |
| `Ended` | Playback reached the end of the source. |
| `Failed` | The backend could not load or play the source. Read `detail`. |
| `FirstFrame` | The renderer received the first decoded frame. The window may paint it later. |

### Notice struct

`struct Notice` describes a change in one session.

- `status: Status` — The event type.
- `position_ms: i64` — The playback position in milliseconds.
- `duration_ms: i64` — The source duration in milliseconds, or 0 while unknown.
- `detail: &[u8]` — The UTF-8 failure description. Other notices have empty detail.

### notice

Read a platform event only if it belongs to the current binding.

`fn notice(s: &Session, event: &p::Event) -> Option<Notice>`

**Args**
- `s` — The session to match.
- `event` — A platform event. Import `view/platform as p` for its type.

**Returns** — `Option::Some` with a notice, or `Option::None` for other events,
closed sessions and retired IDs. The notice borrows its detail from `event`.
Copy any detail that must outlive the event.

### Example — ignore a retired source

A closed session rejects queued playback notifications.

```some-lang
import /fmt as fmt;
import view/platform as p;
import view/qt/media as media;

fn main() -> void {
    let @s = media::new();
    let @e = p::event(19);
    e.input.target = 7;
    e.input.key = 7;
    let _ = media::close(&mut s);
    match (media::notice(&s, &e)) {
        Option::Some(_) => abort(),
        Option::None => { @(fmt::println) { "ignored" }; },
    }
}
```

```output
ignored
```

## Test in a window

1. Build the compiler with `cargo build --release --locked --bin some-lang`.
2. Make Qt 6 and FFmpeg with the `libx264` and `aac` encoders available.
3. Run `python3 packages/view/qt/media/tests/playback.py` from the repository root.

The first clip contains video only. The second clip includes a low-level
997 Hz test signal in a 48 kHz AAC track. The session stays muted with
zero gain. The test exercises a change of stream configuration. It does
not measure speaker output or audio synchronization.

The script runs [the same program](tests/playback.lang)
in the interpreter and an optimized native build with one worker. Each run shows
two surfaces and a blurred toolbar in a self-closing window. The test checks
failure delivery, pause, seek, resume, source replacement, stale events, natural
completion and shutdown with a live player.

The test needs a desktop session. Use Cocoa on macOS. Qt's offscreen plugin
can leave the Darwin media backend in the loading state. Add `--low-rate`
on a software emulator to decode smaller frames at eight frames per second.
Repeat `--backend` with `run`, `O0` or `O2` to select particular backends.
Use `--timeout` to change the time limit per command in seconds.
