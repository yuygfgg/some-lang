#!/usr/bin/env python3
"""Run the player with a silent local clip and inspect its submitted frames."""

import argparse
import os
from pathlib import Path
import signal
import struct
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def make_clip(directory, low_rate=False):
    movie = directory / "Tidal.mp4"
    captions = directory / "Tidal.srt"
    geometry = ("s=320x180:r=6:x0=122:y0=82:x1=21:y1=35" if low_rate
                else "s=960x540:r=12:x0=366:y0=245:x1=64:y1=106")
    pattern = (f"gradients={geometry}:c0=0x072139:c1=0x3c5283:c2=0xe17d62:c3=0xffd185:"
               "n=4:speed=0.028:seed=119:t=spiral")
    subprocess.run(
        [
            "ffmpeg", "-nostdin", "-v", "error", "-f", "lavfi", "-i", pattern,
            "-t", "60", "-an", "-c:v", "libx264", "-pix_fmt", "yuv420p",
            "-movflags", "+faststart", movie,
        ],
        check=True, timeout=60,
    )
    captions.write_text(
        "1\n00:00:00,000 --> 00:00:30,000\nLight drifts across the water.\n\n"
        "2\n00:00:30,000 --> 00:01:00,000\nThe tide turns.\n",
        encoding="utf-8",
    )
    return movie, captions


def run(command, cwd, env, timeout):
    # The interpreter launches a C host. Stop both processes on timeout.
    with subprocess.Popen(command, cwd=cwd, env=env, start_new_session=True) as child:
        try:
            status = child.wait(timeout)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            os.killpg(child.pid, signal.SIGKILL)
            raise
        if status:
            raise subprocess.CalledProcessError(status, command)


def image(directory, name, size):
    path = directory / f"{name}.png"
    with path.open("rb") as f:
        header = f.read(24)
    if not header.startswith(b"\x89PNG\r\n\x1a\n") or header[12:16] != b"IHDR":
        raise ValueError(f"Missing frame in {path}")
    w, h = struct.unpack(">II", header[16:24])
    if not w or not h or abs(w * size[1] - h * size[0]) > max(size):
        raise ValueError(f"Unexpected frame size {w}x{h} in {name}")
    return path


def pixels(path):
    # Test logical coordinates independently of the window's device scale.
    return subprocess.check_output(
        [
            "ffmpeg", "-nostdin", "-v", "error", "-i", path,
            "-vf", "scale=960:540", "-f", "rawvideo", "-pix_fmt", "rgb24", "-",
        ],
        timeout=30,
    )


def verify_frames(folder):
    image(folder, "compact-player", (420, 460))
    playing = pixels(image(folder, "playing", (960, 540)))
    paused = pixels(image(folder, "paused", (960, 540)))
    seek = pixels(image(folder, "seek", (960, 540)))
    rewind = pixels(image(folder, "rewind", (960, 540)))
    for frame in (playing, paused, seek, rewind):
        # The primary control must stay sharp above the backdrop.
        i = 3 * (488 * 960 + 46)
        if frame[i + 1] < 220 or frame[i + 2] < 185:
            raise ValueError("The primary control moved or lost its color")
    if seek[960 * 3 * 80:960 * 3 * 300] == paused[960 * 3 * 80:960 * 3 * 300]:
        raise ValueError("Seeking did not change the video")
    i = 3 * (488 * 960 + 420)
    if seek[i + 1] < 205 or rewind[i + 1] > 180:
        raise ValueError("The timeline did not follow the drag and keyboard seek")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/some-lang")
    parser.add_argument("--backend", action="append", choices=["run", "O0", "O2"])
    parser.add_argument("--low-rate", action="store_true", help="Use small frames for software emulation.")
    parser.add_argument("--form-only", action="store_true", help="Use offscreen without a decoder.")
    parser.add_argument("--timeout", type=int, default=240, help="Time limit per command in seconds.")
    parser.add_argument("--keep", type=Path, help="Keep the source and captures in a new folder.")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    compiler = args.compiler.resolve(strict=True)
    manifest = ["--manifest-path", HERE / "some.toml", "--entry", "smoke"]
    env = dict(os.environ, SOME_WORKERS="1")
    env.setdefault("CMAKE_BUILD_PARALLEL_LEVEL", "4")
    if sys.platform == "darwin":
        env.setdefault("QT_MAC_DISABLE_FOREGROUND_APPLICATION_TRANSFORM", "1")
    with tempfile.TemporaryDirectory(prefix="some-gui-player-") as temp:
        root = Path(temp)
        captures = root
        if args.keep:
            captures = args.keep.resolve()
            captures.mkdir(parents=True)
        inputs = [] if args.form_only else make_clip(captures, args.low_rate)
        for backend in dict.fromkeys(args.backend or ["run", "O2"]):
            output = captures / backend
            output.mkdir()
            if backend == "run":
                command = [compiler, "run", *manifest, "--instruction-limit", "100000000", "--"]
            else:
                program = root / f"player-{backend}"
                run([compiler, "build", *manifest, "-" + backend, "-o", program],
                    root, env, args.timeout)
                command = [program]
            run(command, output, dict(env, QT_QPA_PLATFORM="offscreen"), args.timeout)
            image(output, "chooser", (960, 540))
            image(output, "compact-form", (420, 460))
            if inputs:
                run([*command, *inputs], output, env, args.timeout)
                verify_frames(output)
            print(f"{backend} passed", flush=True)


if __name__ == "__main__":
    main()
