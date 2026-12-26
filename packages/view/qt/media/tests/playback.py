#!/usr/bin/env python3
"""Exercise the optional media package in a self-closing desktop window."""

import argparse
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[3]


def generate(path, pattern, seconds, timeout, audio=False):
    # Replace a video-only source with one that also has a timed audio track.
    # The test session stays muted at zero gain for both files.
    sound = (["-f", "lavfi", "-i", "sine=frequency=997:sample_rate=48000",
              "-c:a", "aac", "-af", "volume=0.01"] if audio else ["-an"])
    subprocess.run(
        [
            "ffmpeg", "-nostdin", "-v", "error",
            "-f", "lavfi", "-i", pattern,
            *sound, "-t", seconds, "-c:v", "libx264", "-pix_fmt", "yuv420p",
            "-movflags", "+faststart", path,
        ],
        check=True,
        timeout=timeout,
    )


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/some-lang")
    parser.add_argument("--backend", action="append", choices=["run", "O0", "O2"])
    parser.add_argument("--timeout", type=int, default=240, help="Time limit per command in seconds.")
    parser.add_argument("--low-rate", action="store_true", help="Use small frames for software emulation.")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    compiler = args.compiler.resolve(strict=True)
    manifest = ["--manifest-path", PACKAGE / "some.toml", "--entry", "playback"]
    env = dict(os.environ, SOME_WORKERS="1")
    env.setdefault("CMAKE_BUILD_PARALLEL_LEVEL", "4")
    if sys.platform == "darwin":
        # Let the test window remain visible without activating the interpreter host.
        env.setdefault("QT_MAC_DISABLE_FOREGROUND_APPLICATION_TRANSFORM", "1")
    with tempfile.TemporaryDirectory(prefix="some-view-media-") as directory:
        root = Path(directory)
        clips = [root / "first clip.mp4", root / "second clip.mp4"]
        if args.low_rate:
            generate(clips[0], "testsrc2=size=192x108:rate=8", "3", args.timeout)
            generate(clips[1], "testsrc=size=160x120:rate=8", "2", args.timeout, audio=True)
        else:
            generate(clips[0], "testsrc2=size=1280x720:rate=30", "2", args.timeout)
            generate(clips[1], "testsrc=size=640x480:rate=24", "1.5", args.timeout, audio=True)
        for backend in dict.fromkeys(args.backend or ["run", "O2"]):
            if backend == "run":
                command = [compiler, "run", *manifest, "--instruction-limit", "100000000", "--"]
            else:
                program = root / f"playback-{backend}"
                run([compiler, "build", *manifest, "-" + backend, "-o", program],
                    root, env, args.timeout)
                command = [program]
            run([*command, *clips], root, env, args.timeout)
            print(f"{backend} passed", flush=True)


if __name__ == "__main__":
    main()
