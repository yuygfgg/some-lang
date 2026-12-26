#!/usr/bin/env python3
"""Run the Qt event loop on a selected display and verify its submitted image."""

import argparse
import json
import math
import os
from pathlib import Path
import signal
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
MANIFEST = HERE / "some.toml"


def run(command, env, timeout):
    # The interpreter launches its own C process. Bound the full process group
    # so a missing wake or shutdown acknowledgement cannot leave a live window.
    with subprocess.Popen(command, env=env, cwd=ROOT, start_new_session=True) as child:
        try:
            status = child.wait(timeout)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            os.killpg(child.pid, signal.SIGKILL)
            raise
        if status != 0:
            raise subprocess.CalledProcessError(status, command)


def verify(image, scale):
    with image.open("rb") as source:
        header = source.read(24)
    if len(header) != 24 or not header.startswith(b"\x89PNG\r\n\x1a\n") or header[12:16] != b"IHDR":
        raise ValueError(f"Missing PNG header in {image}")
    width, height = struct.unpack(">II", header[16:24])
    if not width or not height:
        raise ValueError(f"Empty capture in {image}")
    if scale is not None:
        expected = math.ceil(320 * scale), math.ceil(240 * scale)
        if (width, height) != expected:
            raise ValueError(f"Expected {expected[0]}x{expected[1]} at scale {scale}, got {width}x{height}")
    return f"{width}x{height}"


def virtual_desktop(directory, env):
    config = directory / "screens.json"
    screens = [
        dict(name="regular", x=0, y=0, width=800, height=600, logicalDpi=96),
        dict(name="scaled", x=900, y=0, width=1800, height=1200, logicalDpi=144),
    ]
    config.write_text(json.dumps(dict(screens=screens, windowFrameMargins=False)), encoding="utf-8")
    return dict(env, QT_QPA_PLATFORM=f"offscreen:configfile={config}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/some-lang")
    parser.add_argument("--platform", default="offscreen", choices=["offscreen", "cocoa", "wayland", "xcb"])
    parser.add_argument("--scale", action="append", type=float, help="Qt scale multiplier. Repeat for more scales.")
    parser.add_argument("--backend", action="append", choices=["run", "O0", "O2"], help="Default is all three.")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--private-clipboard", action="store_true",
                        help="Test copy, cut and paste. Use only on an isolated test display.")
    parser.add_argument("--timeout", type=int, default=120, help="Limit per command in seconds.")
    args = parser.parse_args()
    if any(not math.isfinite(scale) or scale <= 0 for scale in args.scale or []):
        parser.error("--scale must be positive and finite")
    compiler = args.compiler.resolve()
    env = dict(os.environ, QT_QPA_PLATFORM=args.platform, SOME_WORKERS=str(args.workers))
    env.setdefault("CMAKE_BUILD_PARALLEL_LEVEL", "4")
    if args.platform == "offscreen":
        env.update(QT_SCALE_FACTOR="1", QT_SCALE_FACTOR_ROUNDING_POLICY="PassThrough")
        for key in ("QT_SCREEN_SCALE_FACTORS", "QT_FONT_DPI", "QT_ENABLE_HIGHDPI_SCALING", "QT_USE_PHYSICAL_DPI"):
            env.pop(key, None)
    common = ["--manifest-path", MANIFEST]
    clipboard = ["--private-clipboard"] if args.platform == "offscreen" or args.private_clipboard else []
    with tempfile.TemporaryDirectory(prefix="some-view-qt-") as tmp:
        for backend in args.backend or ["run", "O0", "O2"]:
            if backend == "run":
                command = [compiler, "run", *common, "--instruction-limit", "100000000", "--"]
            else:
                program = Path(tmp) / backend
                run([compiler, "build", *common, "-" + backend, "-o", program], env, args.timeout)
                command = [program]
            for scale in args.scale or [1.0, 1.5]:
                capture = Path(tmp) / f"{backend}-{scale}.png"
                run([*command, capture, *clipboard], dict(env, QT_SCALE_FACTOR=str(scale)), args.timeout)
                size = verify(capture, scale if args.platform == "offscreen" else None)
                print(f"ok {args.platform} {backend} scale={scale} image={size}", flush=True)
            if args.platform == "offscreen":
                for case in ("--hidden", "--render-error", "--document-error", "--overflow"):
                    run([*command, case], env, args.timeout)
                    print(f"ok {args.platform} {backend} {case[2:]}", flush=True)
                run([*command, "--lifecycle"], virtual_desktop(Path(tmp), env), args.timeout)
                print(f"ok {args.platform} {backend} lifecycle", flush=True)


if __name__ == "__main__":
    main()
