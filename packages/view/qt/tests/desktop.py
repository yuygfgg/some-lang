#!/usr/bin/env python3
"""Check Counter and Swatches in private Linux desktop sessions."""

import argparse
from contextlib import suppress
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile


def run(title, binary, scale, output):
    # Do not carry the user's display, bus, input method or profile into the test.
    with tempfile.TemporaryDirectory(prefix="view-") as home:
        env = {
            "PATH": os.environ["PATH"],
            "HOME": home,
            "TMPDIR": home,
            "XDG_RUNTIME_DIR": home,
            "XDG_SESSION_TYPE": "x11",
            "DBUS_SYSTEM_BUS_ADDRESS": f"unix:path={home}/no-system-bus",
            "LANG": "C.UTF-8",
            "GDK_BACKEND": "x11",
            "GDK_SCALE": "1",
            "GTK_THEME": "Adwaita",
            "QT_QPA_PLATFORM": "xcb",
            "QT_XCB_GL_INTEGRATION": "none",
            "QT_LINUX_ACCESSIBILITY_ALWAYS_ON": "1",
            "QT_SCALE_FACTOR": scale,
            "QT_SCALE_FACTOR_ROUNDING_POLICY": "PassThrough",
            "VIEW_TEST_HOME": home,
        }
        session = Path(__file__).resolve().with_name("desktop_session.py")
        directory = output / scale if output else Path(home) / "frames"
        command = [
            "xvfb-run", "-a", "-s", "-screen 0 1690x1160x24 -noreset",
            "dbus-run-session", "--", sys.executable, "-B", "-u", session,
            title, binary, directory,
        ]
        with subprocess.Popen(command, env=env, cwd=home, start_new_session=True) as child:
            try:
                if child.wait(timeout=150):
                    raise SystemExit(f"FAIL {title} at {scale}x")
            finally:
                # The helpers normally exit with their private bus and display.
                # Stop the whole test group on interruption or timeout.
                if child.poll() is None:
                    with suppress(ProcessLookupError):
                        os.killpg(child.pid, signal.SIGTERM)
                    try:
                        child.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        with suppress(ProcessLookupError):
                            os.killpg(child.pid, signal.SIGKILL)


def terminate(signum, _frame):
    raise SystemExit(128 + signum)


def main():
    signal.signal(signal.SIGTERM, terminate)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counter", type=Path, help="Counter executable")
    parser.add_argument("--swatches", type=Path, help="Swatches executable")
    parser.add_argument("--scale", action="append", choices=["1", "1.5"])
    parser.add_argument("--output", type=Path, help="Keep private display PNGs and application logs")
    args = parser.parse_args()
    if not args.counter and not args.swatches:
        parser.error("Supply --counter or --swatches.")

    output = args.output.resolve() if args.output else None
    for title, path in [("Counter", args.counter), ("Swatches", args.swatches)]:
        if path:
            binary = path.resolve(strict=True)
            for scale in args.scale or ["1", "1.5"]:
                run(title, binary, scale, output)


if __name__ == "__main__":
    main()
