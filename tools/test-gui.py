#!/usr/bin/env python3
"""Run GUI projects in disposable directories.

    python3 tools/test-gui.py
    python3 tools/test-gui.py --native --only view/tests
    python3 tools/test-gui.py --only view/controls --only view/headless
    python3 tools/test-gui.py --qt --only qt --backend O2
    python3 tools/test-gui.py --qt --only qt/gui --backend O2 --captures /tmp/gui-frames
    python3 tools/test-gui.py --qt --media --list
"""

import argparse
from dataclasses import dataclass
from fnmatch import fnmatchcase
import hashlib
import os
from pathlib import Path
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import time
import tomllib


ROOT = Path(__file__).resolve().parents[1]
BACKENDS = ("run", "O0", "O2")
CAPTURES = {
    "qt/gui/smoke": ("counter.png",),
    "qt/gui/windows": ("controls.png", "board.png"),
    "qt/gui/controls": ("choices.png", "search.png", "values.png", "calendar.png", "records.png",
                        "colors.png", "presets.png", "inputs.png", "reset.png", "compact.png", "layers.png"),
    "qt/gui/icons": ("settings.png", "download.png", "custom.png"),
    "qt/gui/forms": ("light.png", "dark.png"),
    "qt/gui/password": ("masked.png", "composing.png", "edited.png"),
    "qt/gui/showcase": ("palette.png", "selected.png", "menu.png", "dark.png", "scroll.png", "compact.png"),
    "qt/gui/interaction": ("selection.png", "preedit.png", "rename.png"),
    "qt/gui/multiline": ("selected.png", "composition.png", "wrapped.png", "scrolled.png", "replacement.png"),
    "qt/gui_lists/smoke": ("archive.png", "dark.png", "compact.png"),
    "qt/gui_carousel/smoke": ("alpine.png", "reordered.png", "desert.png", "coast.png", "narrow.png"),
    "qt/gui_carousel/effects": ("gradient.png", "split.png", "uniform.png"),
    "qt/gui_editor/notebook": ("notebook.png", "found.png", "confirmation.png", "narrow.png", "conflict.png"),
    "qt/gui_editor/smoke": ("manuscript.png", "edited.png", "compact.png"),
}


@dataclass(frozen=True)
class Case:
    name: str
    path: Path
    entry: str | None = None


def project(prefix, manifest, skip=(), *, group_prefixes=()):
    path = ROOT / manifest
    with path.open("rb") as source:
        entries = tomllib.load(source)["project"]["entries"]
    for entry in entries:
        if entry not in skip:
            # A subgroup changes the test name only. The compiler needs the full entry.
            name = entry.replace("-", "/", 1) if entry.startswith(group_prefixes) else entry
            yield Case(f"{prefix}/{name}", path, entry)


def cases(args):
    yield from project("view/platform", "packages/view/platform/some.toml")
    yield from project("view", "packages/view/some.toml", group_prefixes=("controls-", "headless-"))
    yield from project("view/tests", "packages/view/tests/some.toml")
    for example in ("gui_lists", "gui_editor"):
        yield from project(example, f"examples/{example}/tests.toml")
    if args.qt:
        yield from project("qt/dialogs", "packages/view/qt/dialogs/some.toml")
        yield Case("qt/window", ROOT / "packages/view/qt/tests/run.py")
        yield from project("qt", "packages/view/qt/renderer_tests/some.toml")
        yield from project("qt/gui", "examples/gui/tests/some.toml")
        for example in ("gui_lists", "gui_editor"):
            yield from project(f"qt/{example}", f"examples/{example}/qt-test.toml")
        yield from project("qt/gui_carousel", "examples/gui_carousel/tests/some.toml")
    if args.media:
        yield from project("media", "packages/view/qt/media/some.toml", skip={"playback"})
        yield from project("media", "examples/gui_player/tests/some.toml", skip={"smoke"})
        yield Case("media/playback", ROOT / "packages/view/qt/media/tests/playback.py")
        yield Case("media/player", ROOT / "examples/gui_player/tests/run.py")


def command(argv, cwd, env, timeout):
    # The interpreter may have a blocked Qt host. Stop the whole process group.
    with subprocess.Popen(argv, cwd=cwd, env=env, start_new_session=True) as child:
        try:
            status = child.wait(timeout)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            os.killpg(child.pid, signal.SIGKILL)
            raise
        if status:
            raise subprocess.CalledProcessError(status, argv)


def verify_capture(path):
    with path.open("rb") as image:
        header = image.read(24)
        if (len(header) != 24 or header[:8] != b"\x89PNG\r\n\x1a\n" or
                header[12:16] != b"IHDR" or not all(struct.unpack(">II", header[16:24]))):
            raise ValueError(f"Invalid image in {path.name}")
        image.seek(0)
        return hashlib.file_digest(image, "sha256").digest()


def keep_frames(args, case, backend, paths):
    if not args.captures or not paths:
        return
    target = args.captures / case.name / backend
    target.mkdir(parents=True)
    for path in paths:
        shutil.copyfile(path, target / path.name)
    print(f"Saved {len(paths)} frames in {target}", flush=True)


def verify(case, backend, args, cwd):
    env = dict(os.environ, SOME_WORKERS="1")
    env.setdefault("CMAKE_BUILD_PARALLEL_LEVEL", "4")
    if case.name.startswith("qt/"):
        env.update(QT_QPA_PLATFORM="offscreen", QT_SCALE_FACTOR="1", QT_SCALE_FACTOR_ROUNDING_POLICY="PassThrough")
        for key in ("QT_SCREEN_SCALE_FACTORS", "QT_FONT_DPI", "QT_ENABLE_HIGHDPI_SCALING", "QT_USE_PHYSICAL_DPI"):
            env.pop(key, None)
    if case.entry is None:
        # These runners own the fixture, child process groups and command timeouts.
        argv = [sys.executable, case.path, "--compiler", args.compiler,
                "--backend", backend, "--timeout", str(args.timeout)]
        if args.low_rate and case.name.startswith("media/"):
            argv.append("--low-rate")
        keep_player = args.captures and case.name == "media/player"
        if keep_player:
            argv.extend(["--keep", cwd / "movie"])
        subprocess.run(argv, env=env, cwd=cwd, check=True)
        if keep_player:
            keep_frames(args, case, backend, sorted((cwd / "movie" / backend).glob("*.png")))
        return

    flags = ["--manifest-path", case.path, "--entry", case.entry]
    captures = CAPTURES.get(case.name, ())
    # Only these two programs take output paths as command-line arguments.
    paths = [cwd / name for name in captures] if case.name in {"qt/gui/smoke", "qt/gui_lists/smoke"} else []
    if backend == "run":
        argv = [args.compiler, "run", *flags, "--instruction-limit", "100000000"]
        if paths:
            argv.extend(["--", *paths])
    else:
        program = cwd / "app"
        command([args.compiler, "build", *flags, "-" + backend, "-o", program], cwd, env, args.timeout)
        argv = [program, *paths]
    command(argv, cwd, env, args.timeout)
    keep_frames(args, case, backend, [cwd / name for name in captures])
    # Only compare fixed checkpoints on the same offscreen platform.
    # The media runner checks decoded frames against playback state.
    return {name: verify_capture(cwd / name) for name in captures}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/some-lang")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--native", action="store_true", help="Add native -O0 and -O2 runs.")
    selection.add_argument("--backend", action="append", choices=BACKENDS,
                           help="Select a mode. Repeat to combine.")
    parser.add_argument("--qt", action="store_true", help="Include offscreen Qt tests.")
    parser.add_argument("--media", action="store_true", help="Include Qt Multimedia tests on the desktop.")
    parser.add_argument("--low-rate", action="store_true", help="Use smaller clips in the media tests.")
    parser.add_argument("--captures", type=Path, help="Save example PNGs under a new directory per test and mode.")
    parser.add_argument("--timeout", type=int, default=900, help="Seconds per command (default: 900).")
    parser.add_argument("--only", action="append", default=[], help="Match a test name, group or glob. Repeat to combine.")
    parser.add_argument("--list", action="store_true", help="List selected tests and exit.")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    args.compiler = args.compiler.expanduser().resolve()
    selected = list(cases(args))
    if args.only:
        wanted = set()
        for pattern in args.only:
            found = {c for c in selected if fnmatchcase(c.name, pattern) or c.name.startswith(pattern + "/")}
            if not found:
                parser.error(f"No test matches {pattern!r}. Check --list, --qt and --media.")
            wanted.update(found)
        selected = [c for c in selected if c in wanted]
    if args.list:
        for case in selected:
            print(case.name)
        return 0
    if not args.compiler.is_file():
        parser.error(f"Missing compiler {args.compiler}")
    modes = BACKENDS if args.native else tuple(dict.fromkeys(args.backend or ["run"]))
    failed = []
    for case in selected:
        reference = None
        for backend in modes:
            label = f"{case.name} ({backend})"
            start = time.monotonic()
            print(f"Running {label}", flush=True)
            try:
                with tempfile.TemporaryDirectory(prefix="some-gui-test-") as directory:
                    frames = verify(case, backend, args, Path(directory))
                if frames and reference is None:
                    reference = backend, frames
                elif frames:
                    mode, expected = reference
                    changed = [name for name in expected if frames.get(name) != expected[name]]
                    if changed:
                        raise ValueError(f"Frames differ from {mode}: {', '.join(changed)}")
            except (OSError, ValueError, subprocess.SubprocessError) as exc:
                print(f"FAIL {label} {exc}", file=sys.stderr, flush=True)
                failed.append(label)
            else:
                print(f"ok {label} {time.monotonic() - start:.1f}s", flush=True)
    count = len(selected) * len(modes)
    print(f"{count - len(failed)}/{count} GUI tests passed")
    for label in failed:
        print(f"  FAILED {label}")
    return int(bool(failed) or not count)


if __name__ == "__main__":
    sys.exit(main())
