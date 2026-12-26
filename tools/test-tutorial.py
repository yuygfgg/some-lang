#!/usr/bin/env python3
"""Run the examples of the trusted some-lang tutorial in disposable directories."""

import argparse
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SKILL = ROOT / "skills/some-lang"
BLOCK = re.compile(r"^```(some-lang|c|lean|stdin|output)(?: (\S+))?\n(.*?)^```$", re.M | re.S)


def examples(page):
    text = page.read_text(encoding="utf-8")
    files = {}
    stdin = ""
    start = None
    for block in BLOCK.finditer(text):
        kind, name, body = block.groups()
        # A named Lean block accompanies the adjacent some-lang source.
        # Unnamed Lean blocks can show excerpts from a larger proof.
        if kind == "lean" and name is None:
            continue
        line = text.count("\n", 0, block.start()) + 1
        where = f"{page.name}:{line}"
        if kind == "stdin":
            stdin = body
        elif kind == "output":
            if "main.lang" not in files:
                raise ValueError(f"{where} missing main.lang")
            yield start, files, stdin, body, None
            files, stdin, start = {}, "", None
        elif name and name.startswith("error="):
            if files or stdin:
                raise ValueError(f"{where} incomplete preceding example")
            yield where, {"main.lang": body}, "", "", name[6:]
        else:
            name = name or "main.lang"
            if name in files or not re.fullmatch(r"[\w-]+\.(lang|(?:ffi\.)?lean|c)", name):
                raise ValueError(f"{where} duplicate or invalid filename {name}")
            start = start or where
            files[name] = body
    if files or stdin:
        raise ValueError(f"{page.name} example missing output")


def run(cwd, args, stdin="", *, timeout, status=0):
    result = subprocess.run(args, cwd=cwd, input=stdin.encode(), capture_output=True, timeout=timeout)
    if result.returncode != status:
        raise ValueError(f"{args} exited {result.returncode}\n{result.stderr.decode(errors='replace')}")
    return result


def library_options(directory):
    directory = directory.resolve()
    # A module guide can sit below the library root. Stop at the nearest
    # package so nested libraries keep their own dependencies.
    packages = ROOT / "packages"
    while packages in directory.parents and not (directory / "some.toml").is_file():
        directory = directory.parent
    manifest = directory / "some.toml"
    if not manifest.is_file():
        return []
    import tomllib

    package = tomllib.loads(manifest.read_text(encoding="utf-8")).get("package", {})
    if package.get("kind") != "library":
        return []
    # A separate test project can supply an example backend or other
    # test-only dependencies without adding them to the library.
    tests = directory / "tests" / "some.toml"
    if tests.is_file():
        project = tomllib.loads(tests.read_text(encoding="utf-8"))
        if (project.get("package", {}).get("kind") == "project"
                and package.get("name") in project.get("dependencies", {})):
            return ["--manifest-path", str(tests.resolve())]
    return ["--package-root", str(directory)]


def verify(compiler, native, page, files, stdin, expected, error, *, timeout):
    with tempfile.TemporaryDirectory(prefix="some-tutorial-") as tmp:
        cwd = Path(tmp)
        # A reference example can import modules next to its page. Keep the
        # run isolated and let files declared by the example take precedence.
        for module in page.parent.glob("*.lang"):
            if module.name not in files:
                shutil.copyfile(module, cwd / module.name)
                shadow = module.with_suffix(".ffi.lean")
                if shadow.is_file() and shadow.name not in files:
                    shutil.copyfile(shadow, cwd / shadow.name)
        args = ["main.lang", *library_options(page.parent)]
        for name, source in files.items():
            (cwd / name).write_text(source, encoding="utf-8")
            if name.endswith(".c"):
                args.extend(["--c-shim", name])
        if error:
            result = run(cwd, [compiler, "check", *args], timeout=timeout, status=1)
            if f"error[{error}]".encode() not in result.stderr:
                raise ValueError(f"expected {error}\n{result.stderr.decode()}")
            return
        if native:
            run(cwd, [compiler, "build", *args, "-o", "app"], timeout=timeout)
            cmd = ["./app"]
        else:
            cmd = [compiler, "run", *args]
        output = run(cwd, cmd, stdin, timeout=timeout).stdout
        if output != expected.encode():
            raise ValueError(f"expected {expected.encode()!r}, got {output!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/some-lang")
    parser.add_argument("--native", action="store_true", help="build and execute instead of interpreting")
    parser.add_argument("--timeout", type=int, default=90, metavar="SECONDS",
                        help="seconds per command (default: 90)")
    parser.add_argument("pages", type=Path, nargs="*", help="default: the entire skill")
    options = parser.parse_args()
    if options.timeout <= 0:
        parser.error("--timeout must be positive")
    pages = options.pages or [SKILL / "SKILL.md", *sorted((SKILL / "references").glob("*.md"))]
    count = failed = 0
    for page in pages:
        for where, *case in examples(page):
            count += 1
            try:
                verify(str(options.compiler.resolve()), options.native, page, *case, timeout=options.timeout)
            except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
                print(f"FAIL {where} {exc}", file=sys.stderr)
                failed += 1
            else:
                print(f"ok {where}", flush=True)
    print(f"{count - failed}/{count} examples passed")
    return int(failed > 0 or not count)


if __name__ == "__main__":
    sys.exit(main())
