#!/usr/bin/env python3
"""Extract executable ``.lang`` seed programs from the repository.

Sources:
  * ``examples/**/*.lang``
  * ``tests/cases/**/*.lang``
  * embedded ``fn main`` strings in ``tests/*.rs``

Only programs containing ``fn main`` are kept, and identical sources are
deduplicated.  The generated seed corpus is written under ``--out``.
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

import harness


RAW_HASH = re.compile(r'r#"(.*?)"#', re.S)
RAW_PLAIN = re.compile(r'r"(.*?)"', re.S)
RUST_LITERAL = re.compile(r'"((?:[^"\\]|\\.)*)"', re.S)


def unescape_rust_literal(text: str) -> str:
    try:
        value = text.encode("latin1", "backslashreplace").decode("unicode_escape")
    except Exception:
        return text
    return re.sub(r"\n\\\n\s*", "\n", value)


def main() -> int:
    parser = harness.make_parser(
        "Extract seed programs from examples, tests/cases, and tests/*.rs"
    )
    args = harness.resolve_common(parser.parse_args(), "some-lang-extract")

    out = args.out / "seeds"
    out.mkdir(parents=True, exist_ok=True)
    seen = set()
    manifest = []

    def save(source: str, tag: str, origin: str) -> None:
        if "fn main" not in source:
            return
        if len(source) > 200_000:
            return
        digest = hashlib.sha1(source.encode("utf-8")).hexdigest()[:12]
        if digest in seen:
            return
        seen.add(digest)
        name = "%s_%s.lang" % (re.sub(r"[^A-Za-z0-9_.-]+", "_", tag), digest)
        path = out / name
        path.write_text(source, encoding="utf-8")
        manifest.append({"file": harness.record_path(path, args.out), "origin": origin})

    for path in sorted((args.root / "examples").rglob("*.lang")):
        save(path.read_text(encoding="utf-8", errors="replace"), "examples_" + path.stem, str(path))

    for path in sorted((args.root / "tests" / "cases").rglob("*.lang")):
        save(path.read_text(encoding="utf-8", errors="replace"), "case_" + path.stem, str(path))

    for path in sorted((args.root / "tests").glob("*.rs")):
        text = path.read_text(encoding="utf-8", errors="replace")
        tag = path.stem
        for pattern in (RAW_HASH, RAW_PLAIN):
            for match in pattern.finditer(text):
                save(match.group(1), tag + "_raw", str(path))
        for match in RUST_LITERAL.finditer(text):
            candidate = unescape_rust_literal(match.group(1))
            save(candidate, tag + "_str", str(path))

    harness.write_json(
        args.out / "extract_manifest.json",
        {
            "root": str(args.root),
            "seed_dir": harness.record_path(out, args.out),
            "count": len(manifest),
            "seeds": manifest,
        },
    )
    print("extracted %d seed programs to %s" % (len(manifest), out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
