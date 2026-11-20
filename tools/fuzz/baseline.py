#!/usr/bin/env python3
"""Classify seeds with ``check`` and optionally run the accepted ones.

Writes ``<out>/baseline.json`` with a ``valid`` list that the mutation and
equivalence generators consume.  This is the only place a seed corpus is
filtered before differential generation.
"""

from __future__ import annotations

import concurrent.futures
from pathlib import Path

import harness


def main() -> int:
    parser = harness.make_parser(
        "Check seed programs and record the accepted subset", limit=0
    )
    parser.add_argument(
        "--seeds",
        type=Path,
        default=None,
        help="seed directory or file (default: <out>/seeds)",
    )
    parser.add_argument(
        "--run",
        action="store_true",
        help="also run accepted seeds and record their exit class",
    )
    args = harness.resolve_common(parser.parse_args(), "some-lang-baseline")
    harness.require_binary(args.binary)

    seeds = args.seeds or (args.out / "seeds")
    files = harness.collect_lang(seeds)
    if args.limit:
        files = files[: args.limit]

    def check_one(path: Path):
        result = harness.check_program(args.binary, path, args.timeout)
        entry = {
            "check_rc": result.get("rc"),
            "check_exit": harness.exit_class(result),
            "timeout": bool(result.get("timeout")),
            "stderr": harness.short_bytes(result.get("err")),
        }
        if args.run and not result.get("timeout") and result.get("rc") == 0:
            ran = harness.run_program(args.binary, path, args.timeout)
            entry.update(
                {
                    "run_rc": ran.get("rc"),
                    "run_exit": harness.exit_class(ran),
                    "run_timeout": bool(ran.get("timeout")),
                    "run_stderr": harness.short_bytes(ran.get("err")),
                    "run_stdout": harness.short_bytes(ran.get("out")),
                }
            )
        return path, entry

    entries = {}
    valid = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for path, entry in pool.map(check_one, files):
            entries[harness.record_path(path, args.out)] = entry
            if entry["check_rc"] == 0 and not entry["timeout"]:
                valid.append(harness.record_path(path, args.out))

    payload = {
        "binary": str(args.binary),
        "seed_input": str(seeds),
        "total": len(files),
        "valid": sorted(valid),
        "entries": entries,
    }
    harness.write_json(args.out / "baseline.json", payload)
    print(
        "baseline: %d seed files, %d accepted, written to %s"
        % (len(files), len(valid), args.out / "baseline.json")
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
