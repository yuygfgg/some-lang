#!/usr/bin/env python3
"""Run generated semantic cases and compare stdout byte-for-byte."""

from __future__ import annotations

import concurrent.futures
from collections import Counter
from pathlib import Path

import harness


def main() -> int:
    parser = harness.make_parser(
        "Run semantic cases from gen_semantic.py", limit=0
    )
    parser.add_argument("--suite", default="semantic")
    parser.add_argument(
        "--manifest", type=Path, default=None,
        help="manifest path (default: <out>/<suite>_manifest.json)",
    )
    args = harness.resolve_common(parser.parse_args(), "some-lang-semantic-run")
    harness.require_binary(args.binary)

    manifest = args.manifest or (args.out / (args.suite + "_manifest.json"))
    return run(args, manifest)


def run(args, manifest: Path) -> int:
    cases = harness.load_manifest(manifest, args.out)
    if args.limit:
        cases = cases[: args.limit]
    if not cases:
        print("error: no semantic cases in %s" % manifest)
        return 2

    def run_one(case):
        path = case["path"]
        expected = case["expected"]
        checked = harness.check_program(args.binary, path, args.timeout)
        if checked.get("timeout"):
            return {"file": str(path), "kind": "check_timeout", "expected": expected}
        if harness.is_crash(checked):
            return {
                "file": str(path),
                "kind": "check_crash",
                "expected": expected,
                "stderr": harness.short_bytes(checked.get("err")),
            }
        if checked.get("rc") == harness.EXIT_INTERNAL_DEFECT:
            return {
                "file": str(path),
                "kind": "check_internal_defect",
                "expected": expected,
                "stderr": harness.short_bytes(checked.get("err")),
            }
        if checked.get("rc") != 0:
            kind = "check_rejected" if checked["rc"] == harness.EXIT_SOURCE_REJECTED else "check_failed"
            return {
                "file": str(path),
                "kind": kind,
                "expected": expected,
                "rc": checked.get("rc"),
                "stderr": harness.short_bytes(checked.get("err")),
            }
        ran = harness.run_program(args.binary, path, args.timeout)
        if ran.get("timeout"):
            return {"file": str(path), "kind": "run_timeout", "expected": expected}
        if harness.is_crash(ran):
            return {
                "file": str(path),
                "kind": "run_crash",
                "expected": expected,
                "stderr": harness.short_bytes(ran.get("err")),
            }
        actual = ran["out"]
        if ran.get("rc") != 0 or actual != expected.encode("utf-8"):
            return {
                "file": str(path),
                "kind": "run_failed" if ran["rc"] != 0 else "output_mismatch",
                "expected": expected,
                "actual": actual.decode("utf-8", "backslashreplace"),
                "rc": ran.get("rc"),
                "stderr": harness.short_bytes(ran.get("err")),
            }
        return None

    failures = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for item in pool.map(run_one, cases):
            if item is not None:
                failures.append(item)

    kinds = Counter(item["kind"] for item in failures)
    payload = {
        "binary": str(args.binary),
        "total": len(cases),
        "failed": len(failures),
        "kinds": dict(sorted(kinds.items())),
        "failures": failures,
    }
    harness.write_json(args.out / "semantic_results.json", payload)
    print("run_semantic: %d cases, %d failures" % (len(cases), len(failures)))
    for kind, count in sorted(kinds.items()):
        print("  %-24s %d" % (kind, count))
    for failure in failures[:40]:
        print("  %s: %s" % (failure["file"], failure["kind"]))
        if failure["kind"] == "output_mismatch":
            print("    expected=%r actual=%r" % (failure["expected"], failure["actual"]))
        elif failure.get("stderr"):
            print("    " + failure["stderr"].splitlines()[0])
        if failure.get("rc"):
            print("    exit %d" % failure["rc"])
    if len(failures) > 40:
        print("  ... %d more failures in semantic_results.json" % (len(failures) - 40))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
