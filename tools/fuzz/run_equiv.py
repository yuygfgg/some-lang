#!/usr/bin/env python3
"""Compare semantics-preserving rewrites against their base programs."""

from __future__ import annotations

import concurrent.futures
from collections import Counter
from pathlib import Path

import harness


def main() -> int:
    parser = harness.make_parser("Run equivalence cases", limit=0)
    parser.add_argument("--suite", default="equiv")
    parser.add_argument("--manifest", type=Path, default=None)
    args = harness.resolve_common(parser.parse_args(), "some-lang-equiv-run")
    harness.require_binary(args.binary)

    manifest = args.manifest or (args.out / (args.suite + "_manifest.json"))
    cases = harness.load_manifest(manifest, args.out)
    if args.limit:
        cases = cases[: args.limit]
    if not cases:
        print("error: no equivalence cases in %s" % manifest)
        return 2

    unique_bases = sorted({str(case["base_path"]) for case in cases})

    def run_base(path_text: str):
        path = Path(path_text)
        return path_text, harness.run_program(args.binary, path, args.timeout)

    base_runs = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for path_text, result in pool.map(run_base, unique_bases):
            base_runs[path_text] = result

    def run_case(case):
        base_path = str(case["base_path"])
        base = base_runs[base_path]
        if base.get("timeout") or harness.is_crash(base):
            return None
        if base.get("rc") not in (0, 3):
            return None
        variant = harness.run_program(args.binary, case["path"], args.timeout)
        if variant.get("timeout"):
            return {
                "file": str(case["path"]),
                "base": base_path,
                "transform": case.get("transform"),
                "kind": "timeout",
                "base_rc": base.get("rc"),
            }
        if harness.is_crash(variant):
            return {
                "file": str(case["path"]),
                "base": base_path,
                "transform": case.get("transform"),
                "kind": "crash",
                "base_rc": base.get("rc"),
                "rc": variant.get("rc"),
                "stderr": harness.short_bytes(variant.get("err")),
            }
        if variant.get("rc") != base.get("rc") or variant.get("out") != base.get("out"):
            return {
                "file": str(case["path"]),
                "base": base_path,
                "transform": case.get("transform"),
                "kind": "output_mismatch",
                "base_rc": base.get("rc"),
                "rc": variant.get("rc"),
                "base_out": harness.short_bytes(base.get("out")),
                "actual_out": harness.short_bytes(variant.get("out")),
                "stderr": harness.short_bytes(variant.get("err")),
            }
        return None

    failures = []
    compared = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for item in pool.map(run_case, cases):
            if item is not None:
                failures.append(item)
            compared += 1

    kinds = Counter(item["kind"] for item in failures)
    payload = {
        "binary": str(args.binary),
        "total": len(cases),
        "compared": compared,
        "failed": len(failures),
        "kinds": dict(sorted(kinds.items())),
        "failures": failures,
    }
    harness.write_json(args.out / "equiv_results.json", payload)
    print("run_equiv: %d cases, %d failures" % (len(cases), len(failures)))
    for kind, count in sorted(kinds.items()):
        print("  %-24s %d" % (kind, count))
    for failure in failures[:40]:
        print(
            "  %s [%s]: %s base_rc=%s rc=%s"
            % (
                failure["file"],
                failure.get("transform"),
                failure["kind"],
                failure.get("base_rc"),
                failure.get("rc"),
            )
        )
    if len(failures) > 40:
        print("  ... %d more failures in equiv_results.json" % (len(failures) - 40))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
