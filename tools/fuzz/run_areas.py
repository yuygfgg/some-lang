#!/usr/bin/env python3
"""Run edge/capability cases against their expected outcomes."""

from __future__ import annotations

import concurrent.futures
from collections import Counter
from pathlib import Path

import harness


def main() -> int:
    parser = harness.make_parser("Run capability/edge cases", limit=0)
    parser.add_argument("--suite", default="areas")
    parser.add_argument("--manifest", type=Path, default=None)
    parser.add_argument("--results-name", default="areas_results.json")
    args = harness.resolve_common(parser.parse_args(), "some-lang-areas-run")
    harness.require_binary(args.binary)

    manifest = args.manifest or (args.out / (args.suite + "_manifest.json"))
    cases = harness.load_manifest(manifest, args.out)
    if args.limit:
        cases = cases[: args.limit]
    if not cases:
        print("error: no area cases in %s" % manifest)
        return 2

    def run_one(case):
        path = case["path"]
        expect = case.get("expect")
        checked = harness.check_program(args.binary, path, args.timeout)
        base = {
            "file": str(path),
            "name": case.get("name"),
            "expect": expect,
        }
        if checked.get("timeout"):
            base.update(kind="check_timeout")
            return base
        if harness.is_crash(checked):
            base.update(kind="check_crash", stderr=harness.short_bytes(checked.get("err")))
            return base
        if checked.get("rc") == harness.EXIT_INTERNAL_DEFECT:
            base.update(kind="check_internal_defect", stderr=harness.short_bytes(checked.get("err")))
            return base
        if expect == "reject":
            if checked.get("rc") == 0:
                base.update(kind="accepted_reject_case")
                return base
            return None

        if checked.get("rc") != 0:
            base.update(
                kind="check_rejected",
                rc=checked.get("rc"),
                stderr=harness.short_bytes(checked.get("err")),
            )
            return base

        ran = harness.run_program(args.binary, path, args.timeout)
        if ran.get("timeout"):
            base.update(kind="run_timeout")
            return base
        if harness.is_crash(ran):
            base.update(kind="run_crash", stderr=harness.short_bytes(ran.get("err")))
            return base
        if expect == "abort":
            if ran.get("rc") != harness.EXIT_SOURCE_ABORT:
                base.update(
                    kind="expected_abort",
                    rc=ran.get("rc"),
                    stderr=harness.short_bytes(ran.get("err")),
                )
                return base
            return None

        actual = (ran.get("out") or b"").decode("utf-8", "replace")
        expected = case.get("stdout", "")
        if ran.get("rc") != 0 or actual != expected:
            base.update(
                kind="output_mismatch",
                rc=ran.get("rc"),
                expected=expected,
                actual=actual,
                stderr=harness.short_bytes(ran.get("err")),
            )
            return base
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
    harness.write_json(args.out / args.results_name, payload)
    print("run_areas: %d cases, %d failures" % (len(cases), len(failures)))
    for kind, count in sorted(kinds.items()):
        print("  %-28s %d" % (kind, count))
    for failure in failures[:40]:
        print(
            "  %s [%s]: %s expected=%r actual=%r"
            % (
                failure["file"],
                failure.get("name"),
                failure["kind"],
                failure.get("expected"),
                failure.get("actual"),
            )
        )
    if len(failures) > 40:
        print("  ... %d more failures in %s" % (len(failures) - 40, args.results_name))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
