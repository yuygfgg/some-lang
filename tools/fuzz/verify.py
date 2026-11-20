#!/usr/bin/env python3
"""Generate and check semantic cases, or replay a supplied findings corpus."""

from __future__ import annotations

import concurrent.futures
import json
import secrets
from collections import Counter
from pathlib import Path

import harness


def classify(binary: Path, path: Path, timeout: float):
    checked = harness.check_program(binary, path, timeout)
    detail = {"check_rc": checked.get("rc"), "check_exit": harness.exit_class(checked)}
    if checked.get("timeout"):
        return "hang", detail, checked, None
    if harness.is_crash(checked):
        return "crash", detail, checked, None
    if checked.get("rc") == harness.EXIT_INTERNAL_DEFECT:
        return "crash", detail, checked, None
    if checked.get("rc") == harness.EXIT_USAGE_IO_RESOURCE_LIMIT:
        return "incomplete", detail, checked, None
    if checked.get("rc") == harness.EXIT_SOURCE_REJECTED:
        return "false-reject", detail, checked, None
    if checked.get("rc") != 0:
        return "rejected-other", detail, checked, None

    ran = harness.run_program(binary, path, timeout)
    detail["run_rc"] = ran.get("rc")
    detail["run_exit"] = harness.exit_class(ran)
    if ran.get("timeout"):
        return "hang", detail, checked, ran
    if harness.is_crash(ran):
        return "crash", detail, checked, ran
    if ran.get("rc") == harness.EXIT_INTERNAL_DEFECT:
        text = ((ran.get("err") or b"") + (ran.get("out") or b"")).decode(
            "utf-8", "replace"
        ).lower()
        if "malformed mir" in text:
            return "crash", detail, checked, ran
        return "soundness", detail, checked, ran
    if ran.get("rc") == harness.EXIT_USAGE_IO_RESOURCE_LIMIT:
        return "incomplete", detail, checked, ran
    if ran.get("rc") not in (0, harness.EXIT_SOURCE_ABORT):
        return "soundness", detail, checked, ran
    return "clear", detail, checked, ran


def is_present(expected: str, actual: str) -> bool:
    if expected == "false-reject":
        return actual == "false-reject"
    if expected == "soundness":
        return actual in ("soundness", "crash", "hang")
    if expected == "crash":
        return actual in ("crash", "hang")
    if expected == "hang":
        return actual == "hang"
    return actual not in ("clear", "rejected-other")


def main() -> int:
    parser = harness.make_parser(__doc__, limit=0, seed=None)
    parser.add_argument("--findings", type=Path)
    parser.add_argument("--expected", type=Path)
    args = harness.resolve_common(parser.parse_args(), "some-lang-findings")
    harness.require_binary(args.binary)
    if args.findings is None and args.expected is None:
        import gen_semantic
        import run_semantic

        if args.seed is None:
            args.seed = secrets.randbits(64)
        args.suite = "semantic"
        return run_semantic.run(args, gen_semantic.generate(args))
    if args.findings is None or args.expected is None:
        parser.error("custom replay requires both --findings and --expected")

    with open(args.expected, "r", encoding="utf-8") as handle:
        expected_map = json.load(handle)
    files = sorted(args.findings.glob("*.lang"))
    missing = sorted(expected_map.keys() - {path.name for path in files})
    if missing:
        print("error: missing finding files: %s" % ", ".join(missing))
        return 2
    if args.limit:
        files = files[: args.limit]
    if not files:
        print("error: no finding files in %s" % args.findings)
        return 2

    def verify_one(path: Path):
        actual, detail, checked, ran = classify(args.binary, path, args.timeout)
        expected = expected_map.get(path.name, {})
        status = expected.get("expected") or expected.get("status") or "unknown"
        verdict = "clear"
        if not expected or actual == "incomplete":
            verdict = "incomplete"
        elif is_present(status, actual):
            verdict = "PRESENT"
        return {
            "file": str(path),
            "name": path.name,
            "expected": status,
            "actual": actual,
            "present": verdict == "PRESENT",
            "verdict": verdict,
            "mapped": bool(expected),
            "detail": detail,
            "stderr": harness.short_bytes((ran or checked).get("err")),
        }

    rows = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for row in pool.map(verify_one, files):
            rows.append(row)

    present = sum(1 for row in rows if row["present"])
    unmapped = [row["name"] for row in rows if not row["mapped"]]
    incomplete = [row["name"] for row in rows if row["actual"] == "incomplete"]
    counts = Counter(row["actual"] for row in rows)
    payload = {
        "binary": str(args.binary),
        "total": len(rows),
        "present": present,
        "unmapped": unmapped,
        "actual_counts": dict(sorted(counts.items())),
        "findings": rows,
    }
    harness.write_json(args.out / "findings_report.json", payload)
    print(
        "verify: %d findings, %d present, %d clear"
        % (len(rows), present, sum(row["verdict"] == "clear" for row in rows))
    )
    for name, count in sorted(counts.items()):
        print("  %-20s %d" % (name, count))
    for row in rows:
        marker = row["verdict"]
        print(
            "  %-40s expected=%-13s actual=%-13s %s"
            % (row["name"], row["expected"], row["actual"], marker)
        )
    if unmapped:
        print("error: findings missing from %s: %s" % (args.expected, ", ".join(unmapped)))
        return 2
    if incomplete:
        print("error: incomplete verification: %s" % ", ".join(incomplete))
        return 2
    return 1 if present else 0


if __name__ == "__main__":
    raise SystemExit(main())
