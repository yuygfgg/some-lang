#!/usr/bin/env python3
"""Run move/use probes and report accepted programs that fail at run time."""

from __future__ import annotations

import concurrent.futures
from collections import Counter
from pathlib import Path

import harness


def main() -> int:
    parser = harness.make_parser("Run move/use probe programs", limit=0)
    parser.add_argument("--suite", default="moves")
    parser.add_argument("--manifest", type=Path, default=None)
    args = harness.resolve_common(parser.parse_args(), "some-lang-moves-run")
    harness.require_binary(args.binary)

    manifest = args.manifest or (args.out / (args.suite + "_manifest.json"))
    if manifest.exists():
        cases = harness.load_manifest(manifest, args.out)
        files = [case["path"] for case in cases]
    else:
        files = harness.collect_lang(args.out / args.suite)
    files = sorted(Path(path) for path in files)
    if args.limit:
        files = files[: args.limit]
    if not files:
        print("error: no move probes found")
        return 2

    def run_one(path: Path):
        return harness.audit_program(
            args.binary, path, args.timeout, dumps=False, determinism=False
        )

    records = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for record in pool.map(run_one, files):
            records.append(record)

    rows = []
    kinds = Counter()
    for record in records:
        for item in record.get("anomalies", []):
            kinds[item["kind"]] += 1
            row = dict(item)
            row["file"] = record["file"]
            row["check"] = record.get("check")
            row["run"] = record.get("run")
            rows.append(row)

    harness.write_jsonl(args.out / "moves_anomalies.jsonl", rows)
    harness.write_json(
        args.out / "moves_summary.json",
        {
            "binary": str(args.binary),
            "total": len(files),
            "anomaly_count": len(rows),
            "kinds": dict(sorted(kinds.items())),
        },
    )
    print(
        "run_moves: %d probes, %d anomalies"
        % (len(files), len(rows))
    )
    for kind, count in sorted(kinds.items()):
        print("  %-32s %d" % (kind, count))
    harness.print_anomalies(records)
    return 1 if rows else 0


if __name__ == "__main__":
    raise SystemExit(main())
