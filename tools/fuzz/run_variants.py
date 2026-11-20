#!/usr/bin/env python3
"""Run a generated corpus through check/run/dump and report anomalies.

Findings include ``check == 0`` followed by a nonzero ``run`` exit (other than
the documented source-abort code 3), compiler panics/signals, timeouts, dump
failures, and nondeterministic dumps or runs.
"""

from __future__ import annotations

import concurrent.futures
from collections import Counter
from pathlib import Path

import harness


def main() -> int:
    parser = harness.make_parser(
        "Differential runner for a generated .lang corpus", limit=0
    )
    parser.add_argument(
        "--dir", type=Path, default=None,
        help="corpus directory (default: <out>/variants)",
    )
    parser.add_argument(
        "--manifest", type=Path, default=None,
        help="optional manifest whose file entries select the corpus",
    )
    parser.add_argument(
        "--determinism",
        dest="determinism",
        action="store_true",
        default=True,
        help="run dumps and runs twice and compare (default)",
    )
    parser.add_argument(
        "--no-determinism",
        dest="determinism",
        action="store_false",
        help="skip the second dump/run comparison",
    )
    parser.add_argument(
        "--no-dumps", action="store_true", help="skip dump failure checks"
    )
    args = harness.resolve_common(parser.parse_args(), "some-lang-variants")
    harness.require_binary(args.binary)

    if args.manifest is not None:
        files = [case["path"] for case in harness.load_manifest(args.manifest, args.out)]
    else:
        corpus = args.dir or (args.out / "variants")
        files = harness.collect_lang(corpus)
    files = sorted(Path(path) for path in files)
    if args.limit:
        files = files[: args.limit]
    if not files:
        print("error: no .lang files to run")
        return 2

    def run_one(path: Path):
        return harness.audit_program(
            args.binary,
            path,
            args.timeout,
            dumps=not args.no_dumps,
            determinism=args.determinism,
        )

    records = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for index, record in enumerate(pool.map(run_one, files), 1):
            records.append(record)
            if args.verbose and index % 50 == 0:
                print("... %d/%d" % (index, len(files)))

    anomaly_rows = []
    kinds = Counter()
    accepted = 0
    rejected = 0
    for record in records:
        check_rc = record["check"]["rc"] if record.get("check") else None
        if check_rc == 0:
            accepted += 1
        elif check_rc is not None:
            rejected += 1
        for item in record.get("anomalies", []):
            kinds[item["kind"]] += 1
            row = dict(item)
            row["file"] = record["file"]
            row["check"] = record.get("check")
            row["run"] = record.get("run")
            anomaly_rows.append(row)

    harness.write_jsonl(args.out / "anomalies.jsonl", anomaly_rows)
    summary = {
        "binary": str(args.binary),
        "total": len(files),
        "accepted_by_check": accepted,
        "rejected_by_check": rejected,
        "files_with_anomalies": sum(1 for r in records if r.get("anomalies")),
        "anomaly_count": len(anomaly_rows),
        "kinds": dict(sorted(kinds.items())),
        "determinism": args.determinism,
    }
    harness.write_json(args.out / "run_variants_summary.json", summary)

    print(
        "run_variants: %d files, %d accepted, %d rejected, %d anomalies in %d files"
        % (
            summary["total"],
            summary["accepted_by_check"],
            summary["rejected_by_check"],
            summary["anomaly_count"],
            summary["files_with_anomalies"],
        )
    )
    for kind, count in sorted(kinds.items()):
        print("  %-32s %d" % (kind, count))
    harness.print_anomalies(records)
    print("anomalies: %s" % (args.out / "anomalies.jsonl"))
    return 1 if anomaly_rows else 0


if __name__ == "__main__":
    raise SystemExit(main())
