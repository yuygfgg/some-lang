#!/usr/bin/env python3
"""Check that accepted programs dump (and optionally run) deterministically."""

from __future__ import annotations

import concurrent.futures
from collections import Counter
from pathlib import Path

import harness


def main() -> int:
    parser = harness.make_parser("Check dump/run determinism", limit=0)
    parser.add_argument("--dir", type=Path, default=None)
    parser.add_argument("--manifest", type=Path, default=None)
    parser.add_argument("--modes", default="mir,schema,analysis")
    parser.add_argument(
        "--run", dest="run_too", action="store_true", default=True,
        help="also compare two runs (default)",
    )
    parser.add_argument(
        "--no-run", dest="run_too", action="store_false",
        help="only compare dumps",
    )
    args = harness.resolve_common(parser.parse_args(), "some-lang-determinism")
    harness.require_binary(args.binary)
    modes = [mode.strip() for mode in args.modes.split(",") if mode.strip()]

    if args.manifest is not None:
        files = [case["path"] for case in harness.load_manifest(args.manifest, args.out)]
    else:
        files = harness.collect_lang(args.dir or (args.out / "variants"))
    files = sorted(Path(path) for path in files)
    if args.limit:
        files = files[: args.limit]
    if not files:
        print("error: no .lang files to inspect")
        return 2

    def inspect(path: Path):
        anomalies = []
        checked = harness.check_program(args.binary, path, args.timeout)
        if checked.get("timeout") or harness.is_crash(checked) or checked.get("rc") != 0:
            return path, checked, anomalies
        for mode in modes:
            first = harness.dump_program(args.binary, mode, path, args.timeout)
            second = harness.dump_program(args.binary, mode, path, args.timeout)
            if first.get("timeout") or second.get("timeout"):
                anomalies.append(
                    harness.anomaly("dump_%s_timeout" % mode, "dump", second)
                )
            elif harness.is_crash(first) or harness.is_crash(second):
                anomalies.append(
                    harness.anomaly("dump_%s_crash" % mode, "dump", second)
                )
            elif first.get("rc") != 0 or second.get("rc") != 0:
                anomalies.append(
                    harness.anomaly("dump_%s_failed" % mode, "dump", second)
                )
            elif first.get("out") != second.get("out"):
                anomalies.append(
                    harness.anomaly(
                        "dump_%s_nondeterministic" % mode,
                        "dump",
                        second,
                        first_bytes=len(first.get("out") or b""),
                        second_bytes=len(second.get("out") or b""),
                    )
                )
        if args.run_too:
            first = harness.run_program(args.binary, path, args.timeout)
            second = harness.run_program(args.binary, path, args.timeout)
            if first.get("timeout") or second.get("timeout"):
                anomalies.append(
                    harness.anomaly("run_nondeterministic", "run", second)
                )
            elif harness.is_crash(first) or harness.is_crash(second):
                anomalies.append(
                    harness.anomaly("run_nondeterministic", "run", second)
                )
            elif (
                first.get("rc") != second.get("rc")
                or first.get("out") != second.get("out")
            ):
                anomalies.append(
                    harness.anomaly(
                        "run_nondeterministic",
                        "run",
                        second,
                        first_rc=first.get("rc"),
                        second_rc=second.get("rc"),
                    )
                )
        return path, checked, anomalies

    rows = []
    kinds = Counter()
    inspected = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for path, checked, anomalies in pool.map(inspect, files):
            if checked.get("timeout") or harness.is_crash(checked) or checked.get("rc") != 0:
                continue
            inspected += 1
            for item in anomalies:
                kinds[item["kind"]] += 1
                row = dict(item)
                row["file"] = str(path)
                rows.append(row)

    harness.write_jsonl(args.out / "determinism.jsonl", rows)
    harness.write_json(
        args.out / "determinism_summary.json",
        {
            "binary": str(args.binary),
            "total_files": len(files),
            "accepted_files": inspected,
            "anomaly_count": len(rows),
            "kinds": dict(sorted(kinds.items())),
        },
    )
    print(
        "determinism: %d files, %d accepted, %d anomalies"
        % (len(files), inspected, len(rows))
    )
    for kind, count in sorted(kinds.items()):
        print("  %-32s %d" % (kind, count))
    for row in rows[:40]:
        print("  %s: %s" % (row["file"], row["kind"]))
    return 1 if rows else 0


if __name__ == "__main__":
    raise SystemExit(main())
