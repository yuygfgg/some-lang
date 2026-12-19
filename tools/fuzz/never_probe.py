#!/usr/bin/env python3
"""Generate and run ``never``-in-sink probes."""

from __future__ import annotations

import concurrent.futures
from collections import Counter
from pathlib import Path

import harness


PROGRAMS = {
    "bin_right": (harness.ABORTS, "fn main() -> void { let x = 1 + abort(); }"),
    "bin_left": (harness.ABORTS, "fn main() -> void { let x = abort() + 1; }"),
    "cmp_right": (harness.ABORTS, "fn main() -> void { let b = 1 < abort(); }"),
    "and_left": (harness.ABORTS, "fn main() -> void { let b = abort() && true; }"),
    "and_right": (harness.ABORTS, "fn main() -> void { let b = true && abort(); }"),
    "not": (harness.ABORTS, "fn main() -> void { let b = !abort(); }"),
    "neg": (harness.ABORTS, "fn main() -> void { let x = -abort(); }"),
    "index": (harness.ABORTS, "fn main() -> void { let a:[i64;2]=[1,2]; let x = a[abort()]; }"),
    "index_expr": (harness.ABORTS, "fn main() -> void { let a:[i64;2]=[1,2]; let x = a[1+abort()]; }"),
    "range_lo": (harness.ABORTS, "fn main() -> void { let a:[i64;2]=[1,2]; let s = &a[abort()..1]; }"),
    "range_hi": (harness.ABORTS, "fn main() -> void { let a:[i64;2]=[1,2]; let s = &a[0..abort()]; }"),
    "for_range_lo": (harness.ABORTS, "import /fmt/raw as out; fn main() -> void { for (i in abort()..3) { out::write_i64(i); } }"),
    "for_range_hi": (harness.ABORTS, "import /fmt/raw as out; fn main() -> void { for (i in 0..abort()) { out::write_i64(i); } }"),
    "deref": (harness.ABORTS, "fn main() -> void { let x = *abort(); }"),
    "addr": (harness.REJECTS, "fn main() -> void { let x = &abort(); }"),
    "addrmut": (harness.REJECTS, "fn main() -> void { let x = &mut abort(); }"),
    "field": (harness.ABORTS, "fn main() -> void { let x = abort().0; }"),
    "field_s": (harness.ABORTS, "struct S{a:i64;} fn main() -> void { let x = abort().a; }"),
    "cast": (harness.ABORTS, "fn main() -> void { let x = abort() as i64; }"),
    "match_scrut": (harness.ABORTS, 'import /fmt/raw as out; fn main() -> void { match (abort()) { 0 => { out::write_bytes("z"); }, _ => { out::write_bytes("n"); } } }'),
    "assign_rhs": (harness.ABORTS, "fn main() -> void { let @x: i64 = 1; x = abort(); }"),
    "tuple_elem": (harness.ABORTS, "fn main() -> void { let t = (1, abort(), 3); }"),
    "array_elem": (harness.ABORTS, "fn main() -> void { let a = [1, abort(), 3]; }"),
    "struct_field": (harness.ABORTS, "struct S{a:i64;b:i64;} fn main() -> void { let s = S{a:1,b:abort()}; }"),
    "call_arg": (harness.ABORTS, "fn f(x:i64)->void{} fn main() -> void { f(abort()); }"),
    "variant": (harness.ABORTS, "fn main() -> void { let o = Option::Some(abort()); }"),
    "block": (harness.ABORTS, "fn main() -> void { let x: i64 = { abort() }; }"),
    "if_cond": (harness.ABORTS, 'import /fmt/raw as out; fn main() -> void { if (abort()) { out::write_bytes("x"); } }'),
    "while_cond": (harness.ABORTS, "fn main() -> void { while (abort()) { } }"),
    "matrix_count": (harness.ABORTS, "fn main() -> void { let m = matrix_from_values(abort(), 2, [1,2]); }"),
    "matrix_row": (harness.ABORTS, "fn main() -> void { let @m = matrix_from_values(2,2,[1,2,3,4]); let @v = matrix_rows(&mut m); let c = element_mut(&mut v, abort(), 0); }"),
    "return_never": (harness.ABORTS, "import /fmt/raw as out; fn f() -> i64 { return abort(); } fn main() -> void { out::write_i64(f()); }"),
    "gen_yield": (harness.ABORTS, "gen g() -> i64 { yield abort(); } fn main() -> void { let @g=g(); let x=next(&mut g); }"),
    "closure": (harness.Expected(), "fn main() -> void { let f: fn()->i64 = || abort(); }"),
    "index_assign": (harness.ABORTS, "fn main() -> void { let @a:[i64;2]=[1,2]; a[abort()] = 5; }"),
    "slice_method": (harness.ABORTS, "fn main() -> void { let @a:[i64;2]=[1,2]; let (l,r)=split_at(&mut a[..], abort()); }"),
}


def main() -> int:
    parser = harness.make_parser("Generate and run never-in-sink probes", limit=0)
    parser.add_argument("--suite", default="never")
    args = harness.resolve_common(parser.parse_args(), "some-lang-never")
    harness.require_binary(args.binary)
    out = args.out / args.suite
    out.mkdir(parents=True, exist_ok=True)
    names = sorted(PROGRAMS)
    if args.limit:
        names = names[: args.limit]
    files = []
    for name in names:
        path = out / (name + ".lang")
        path.write_text(PROGRAMS[name][1] + "\n", encoding="utf-8")
        files.append(path)

    def run_one(path: Path):
        return harness.audit_program(
            args.binary, path, args.timeout, dumps=False, determinism=False, expected=PROGRAMS[path.stem][0]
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
    harness.write_jsonl(out / "anomalies.jsonl", rows)
    harness.write_json(
        args.out / "never_summary.json",
        {
            "binary": str(args.binary),
            "total": len(files),
            "anomaly_count": len(rows),
            "kinds": dict(sorted(kinds.items())),
        },
    )
    print("never_probe: %d probes, %d anomalies" % (len(files), len(rows)))
    for kind, count in sorted(kinds.items()):
        print("  %-32s %d" % (kind, count))
    harness.print_anomalies(records)
    return 1 if rows else 0


if __name__ == "__main__":
    raise SystemExit(main())
