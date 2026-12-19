#!/usr/bin/env python3
"""Generate and run edge-case probes across the language surface."""

from __future__ import annotations

import concurrent.futures
from collections import Counter
from pathlib import Path

import harness


PROGRAMS = {
    "empty_struct": (harness.Expected(), "struct S {} fn main() -> void { let s = S {}; drop s; }"),
    "unit_struct_semi": (harness.REJECTS, "struct S; fn main() -> void { }"),
    "empty_enum": (harness.Expected(), "enum E {} fn main() -> void { }"),
    "empty_enum_match": (harness.Expected(), "enum E {} fn f(e: E) -> void { match (e) { } } fn main() -> void { }"),
    "match_empty_never": (harness.Expected(), "enum E {} fn f(e: E) -> i64 { match (e) { } } fn main() -> void { }"),
    "zero_inline": (harness.Expected(stdout="0"), "import /fmt/raw as out; fn main() -> void { let a: [i64;0] = []; out::write_i64(len(&a[..]) as i64); }"),
    "zero_owned": (harness.Expected(stdout="0"), "import /fmt/raw as out; fn main() -> void { let a: Array<i64> = []; out::write_i64(len(&a[..]) as i64); }"),
    "zero_nested": (harness.Expected(stdout="2"), "import /fmt/raw as out; fn main() -> void { let a: [[i64;0];2] = [[],[]]; out::write_i64(len(&a[..]) as i64); }"),
    "array_of_zero": (harness.Expected(stdout="2"), "import /fmt/raw as out; fn main() -> void { let a: Array<[i64;0]> = [[],[]]; out::write_i64(len(&a[..]) as i64); }"),
    "tuple_one": (harness.Expected(stdout="7"), "import /fmt/raw as out; fn main() -> void { let t: (i64,) = (7,); out::write_i64(t.0); }"),
    "unit_void": (harness.Expected(stdout="a"), 'import /fmt/raw as out; fn main() -> void { let x: void = (); let y: void = out::write_bytes("a"); }'),
    "rec_box_struct": (harness.ABORTS, "struct N { v: i64; next: Box<N>; } fn main() -> void { let n = N{v:1,next:boxed(N{v:2,next:boxed(N{v:3,next:boxed(N{v:4,next:abort()})})})}; }"),
    "rec_array_struct": (harness.Expected(), "struct T { kids: Array<T>; } fn main() -> void { let @t = T{kids:[]}; }"),
    "rec_generic": (harness.Expected(), "struct N<T> { v: T; next: Box<N<T>>; } fn main() -> void { }"),
    "inline_rec": (harness.REJECTS, "struct N { next: N; } fn main() -> void { }"),
    "generic_nested": (harness.Expected(stdout="1"), "import /fmt/raw as out; struct S<T>{x:T;} fn main() -> void { let s: S<S<S<i64>>> = S{x:S{x:S{x:1}}}; out::write_i64(s.x.x.x); }"),
    "generic_explicit_nested": (harness.Expected(stdout="1"), "import /fmt/raw as out; fn id<T>(x:T)->T{move x} fn main() -> void { out::write_i64(id::<i64>(1)); }"),
    "many_generics": (harness.Expected(), "fn f<A,B,C,D>(a:A,b:B,c:C,d:D)->void{} fn main() -> void { f(1,true,2.0,()); }"),
    "empty_func": (harness.Expected(), "fn f() -> void {} fn main() -> void { f(); }"),
    "never_fn_value": (harness.ABORTS, "import /fmt/raw as out; fn n() -> never { abort() } fn main() -> void { let f: fn() -> i64 = n; out::write_i64(f()); }"),
    "gen_void": (harness.Expected(), "gen g() -> void { yield (); } fn main() -> void { let @g = g(); let x = next(&mut g); drop x; }"),
    "gen_never": (harness.ABORTS, "gen g() -> never { abort(); } fn main() -> void { let @g=g(); let x=next(&mut g); }"),
    "match_nested_pat": (harness.Expected(stdout="1"), 'import /fmt/raw as out; enum E{A(i64,i64),B} fn main() -> void { let e=E::A(1,2); match (e) { E::A(0,_)=>{out::write_bytes("z");}, E::A((x),_) => { out::write_i64(x); }, _=>{} } }'),
    "match_bool_dup": (harness.REJECTS, "fn main() -> void { match (true) { true=>{}, true=>{}, } }"),
    "match_opt_dup": (harness.REJECTS, "fn main() -> void { let o: Option<i64> = Option::None; match (o) { Option::None=>{}, _=>{}, Option::None=>{} } }"),
    "if_no_else_value": (harness.REJECTS, "fn main() -> void { let x = if (true) { 1 }; }"),
    "while_value": (harness.Expected(), "fn main() -> void { let x = while (false) { }; }"),
    "assign_deferred_call": (harness.Expected(stdout="5"), "import /fmt/raw as out; struct I{a:i64;} struct O{inner:I;} fn k(v:i64)->i64{v+1} fn main() -> void { let @o=O{inner:I{a:1}}; o.inner = I{a:k(4)}; out::write_i64(o.inner.a); }"),
    "assign_nested_deferred": (harness.Expected(stdout="7"), "import /fmt/raw as out; struct I{a:i64;} struct O{inner:I;} fn k(v:i64)->I{I{a:v}} fn main() -> void { let @o=O{inner:I{a:1}}; o.inner = k(7); out::write_i64(o.inner.a); }"),
    "assign_tuple_deferred": (harness.Expected(stdout="5"), "import /fmt/raw as out; fn k(v:i64)->i64{v+1} fn main() -> void { let @t=(1,2); t.0 = k(4); out::write_i64(t.0); }"),
    "assign_index_deferred": (harness.Expected(stdout="5"), "import /fmt/raw as out; fn k(v:i64)->i64{v+1} fn main() -> void { let @a:[i64;2]=[1,2]; a[1] = k(4); out::write_i64(a[1]); }"),
    "assign_box_deferred": (harness.Expected(stdout="5"), "import /fmt/raw as out; fn k(v:i64)->i64{v+1} fn main() -> void { let @b=boxed(1); *b = k(4); out::write_i64(*b); }"),
    "partial_init_call": (harness.Expected(stdout="14"), "import /fmt/raw as out; struct P{x:i64;y:i64;} fn k()->i64{7} fn main() -> void { let @p:P; p.x=k(); p.y=k(); out::write_i64(p.x+p.y); }"),
    "partial_init_if": (harness.Expected(stdout="4"), "import /fmt/raw as out; struct P{x:i64;y:i64;} fn main() -> void { let @p:P; if (true) { p.x=1; } else { p.x=2; } p.y=3; out::write_i64(p.x+p.y); }"),
    "module_like": (harness.Expected(stdout="21"), "import /fmt/raw as out; fn main() -> void { let x = 1; { let x = x + 1; out::write_i64(x); } out::write_i64(x); }"),
    "break_value": (harness.Expected(stdout="2"), "import /fmt/raw as out; fn main() -> void { let @i=0; while (i<3) { i+=1; if (i==2) { break; } } out::write_i64(i); }"),
    "continue_cleanup": (harness.Expected(stdout="8"), "import /fmt/raw as out; fn main() -> void { let @s=0; for (i in 0..5) { if (i==2) { continue; } s+=i; } out::write_i64(s); }"),
    "nested_for_break": (harness.Expected(stdout="3"), "import /fmt/raw as out; fn main() -> void { let @s=0; for (i in 0..3) { for (j in 0..3) { if (j==1) { break; } s+=1; } } out::write_i64(s); }"),
    "for_over_owned_structs": (harness.Expected(stdout="3"), "import /fmt/raw as out; struct S{v:i64;} fn main() -> void { let @s=0; for (x in [S{v:1},S{v:2}]) { s+=x.v; } out::write_i64(s); }"),
    "box_matrix": (harness.Expected(stdout="2"), "import /fmt/raw as out; fn main() -> void { let @b = boxed(matrix_from_values(2,2,[1,2,3,4])); let v = matrix_rows(&mut *b); out::write_i64(row_count(&v) as i64); }"),
    "matrix_zero_zero": (harness.Expected(stdout="00"), "import /fmt/raw as out; fn main() -> void { let @m: Matrix<i64> = matrix_from_values(0,0,[]); let v=matrix_rows(&mut m); out::write_i64(row_count(&v) as i64); out::write_i64(column_count(&v) as i64); }"),
    "matrix_wrong_values": (harness.ABORTS, "fn main() -> void { let @m = matrix_from_values(2,2,[1,2,3]); }"),
    "matrix_oob_count": (harness.ABORTS, "fn main() -> void { let @m = matrix_from_values(2,2,[1,2,3,4,5]); }"),
    "slice_zero_split": (harness.Expected(stdout="0"), "import /fmt/raw as out; fn main() -> void { let @a:[i64;0]=[]; let (l,r)=split_at(&mut a[..],0); out::write_i64(len(&(*l)[..]) as i64); }"),
    "slice_recombine_gap": (harness.Expected(stdout="0"), "import /fmt/raw as out; fn main() -> void { let @a:[i64;4]=[1,2,3,4]; let w=&mut a[..]; let (l,m)=split_at(move w,2); let (x,y)=split_at(move m,1); match (recombine_slices(move l,move y)) { Result::Ok(@j)=>{drop j; out::write_i64(1);}, Result::Err((p,q))=>{drop p; drop q; out::write_i64(0);} } }"),
    "closure_move_env": (harness.REJECTS, "import /fmt/raw as out; fn main() -> void { let @a:Array<i64> = [1]; let f=|x:i64| with(v=move a){ push(&mut v, x); len(&v[..]) }; out::write_i64(f(2) as i64); }"),
    "closure_capture_borrow": (harness.Expected(stdout="1"), "import /fmt/raw as out; fn main() -> void { let @a:Array<i64> = [1]; let f=|| with(r=&a[..]) { len(r) as i64 }; out::write_i64(f()); }"),
    "qmark_nested": (harness.Expected(stdout="2"), "import /fmt/raw as out; enum E{Bad} fn g(ok:bool)->Result<i64,E>{if(ok){Result::Ok(1)}else{Result::Err(E::Bad)}} fn h(ok:bool)->Result<i64,E>{let x=g(ok)?; Result::Ok(x+1)} fn main()->void{match(h(true)){Result::Ok(v)=>{out::write_i64(v);},Result::Err(e)=>{drop e;}}}"),
    "qmark_cleanup": (harness.Expected(stdout="-1"), "import /fmt/raw as out; enum E{Bad} struct S{a:Array<i64>;} fn g(ok:bool)->Result<i64,E>{if(ok){Result::Ok(1)}else{Result::Err(E::Bad)}} fn h(ok:bool)->Result<i64,E>{let s=S{a:[1,2]}; let x=g(ok)?; drop s; Result::Ok(x)} fn main()->void{match(h(false)){Result::Ok(v)=>{out::write_i64(v);},Result::Err(e)=>{drop e; out::write_i64(-1);}}}"),
    "index_usize_max": (harness.ABORTS, "import /fmt/raw as out; fn main() -> void { let a:[i64;2]=[1,2]; let i: usize = 18446744073709551615; out::write_i64(a[i]); }"),
    "index_usize_max_m1": (harness.ABORTS, "import /fmt/raw as out; fn main() -> void { let a:[i64;2]=[1,2]; let i: usize = 18446744073709551614; out::write_i64(a[i]); }"),
    "arr_push_grow_borrow": (harness.REJECTS, "fn main() -> void { let @a:Array<i64> = [1]; let r=&mut a[0]; push(&mut a,2); drop r; }"),
    "arr_remove_borrow": (harness.REJECTS, "fn main() -> void { let @a:Array<i64> = [1,2]; let r=&mut a[0]; let x=remove(&mut a,1); drop r; }"),
    "arr_push_after_last_use": (harness.Expected(), "fn main() -> void { let @a:Array<i64> = [1]; let r=&mut a[0]; *r=3; push(&mut a,2); }"),
    "arr_remove_after_last_use": (harness.Expected(), "fn main() -> void { let @a:Array<i64> = [1,2]; let r=&mut a[0]; *r=3; let x=remove(&mut a,1); }"),
    "string_escape": (harness.Expected(stdout="a\tb\nc\\d\"e\n"), r'import /fmt/raw as out; fn main() -> void { out::write_bytes("a\tb\nc\\d\"e\n"); }'),
    "string_empty": (harness.Expected(), 'import /fmt/raw as out; fn main() -> void { out::write_bytes(""); }'),
    "string_long": (harness.Expected(stdout="x" * 10000), 'import /fmt/raw as out; fn main() -> void { out::write_bytes("' + ("x" * 10000) + '"); }'),
}


def main() -> int:
    parser = harness.make_parser("Generate and run edge probes", limit=0)
    parser.add_argument("--suite", default="edge")
    args = harness.resolve_common(parser.parse_args(), "some-lang-edge")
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
            args.binary, path, args.timeout, dumps=True, determinism=False, expected=PROGRAMS[path.stem][0]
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
        args.out / "edge_summary.json",
        {
            "binary": str(args.binary),
            "total": len(files),
            "anomaly_count": len(rows),
            "kinds": dict(sorted(kinds.items())),
        },
    )
    print("edge_probe: %d probes, %d anomalies" % (len(files), len(rows)))
    for kind, count in sorted(kinds.items()):
        print("  %-32s %d" % (kind, count))
    harness.print_anomalies(records)
    return 1 if rows else 0


if __name__ == "__main__":
    raise SystemExit(main())
