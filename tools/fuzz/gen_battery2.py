#!/usr/bin/env python3
"""Generate the second-round semantic battery (never, bool, numerics, parse)."""

from __future__ import annotations

from pathlib import Path

import harness


NEVER = [
    ("never_if", "import /fmt/raw as out; fn main() -> void { let c = true; let x: i64 = if (c) { 1 } else { abort() }; out::write_i64(x); }", "valid", "1"),
    ("never_if_false", "import /fmt/raw as out; fn main() -> void { let c = false; let x: i64 = if (c) { 1 } else { abort() }; out::write_i64(x); }", "abort", ""),
    ("never_match", "import /fmt/raw as out; fn main() -> void { let b = true; let x: i64 = match (b) { true => 1, false => abort(), }; out::write_i64(x); }", "valid", "1"),
    ("never_tuple_last", "fn main() -> void { let t: (i64, i64) = (1, abort()); }", "abort", ""),
    ("never_array_last", "import /fmt/raw as out; fn main() -> void { let c = false; let a: [i64; 2] = [1, if (c) { 2 } else { abort() }]; out::write_i64(a[0]); }", "abort", ""),
    ("never_call_arg_last", "import /fmt/raw as out; fn f(a: i64, b: i64) -> void { out::write_i64(a); } fn main() -> void { f(1, abort()); }", "abort", ""),
    ("never_struct_last", "struct S { a: i64; b: i64; } fn main() -> void { let s = S { a: 1, b: abort() }; }", "abort", ""),
    ("never_field", "import /fmt/raw as out; struct S { a: i64; b: i64; } fn main() -> void { let s = S { a: 1, b: 2 }; let x: i64 = s.a; out::write_i64(x); }", "valid", "1"),
    ("never_closure", "import /fmt/raw as out; fn main() -> void { let f: fn() -> i64 = || abort(); out::write_i64(f()); }", "abort", ""),
    ("never_gen_yield", "gen g() -> i64 { yield abort(); } fn main() -> void { let @g = g(); let x = next(&mut g); drop x; }", "abort", ""),
    ("never_return", "import /fmt/raw as out; fn f() -> i64 { abort() } fn main() -> void { out::write_i64(f()); }", "abort", ""),
    ("never_let", "import /fmt/raw as out; fn main() -> void { let x: i64 = abort(); out::write_i64(x); }", "abort", ""),
    ("never_while_cond", "fn main() -> void { while (abort()) { } }", "abort", ""),
    ("never_index", "import /fmt/raw as out; fn main() -> void { let a: [i64;2]=[1,2]; out::write_i64(a[abort()]); }", "abort", ""),
    ("never_binop", "fn main() -> void { let x = 1 + abort(); }", "abort", ""),
    ("never_assign", "fn main() -> void { let @x: i64 = 1; x = abort(); }", "abort", ""),
]

BOOLS = [
    ("bool_const_if", 'import /fmt/raw as out; fn main() -> void { if (true) { out::write_bytes("t"); } else { out::write_bytes("f"); } out::write_bytes("\\n"); }', "valid", "t\n"),
    ("bool_const_while", 'import /fmt/raw as out; fn main() -> void { let @i=0; while (false) { i += 1; } out::write_i64(i); out::write_bytes("\\n"); }', "valid", "0\n"),
    ("bool_eq", 'import /fmt/raw as out; fn main() -> void { let t=(true,true); let (x,y)=t; out::write_i64(if (x == y) {1} else {0}); out::write_bytes("\\n"); }', "valid", "1\n"),
    ("bool_short_and", 'import /fmt/raw as out; fn f() -> bool { out::write_bytes("f"); true } fn main() -> void { let b = false && f(); if (b) { out::write_bytes("t"); } else { out::write_bytes("n"); } out::write_bytes("\\n"); }', "valid", "n\n"),
    ("bool_short_or", 'import /fmt/raw as out; fn f() -> bool { out::write_bytes("f"); true } fn main() -> void { let b = true || f(); if (b) { out::write_bytes("t"); } else { out::write_bytes("n"); } out::write_bytes("\\n"); }', "valid", "t\n"),
    ("bool_match", 'import /fmt/raw as out; fn main() -> void { let b = 1 == 2; match (b) { true => { out::write_bytes("t"); }, false => { out::write_bytes("f"); } } out::write_bytes("\\n"); }', "valid", "f\n"),
]

NUMERIC = [
    ("num_i8_max", 'import /fmt/raw as out; fn main() -> void { let x: i8 = 127; out::write_i64(x as i64); out::write_bytes("\\n"); }', "valid", "127\n"),
    ("num_i8_min", 'import /fmt/raw as out; fn main() -> void { let x: i8 = -128; out::write_i64(x as i64); out::write_bytes("\\n"); }', "valid", "-128\n"),
    ("num_u8_max", 'import /fmt/raw as out; fn main() -> void { let x: u8 = 255; out::write_i64(x as i64); out::write_bytes("\\n"); }', "valid", "255\n"),
    ("num_u32_max", 'import /fmt/raw as out; fn main() -> void { let x: u32 = 4294967295; out::write_i64(x as i64); out::write_bytes("\\n"); }', "valid", "4294967295\n"),
    ("num_i64_max", 'import /fmt/raw as out; fn main() -> void { let x: i64 = 9223372036854775807; out::write_i64(x); out::write_bytes("\\n"); }', "valid", "9223372036854775807\n"),
    ("num_u64_max_as", 'import /fmt/raw as out; fn main() -> void { let x: u64 = 18446744073709551615; out::write_i64(x as i64); out::write_bytes("\\n"); }', "abort", ""),
    ("num_f_to_i", 'import /fmt/raw as out; fn main() -> void { let x: f64 = -2.9; out::write_i64(x as i64); out::write_bytes("\\n"); }', "valid", "-2\n"),
    ("num_i_to_f", 'import /fmt/raw as out; fn main() -> void { let x: i64 = 7; let y: f64 = x as f64; out::write_i64(y as i64); out::write_bytes("\\n"); }', "valid", "7\n"),
    ("num_shift", 'import /fmt/raw as out; fn main() -> void { let x: i64 = 1; let y: i64 = x << 10; out::write_i64(y); out::write_bytes("\\n"); }', "valid", "1024\n"),
    ("num_shift_wide", 'import /fmt/raw as out; fn main() -> void { let x: i64 = 1; let y: i64 = x << 63; out::write_i64(y); out::write_bytes("\\n"); }', "abort", ""),
    ("num_overflow_add", 'fn main() -> void { let x: i8 = 127; let y: i8 = x + 1; }', "abort", ""),
    ("num_div0", 'import /fmt/raw as out; fn main() -> void { let x: i64 = 1; let y: i64 = 0; out::write_i64(x / y); }', "abort", ""),
    ("num_mod0", 'import /fmt/raw as out; fn main() -> void { let x: i64 = 1; let y: i64 = 0; out::write_i64(x % y); }', "abort", ""),
    ("num_min_div_neg", 'import /fmt/raw as out; fn main() -> void { let x: i64 = -9223372036854775807 - 1; let y: i64 = -1; out::write_i64(x / y); }', "abort", ""),
    ("num_f_to_i_nan", 'import /fmt/raw as out; fn main() -> void { let z: f64 = 0.0; let x: f64 = z / z; out::write_i64(x as i64); }', "abort", ""),
    ("num_i8_wrap_cast", 'import /fmt/raw as out; fn main() -> void { let x: i64 = 130; let y: i8 = x as i8; out::write_i64(y as i64); out::write_bytes("\\n"); }', "abort", ""),
    ("num_u8_neg_cast", 'import /fmt/raw as out; fn main() -> void { let x: i64 = -1; let y: u8 = x as u8; out::write_i64(y as i64); out::write_bytes("\\n"); }', "abort", ""),
]

PARSES = [
    ("parse_plus", 'import /fmt/raw as out; fn main() -> void { match (parse_i64("+42")) { Result::Ok(v)=>{out::write_i64(v);}, Result::Err(e)=>{drop e; out::write_i64(-1);} } out::write_bytes("\\n"); }', "valid", "42\n"),
    ("parse_minus", 'import /fmt/raw as out; fn main() -> void { match (parse_i64("-42")) { Result::Ok(v)=>{out::write_i64(v);}, Result::Err(e)=>{drop e; out::write_i64(-1);} } out::write_bytes("\\n"); }', "valid", "-42\n"),
    ("parse_empty", 'import /fmt/raw as out; fn main() -> void { match (parse_i64("")) { Result::Ok(v)=>{out::write_i64(v);}, Result::Err(e)=>{drop e; out::write_i64(-1);} } out::write_bytes("\\n"); }', "valid", "-1\n"),
    ("parse_sign_only", 'import /fmt/raw as out; fn main() -> void { match (parse_i64("-")) { Result::Ok(v)=>{out::write_i64(v);}, Result::Err(e)=>{drop e; out::write_i64(-1);} } out::write_bytes("\\n"); }', "valid", "-1\n"),
    ("parse_overflow", 'import /fmt/raw as out; fn main() -> void { match (parse_i64("9223372036854775808")) { Result::Ok(v)=>{out::write_i64(v);}, Result::Err(e)=>{drop e; out::write_i64(-1);} } out::write_bytes("\\n"); }', "valid", "-1\n"),
    ("parse_ws", 'import /fmt/raw as out; fn main() -> void { match (parse_i64(" 42")) { Result::Ok(v)=>{out::write_i64(v);}, Result::Err(e)=>{drop e; out::write_i64(-1);} } out::write_bytes("\\n"); }', "valid", "-1\n"),
    ("parse_max", 'import /fmt/raw as out; fn main() -> void { match (parse_i64("9223372036854775807")) { Result::Ok(v)=>{out::write_i64(v);}, Result::Err(e)=>{drop e; out::write_i64(-1);} } out::write_bytes("\\n"); }', "valid", "9223372036854775807\n"),
    ("parse_min", 'import /fmt/raw as out; fn main() -> void { match (parse_i64("-9223372036854775808")) { Result::Ok(v)=>{out::write_i64(v);}, Result::Err(e)=>{drop e; out::write_i64(-1);} } out::write_bytes("\\n"); }', "valid", "-9223372036854775808\n"),
]


def main() -> int:
    parser = harness.make_parser("Generate the semantic battery", limit=0)
    parser.add_argument("--suite", default="battery2")
    args = harness.resolve_common(parser.parse_args(), "some-lang-battery2")
    out = args.out / args.suite
    out.mkdir(parents=True, exist_ok=True)
    cases = []

    groups = [("n", NEVER), ("b", BOOLS), ("x", NUMERIC), ("p", PARSES)]
    for prefix, items in groups:
        for name, source, expect, stdout in items:
            if args.limit and len(cases) >= args.limit:
                break
            path = out / ("%s_%s.lang" % (prefix, name))
            path.write_text(source + "\n", encoding="utf-8")
            cases.append(
                {
                    "file": harness.record_path(path, args.out),
                    "name": "%s_%s" % (prefix, name),
                    "expect": expect,
                    "stdout": stdout,
                }
            )
        if args.limit and len(cases) >= args.limit:
            break

    manifest = args.out / (args.suite + "_manifest.json")
    harness.write_json(manifest, {"suite": args.suite, "count": len(cases), "cases": cases})
    print("generated %d battery cases in %s" % (len(cases), out))
    print("manifest: %s" % manifest)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
