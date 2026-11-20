#!/usr/bin/env python3
"""Generate the second-round semantic battery (never, bool, numerics, parse)."""

from __future__ import annotations

from pathlib import Path

import harness


NEVER = [
    ("never_if", "fn main() -> void { let c = true; let x: i64 = if (c) { 1 } else { abort() }; print_i64(x); }", "valid", "1"),
    ("never_if_false", "fn main() -> void { let c = false; let x: i64 = if (c) { 1 } else { abort() }; print_i64(x); }", "abort", ""),
    ("never_match", "fn main() -> void { let b = true; let x: i64 = match (b) { true => 1, false => abort(), }; print_i64(x); }", "valid", "1"),
    ("never_tuple_last", "fn main() -> void { let t: (i64, i64) = (1, abort()); }", "abort", ""),
    ("never_array_last", "fn main() -> void { let c = false; let a: [i64; 2] = [1, if (c) { 2 } else { abort() }]; print_i64(a[0]); }", "abort", ""),
    ("never_call_arg_last", "fn f(a: i64, b: i64) -> void { print_i64(a); } fn main() -> void { f(1, abort()); }", "abort", ""),
    ("never_struct_last", "struct S { a: i64; b: i64; } fn main() -> void { let s = S { a: 1, b: abort() }; }", "abort", ""),
    ("never_field", "struct S { a: i64; b: i64; } fn main() -> void { let s = S { a: 1, b: 2 }; let x: i64 = s.a; print_i64(x); }", "valid", "1"),
    ("never_closure", "fn main() -> void { let f: fn() -> i64 = || abort(); print_i64(f()); }", "abort", ""),
    ("never_gen_yield", "gen g() -> i64 { yield abort(); } fn main() -> void { let @g = g(); let x = resume(&mut g); drop x; }", "abort", ""),
    ("never_return", "fn f() -> i64 { abort() } fn main() -> void { print_i64(f()); }", "abort", ""),
    ("never_let", "fn main() -> void { let x: i64 = abort(); print_i64(x); }", "abort", ""),
    ("never_while_cond", "fn main() -> void { while (abort()) { } }", "abort", ""),
    ("never_index", "fn main() -> void { let a: [i64;2]=[1,2]; print_i64(a[abort()]); }", "abort", ""),
    ("never_binop", "fn main() -> void { let x = 1 + abort(); }", "abort", ""),
    ("never_assign", "fn main() -> void { let @x: i64 = 1; x = abort(); }", "abort", ""),
]

BOOLS = [
    ("bool_const_if", 'fn main() -> void { if (true) { print("t"); } else { print("f"); } print("\\n"); }', "valid", "t\n"),
    ("bool_const_while", 'fn main() -> void { let @i=0; while (false) { i += 1; } print_i64(i); print("\\n"); }', "valid", "0\n"),
    ("bool_eq", 'fn main() -> void { let t=(true,true); let (x,y)=t; print_i64(if (x == y) {1} else {0}); print("\\n"); }', "valid", "1\n"),
    ("bool_short_and", 'fn f() -> bool { print("f"); true } fn main() -> void { let b = false && f(); if (b) { print("t"); } else { print("n"); } print("\\n"); }', "valid", "n\n"),
    ("bool_short_or", 'fn f() -> bool { print("f"); true } fn main() -> void { let b = true || f(); if (b) { print("t"); } else { print("n"); } print("\\n"); }', "valid", "t\n"),
    ("bool_match", 'fn main() -> void { let b = 1 == 2; match (b) { true => { print("t"); }, false => { print("f"); } } print("\\n"); }', "valid", "f\n"),
]

NUMERIC = [
    ("num_i8_max", 'fn main() -> void { let x: i8 = 127; print_i64(x as i64); print("\\n"); }', "valid", "127\n"),
    ("num_i8_min", 'fn main() -> void { let x: i8 = -128; print_i64(x as i64); print("\\n"); }', "valid", "-128\n"),
    ("num_u8_max", 'fn main() -> void { let x: u8 = 255; print_i64(x as i64); print("\\n"); }', "valid", "255\n"),
    ("num_u32_max", 'fn main() -> void { let x: u32 = 4294967295; print_i64(x as i64); print("\\n"); }', "valid", "4294967295\n"),
    ("num_i64_max", 'fn main() -> void { let x: i64 = 9223372036854775807; print_i64(x); print("\\n"); }', "valid", "9223372036854775807\n"),
    ("num_u64_max_as", 'fn main() -> void { let x: u64 = 18446744073709551615; print_i64(x as i64); print("\\n"); }', "abort", ""),
    ("num_f_to_i", 'fn main() -> void { let x: f64 = -2.9; print_i64(x as i64); print("\\n"); }', "valid", "-2\n"),
    ("num_i_to_f", 'fn main() -> void { let x: i64 = 7; let y: f64 = x as f64; print_i64(y as i64); print("\\n"); }', "valid", "7\n"),
    ("num_shift", 'fn main() -> void { let x: i64 = 1; let y: i64 = x << 10; print_i64(y); print("\\n"); }', "valid", "1024\n"),
    ("num_shift_wide", 'fn main() -> void { let x: i64 = 1; let y: i64 = x << 63; print_i64(y); print("\\n"); }', "abort", ""),
    ("num_overflow_add", 'fn main() -> void { let x: i8 = 127; let y: i8 = x + 1; }', "abort", ""),
    ("num_div0", 'fn main() -> void { let x: i64 = 1; let y: i64 = 0; print_i64(x / y); }', "abort", ""),
    ("num_mod0", 'fn main() -> void { let x: i64 = 1; let y: i64 = 0; print_i64(x % y); }', "abort", ""),
    ("num_min_div_neg", 'fn main() -> void { let x: i64 = -9223372036854775807 - 1; let y: i64 = -1; print_i64(x / y); }', "abort", ""),
    ("num_f_to_i_nan", 'fn main() -> void { let z: f64 = 0.0; let x: f64 = z / z; print_i64(x as i64); }', "abort", ""),
    ("num_i8_wrap_cast", 'fn main() -> void { let x: i64 = 130; let y: i8 = x as i8; print_i64(y as i64); print("\\n"); }', "abort", ""),
    ("num_u8_neg_cast", 'fn main() -> void { let x: i64 = -1; let y: u8 = x as u8; print_i64(y as i64); print("\\n"); }', "abort", ""),
]

PARSES = [
    ("parse_plus", 'fn main() -> void { match (parse_i64("+42")) { Result::Ok(v)=>{print_i64(v);}, Result::Err(e)=>{drop e; print_i64(-1);} } print("\\n"); }', "valid", "42\n"),
    ("parse_minus", 'fn main() -> void { match (parse_i64("-42")) { Result::Ok(v)=>{print_i64(v);}, Result::Err(e)=>{drop e; print_i64(-1);} } print("\\n"); }', "valid", "-42\n"),
    ("parse_empty", 'fn main() -> void { match (parse_i64("")) { Result::Ok(v)=>{print_i64(v);}, Result::Err(e)=>{drop e; print_i64(-1);} } print("\\n"); }', "valid", "-1\n"),
    ("parse_sign_only", 'fn main() -> void { match (parse_i64("-")) { Result::Ok(v)=>{print_i64(v);}, Result::Err(e)=>{drop e; print_i64(-1);} } print("\\n"); }', "valid", "-1\n"),
    ("parse_overflow", 'fn main() -> void { match (parse_i64("9223372036854775808")) { Result::Ok(v)=>{print_i64(v);}, Result::Err(e)=>{drop e; print_i64(-1);} } print("\\n"); }', "valid", "-1\n"),
    ("parse_ws", 'fn main() -> void { match (parse_i64(" 42")) { Result::Ok(v)=>{print_i64(v);}, Result::Err(e)=>{drop e; print_i64(-1);} } print("\\n"); }', "valid", "-1\n"),
    ("parse_max", 'fn main() -> void { match (parse_i64("9223372036854775807")) { Result::Ok(v)=>{print_i64(v);}, Result::Err(e)=>{drop e; print_i64(-1);} } print("\\n"); }', "valid", "9223372036854775807\n"),
    ("parse_min", 'fn main() -> void { match (parse_i64("-9223372036854775808")) { Result::Ok(v)=>{print_i64(v);}, Result::Err(e)=>{drop e; print_i64(-1);} } print("\\n"); }', "valid", "-9223372036854775808\n"),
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
