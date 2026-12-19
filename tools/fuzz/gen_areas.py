#!/usr/bin/env python3
"""Generate focused capability/edge-case programs with expected outcomes.

This is a curated merge of the second-round ``gen_areas.py`` and
``gen_areas2.py`` suites.  Each case is marked ``valid`` (with exact stdout),
``abort`` (exit 3), or ``reject`` (check must not succeed).
"""

from __future__ import annotations

from pathlib import Path

import harness


def main() -> int:
    parser = harness.make_parser("Generate capability/edge cases", limit=0)
    parser.add_argument("--suite", default="areas")
    args = harness.resolve_common(parser.parse_args(), "some-lang-areas")
    out = args.out / args.suite
    out.mkdir(parents=True, exist_ok=True)
    cases = []

    def add(name, pre, body, expect, stdout=""):
        source = f"import /fmt/raw as out;\n{pre}\nfn main() -> void {{\n{body}\n}}\n"
        path = out / (name + ".lang")
        path.write_text(source, encoding="utf-8")
        cases.append(
            {
                "file": harness.record_path(path, args.out),
                "name": name,
                "expect": expect,
                "stdout": stdout,
            }
        )
        return len(cases) >= args.limit if args.limit else False

    struct_s = "struct S { a: i64; b: i64; }"
    counter = "gen c(n: i64) -> i64 { let @i: i64 = 0; while (i < n) { yield i; i += 1; } }"
    vacancy = """enum P { F }
fn bump(vacant s: &mut i64, ok: bool) -> Result<void, P> { if (ok) { *s += 1; Result::Ok(()) } else { Result::Err(P::F) } }"""
    vacancy_forward = """enum P { F }
fn inner(vacant s: &mut i64, ok: bool) -> Result<void, P> { if (ok) { *s += 1; Result::Ok(()) } else { Result::Err(P::F) } }
fn outer(s: &mut i64, ok: bool) -> Result<void, P> { match (inner(vacant &mut *s, ok)) { Result::Ok(()) => { Result::Ok(()) }, Result::Err(e) => { *s = 0; Result::Err(e) } } }"""

    def all_cases():
        yield from [
            ("h_repair", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; a[1] = 9; out::write_i64(x); out::write_bytes(" "); out::write_i64(a[1]); out::write_bytes("\\n");', "valid", "2 9\n"),
            ("h_push_len", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; push(&mut a, 4); out::write_i64(len(&a[..]) as i64); out::write_bytes(" "); out::write_i64(x); out::write_bytes("\\n");', "valid", "4 2\n"),
            ("h_push_read_hole", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; push(&mut a, 4); out::write_i64(a[1]); out::write_bytes("\\n");', "reject", ""),
            ("h_remove_other_read", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let y = remove(&mut a, 0); out::write_i64(y); out::write_bytes(" "); out::write_i64(x); out::write_bytes("\\n");', "valid", "1 2\n"),
            ("h_remove_hole", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let y = remove(&mut a, 1); out::write_i64(y); out::write_bytes("\\n");', "reject", ""),
            ("h_cond_repair_true", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; if (true) { a[1] = 9; } out::write_i64(a[1]); out::write_bytes("\\n");', "valid", "9\n"),
            ("h_cond_repair_false", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; if (false) { a[1] = 9; } out::write_i64(a[1]); out::write_bytes("\\n");', "reject", ""),
            ("h_whole_len", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; out::write_i64(len(&a[..]) as i64); out::write_bytes("\\n");', "valid", "3\n"),
            ("h_whole_read", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let b = move a; out::write_i64(len(&b[..]) as i64); out::write_bytes("\\n");', "reject", ""),
            ("h_never_init", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let y = move a[0]; a[0] = 5; out::write_i64(y); out::write_bytes("\\n");', "valid", "1\n"),
            ("h_loop_repair", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let @i = 0; while (i < 1) { a[1] = 9; i += 1; } out::write_i64(a[1]); out::write_bytes("\\n");', "valid", "9\n"),
            ("h_len_then_repair", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; out::write_i64(len(&a[..]) as i64); out::write_bytes(" "); a[1] = 9; out::write_i64(a[1]); out::write_bytes("\\n");', "valid", "3 9\n"),
            ("h_push_read_repaired", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; a[1] = 9; push(&mut a, 4); out::write_i64(a[1]); out::write_bytes(" "); out::write_i64(len(&a[..]) as i64); out::write_bytes("\\n");', "valid", "9 4\n"),
            ("h_remove_shift_repair", "", '    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let y = remove(&mut a, 0); a[0] = 7; out::write_i64(a[0]); out::write_bytes(" "); out::write_i64(a[1]); out::write_bytes("\\n");', "valid", "7 3\n"),
            ("a_arr_struct_field_move", struct_s, '    let @xs: Array<S> = [S{a:1,b:2}, S{a:3,b:4}]; let x = move xs[0].a; xs[0].a = 9; out::write_i64(x); out::write_bytes(" "); out::write_i64(xs[0].a); out::write_bytes(" "); out::write_i64(xs[1].b); out::write_bytes("\\n");', "valid", "1 9 4\n"),
            ("a_arr_struct_read_other", struct_s, '    let @xs: Array<S> = [S{a:1,b:2}, S{a:3,b:4}]; let x = move xs[0].a; out::write_i64(xs[1].a); out::write_bytes("\\n");', "valid", "3\n"),
            ("a_arr_struct_hole_read", struct_s, '    let @xs: Array<S> = [S{a:1,b:2}, S{a:3,b:4}]; let x = move xs[0].a; out::write_i64(xs[0].a); out::write_bytes("\\n");', "reject", ""),
            ("a_inline_arr_struct", struct_s, '    let @xs: [S;2] = [S{a:1,b:2}, S{a:3,b:4}]; let x = move xs[0].a; xs[0].a = 9; out::write_i64(xs[0].a); out::write_bytes(" "); out::write_i64(x); out::write_bytes("\\n");', "valid", "9 1\n"),
            ("a_nested_inline_arr", "", '    let @a: [[i64;2];2] = [[1,2],[3,4]]; let x = move a[0][1]; a[0][1] = 9; out::write_i64(x); out::write_bytes(" "); out::write_i64(a[0][1]); out::write_bytes(" "); out::write_i64(a[1][0]); out::write_bytes("\\n");', "valid", "2 9 3\n"),
            ("a_nested_owned_arr", "", '    let @a: Array<Array<i64>> = [[1,2],[3,4]]; let x = move a[0][1]; a[0][1] = 9; out::write_i64(x); out::write_bytes(" "); out::write_i64(a[0][1]); out::write_bytes("\\n");', "valid", "2 9\n"),
            ("a_arr_box_move_payload", "", '    let @a: Array<Box<i64>> = [boxed(1), boxed(2)]; let x = move *a[0]; out::write_i64(x); out::write_bytes(" "); out::write_i64(*a[1]); out::write_bytes("\\n");', "valid", "1 2\n"),
            ("m_empty_rows", "", '    let @m = matrix_from_values::<i64>(0, 3, []); let v = matrix_rows(&mut m); out::write_i64(row_count(&v) as i64); out::write_bytes(" "); out::write_i64(column_count(&v) as i64); out::write_bytes("\\n");', "valid", "0 3\n"),
            ("m_empty_cols", "", '    let @m = matrix_from_values::<i64>(3, 0, []); let v = matrix_rows(&mut m); out::write_i64(row_count(&v) as i64); out::write_bytes(" "); out::write_i64(column_count(&v) as i64); out::write_bytes("\\n");', "valid", "3 0\n"),
            ("m_one", "", '    let @m = matrix_from_values(1, 1, [7]); let @v = matrix_rows(&mut m); let c = element_mut(&mut v, 0, 0); out::write_i64(*c); out::write_bytes("\\n");', "valid", "7\n"),
            ("m_layout_oob", "", '    let @m = matrix_from_values(2, 2, [1,2,3,4]); let @v = matrix_rows(&mut m); match (try_row_layout(move v, RowLayout { first: 0, count: 5, step: 1 })) { Result::Ok(@c) => { drop c; out::write_i64(1); }, Result::Err((o, e)) => { drop e; drop o; out::write_i64(0); } } out::write_bytes("\\n");', "valid", "0\n"),
            ("m_layout_step0", "", '    let @m = matrix_from_values(2, 2, [1,2,3,4]); let @v = matrix_rows(&mut m); match (try_row_layout(move v, RowLayout { first: 0, count: 0, step: 0 })) { Result::Ok(@c) => { drop c; out::write_i64(1); }, Result::Err((o, e)) => { drop e; drop o; out::write_i64(0); } } out::write_bytes("\\n");', "valid", "0\n"),
            ("m_layout_empty_incomplete_coverage", "", '    let @m = matrix_from_values(2, 2, [1,2,3,4]); let @v = matrix_rows(&mut m); match (try_row_layout(move v, RowLayout { first: 99, count: 0, step: 1 })) { Result::Ok(@c) => { out::write_i64(row_count(&c) as i64); drop c; }, Result::Err((o, e)) => { drop e; drop o; out::write_i64(-1); } } out::write_bytes("\\n");', "valid", "-1\n"),
            ("m_recombine_reverse", "", '    let @m = matrix_from_values(3, 2, [1,2,3,4,5,6]); let @v = matrix_rows(&mut m); let (@a, @b) = split_rows(move v, 1); let @c = recombine_rows(move b, move a); out::write_i64(row_count(&c) as i64); out::write_bytes("\\n");', "valid", "3\n"),
            ("m_oob_abort", "", '    let @m = matrix_from_values(2, 2, [1,2,3,4]); let @v = matrix_rows(&mut m); let c = element_mut(&mut v, 5, 0); out::write_i64(*c);', "abort", ""),
            ("g_two_frames", counter, '    let @a = c(2); let @b = c(3); match (next(&mut a)) { Option::Some(x) => { out::write_i64(x); }, Option::None => { out::write_i64(-1); } } match (next(&mut b)) { Option::Some(x) => { out::write_i64(x); }, Option::None => { out::write_i64(-1); } } match (next(&mut a)) { Option::Some(x) => { out::write_i64(x); }, Option::None => { out::write_i64(-1); } } out::write_bytes("\\n");', "valid", "001\n"),
            ("g_array_frames", counter, r"    let @g: Array<Option<i64>> = [c(1), c(2)];", "reject", ""),
            ("g_break_continue", counter, '    let @g = c(5); for (v in &mut g) { if (v == 1) { continue; } if (v == 3) { break; } out::write_i64(v); } out::write_bytes("\\n");', "valid", "02\n"),
            ("g_early_return", "gen c(n: i64) -> i64 { let @i: i64 = 0; while (i < n) { if (i == 2) { return; } yield i; i += 1; } }", '    let @g = c(5); for (v in &mut g) { out::write_i64(v); } match (next(&mut g)) { Option::Some(v) => { out::write_i64(v); }, Option::None => { out::write_i64(-1); } } out::write_bytes("\\n");', "valid", "01-1\n"),
            ("g_array_two", counter, '    let @g0 = c(2); let @g1 = c(2); for (v in &mut g0) { out::write_i64(v); } for (v in &mut g1) { out::write_i64(v); } out::write_bytes("\\n");', "valid", "0101\n"),
            ("s_block_index", "", '    let s: &[u8] = { "abc" }; out::write_i64(s[0] as i64); out::write_bytes("\\n");', "valid", "97\n"),
            ("s_if_index", "", '    let s: &[u8] = if (true) { "abc" } else { "xyz" }; out::write_i64(s[1] as i64); out::write_bytes("\\n");', "valid", "98\n"),
            ("s_match_index", "", '    let s: &[u8] = match (true) { true => "abc", false => "xyz", }; out::write_i64(s[2] as i64); out::write_bytes("\\n");', "valid", "99\n"),
            ("s_block_len", "", '    let s: &[u8] = { "abc" }; out::write_i64(len(&s[..]) as i64); out::write_bytes("\\n");', "valid", "3\n"),
            ("s_block_print", "", '    let s: &[u8] = { "abc" }; out::write_bytes(s); out::write_bytes("\\n");', "valid", "abc\n"),
            ("s_block_for", "", '    let s: &[u8] = { "abc" }; for (b in s) { out::write_i64(*b as i64); } out::write_bytes("\\n");', "valid", "979899\n"),
            ("v_ok", vacancy, '    let @v: i64 = 10; match (bump(vacant &mut v, true)) { Result::Ok(()) => { out::write_i64(v); }, Result::Err(e) => { drop e; out::write_i64(-1); } } out::write_bytes("\\n");', "valid", "11\n"),
            ("v_err_repair", vacancy, '    let @v: i64 = 10; match (bump(vacant &mut v, false)) { Result::Ok(()) => { out::write_i64(v); }, Result::Err(e) => { v = 0; drop e; out::write_i64(v); } } out::write_bytes("\\n");', "valid", "0\n"),
            ("v_err_no_repair_use", vacancy, '    let @v: i64 = 10; match (bump(vacant &mut v, false)) { Result::Ok(()) => { out::write_i64(v); }, Result::Err(e) => { drop e; out::write_i64(v); } } out::write_bytes("\\n");', "valid", "10\n"),
            ("v_forward_repair", vacancy_forward, '    let @v: i64 = 5; match (outer(&mut v, false)) { Result::Ok(()) => { out::write_i64(v); }, Result::Err(e) => { drop e; out::write_i64(v); } } out::write_bytes("\\n");', "valid", "0\n"),
        ]

    for name, pre, body, expect, stdout in all_cases():
        if args.limit and len(cases) >= args.limit:
            break
        add(name, pre, body, expect, stdout)

    manifest = args.out / (args.suite + "_manifest.json")
    harness.write_json(manifest, {"suite": args.suite, "count": len(cases), "cases": cases})
    print("generated %d area cases in %s" % (len(cases), out))
    print("manifest: %s" % manifest)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
