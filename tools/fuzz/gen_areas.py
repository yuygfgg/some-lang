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
        source = (pre + "\n" if pre else "") + "fn main() -> void {\n" + body + "\n}\n"
        source = source.replace('\\"', '"')
        source = source.replace('\\\\n', '\\n')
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
            ("h_repair", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; a[1] = 9; print_i64(x); print(\" \"); print_i64(a[1]); print(\"\\n\");", "valid", "2 9\n"),
            ("h_push_len", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; push(&mut a, 4); print_i64(len(&a[..]) as i64); print(\" \"); print_i64(x); print(\"\\n\");", "valid", "4 2\n"),
            ("h_push_read_hole", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; push(&mut a, 4); print_i64(a[1]); print(\"\\n\");", "reject", ""),
            ("h_remove_other_read", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let y = remove(&mut a, 0); print_i64(y); print(\" \"); print_i64(x); print(\"\\n\");", "valid", "1 2\n"),
            ("h_remove_hole", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let y = remove(&mut a, 1); print_i64(y); print(\"\\n\");", "reject", ""),
            ("h_cond_repair_true", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; if (true) { a[1] = 9; } print_i64(a[1]); print(\"\\n\");", "valid", "9\n"),
            ("h_cond_repair_false", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; if (false) { a[1] = 9; } print_i64(a[1]); print(\"\\n\");", "reject", ""),
            ("h_whole_len", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; print_i64(len(&a[..]) as i64); print(\"\\n\");", "valid", "3\n"),
            ("h_whole_read", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let b = move a; print_i64(len(&b[..]) as i64); print(\"\\n\");", "reject", ""),
            ("h_never_init", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let y = move a[0]; a[0] = 5; print_i64(y); print(\"\\n\");", "valid", "1\n"),
            ("h_loop_repair", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let @i = 0; while (i < 1) { a[1] = 9; i += 1; } print_i64(a[1]); print(\"\\n\");", "valid", "9\n"),
            ("h_len_then_repair", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; print_i64(len(&a[..]) as i64); print(\" \"); a[1] = 9; print_i64(a[1]); print(\"\\n\");", "valid", "3 9\n"),
            ("h_push_read_repaired", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; a[1] = 9; push(&mut a, 4); print_i64(a[1]); print(\" \"); print_i64(len(&a[..]) as i64); print(\"\\n\");", "valid", "9 4\n"),
            ("h_remove_shift_repair", "", r"    let @a: Array<i64> = [1,2,3]; let x = move a[1]; let y = remove(&mut a, 0); a[0] = 7; print_i64(a[0]); print(\" \"); print_i64(a[1]); print(\"\\n\");", "valid", "7 3\n"),
            ("a_arr_struct_field_move", struct_s, r"    let @xs: Array<S> = [S{a:1,b:2}, S{a:3,b:4}]; let x = move xs[0].a; xs[0].a = 9; print_i64(x); print(\" \"); print_i64(xs[0].a); print(\" \"); print_i64(xs[1].b); print(\"\\n\");", "valid", "1 9 4\n"),
            ("a_arr_struct_read_other", struct_s, r"    let @xs: Array<S> = [S{a:1,b:2}, S{a:3,b:4}]; let x = move xs[0].a; print_i64(xs[1].a); print(\"\\n\");", "valid", "3\n"),
            ("a_arr_struct_hole_read", struct_s, r"    let @xs: Array<S> = [S{a:1,b:2}, S{a:3,b:4}]; let x = move xs[0].a; print_i64(xs[0].a); print(\"\\n\");", "reject", ""),
            ("a_inline_arr_struct", struct_s, r"    let @xs: [S;2] = [S{a:1,b:2}, S{a:3,b:4}]; let x = move xs[0].a; xs[0].a = 9; print_i64(xs[0].a); print(\" \"); print_i64(x); print(\"\\n\");", "valid", "9 1\n"),
            ("a_nested_inline_arr", "", r"    let @a: [[i64;2];2] = [[1,2],[3,4]]; let x = move a[0][1]; a[0][1] = 9; print_i64(x); print(\" \"); print_i64(a[0][1]); print(\" \"); print_i64(a[1][0]); print(\"\\n\");", "valid", "2 9 3\n"),
            ("a_nested_owned_arr", "", r"    let @a: Array<Array<i64>> = [[1,2],[3,4]]; let x = move a[0][1]; a[0][1] = 9; print_i64(x); print(\" \"); print_i64(a[0][1]); print(\"\\n\");", "valid", "2 9\n"),
            ("a_arr_box_move_payload", "", r"    let @a: Array<Box<i64>> = [boxed(1), boxed(2)]; let x = move *a[0]; print_i64(x); print(\" \"); print_i64(*a[1]); print(\"\\n\");", "valid", "1 2\n"),
            ("m_empty_rows", "", r"    let @m = matrix_from_values::<i64>(0, 3, []); let v = matrix_rows(&mut m); print_i64(row_count(&v) as i64); print(\" \"); print_i64(column_count(&v) as i64); print(\"\\n\");", "valid", "0 3\n"),
            ("m_empty_cols", "", r"    let @m = matrix_from_values::<i64>(3, 0, []); let v = matrix_rows(&mut m); print_i64(row_count(&v) as i64); print(\" \"); print_i64(column_count(&v) as i64); print(\"\\n\");", "valid", "3 0\n"),
            ("m_one", "", r"    let @m = matrix_from_values(1, 1, [7]); let @v = matrix_rows(&mut m); let c = element_mut(&mut v, 0, 0); print_i64(*c); print(\"\\n\");", "valid", "7\n"),
            ("m_layout_oob", "", r"    let @m = matrix_from_values(2, 2, [1,2,3,4]); let @v = matrix_rows(&mut m); match (try_row_layout(move v, RowLayout { first: 0, count: 5, step: 1 })) { Result::Ok(@c) => { drop c; print_i64(1); }, Result::Err((o, e)) => { drop e; drop o; print_i64(0); } } print(\"\\n\");", "valid", "0\n"),
            ("m_layout_step0", "", r"    let @m = matrix_from_values(2, 2, [1,2,3,4]); let @v = matrix_rows(&mut m); match (try_row_layout(move v, RowLayout { first: 0, count: 0, step: 0 })) { Result::Ok(@c) => { drop c; print_i64(1); }, Result::Err((o, e)) => { drop e; drop o; print_i64(0); } } print(\"\\n\");", "valid", "0\n"),
            ("m_layout_empty_incomplete_coverage", "", r"    let @m = matrix_from_values(2, 2, [1,2,3,4]); let @v = matrix_rows(&mut m); match (try_row_layout(move v, RowLayout { first: 99, count: 0, step: 1 })) { Result::Ok(@c) => { print_i64(row_count(&c) as i64); drop c; }, Result::Err((o, e)) => { drop e; drop o; print_i64(-1); } } print(\"\\n\");", "valid", "-1\n"),
            ("m_recombine_reverse", "", r"    let @m = matrix_from_values(3, 2, [1,2,3,4,5,6]); let @v = matrix_rows(&mut m); let (@a, @b) = split_rows(move v, 1); let @c = recombine_rows(move b, move a); print_i64(row_count(&c) as i64); print(\"\\n\");", "valid", "3\n"),
            ("m_oob_abort", "", r"    let @m = matrix_from_values(2, 2, [1,2,3,4]); let @v = matrix_rows(&mut m); let c = element_mut(&mut v, 5, 0); print_i64(*c);", "abort", ""),
            ("g_two_frames", counter, r"    let @a = c(2); let @b = c(3); match (resume(&mut a)) { Option::Some(x) => { print_i64(x); }, Option::None => { print_i64(-1); } } match (resume(&mut b)) { Option::Some(x) => { print_i64(x); }, Option::None => { print_i64(-1); } } match (resume(&mut a)) { Option::Some(x) => { print_i64(x); }, Option::None => { print_i64(-1); } } print(\"\\n\");", "valid", "001\n"),
            ("g_array_frames", counter, r"    let @g: Array<Option<i64>> = [c(1), c(2)];", "reject", ""),
            ("g_break_continue", counter, r"    let @g = c(5); for (v in &mut g) { if (v == 1) { continue; } if (v == 3) { break; } print_i64(v); } print(\"\\n\");", "valid", "02\n"),
            ("g_early_return", "gen c(n: i64) -> i64 { let @i: i64 = 0; while (i < n) { if (i == 2) { return; } yield i; i += 1; } }", r"    let @g = c(5); for (v in &mut g) { print_i64(v); } match (resume(&mut g)) { Option::Some(v) => { print_i64(v); }, Option::None => { print_i64(-1); } } print(\"\\n\");", "valid", "01-1\n"),
            ("g_array_two", counter, r"    let @g0 = c(2); let @g1 = c(2); for (v in &mut g0) { print_i64(v); } for (v in &mut g1) { print_i64(v); } print(\"\\n\");", "valid", "0101\n"),
            ("s_block_index", "", r"    let s: &[u8] = { \"abc\" }; print_i64(s[0] as i64); print(\"\\n\");", "valid", "97\n"),
            ("s_if_index", "", r"    let s: &[u8] = if (true) { \"abc\" } else { \"xyz\" }; print_i64(s[1] as i64); print(\"\\n\");", "valid", "98\n"),
            ("s_match_index", "", r"    let s: &[u8] = match (true) { true => \"abc\", false => \"xyz\", }; print_i64(s[2] as i64); print(\"\\n\");", "valid", "99\n"),
            ("s_block_len", "", r"    let s: &[u8] = { \"abc\" }; print_i64(len(&s[..]) as i64); print(\"\\n\");", "valid", "3\n"),
            ("s_block_print", "", r"    let s: &[u8] = { \"abc\" }; print(s); print(\"\\n\");", "valid", "abc\n"),
            ("s_block_for", "", r"    let s: &[u8] = { \"abc\" }; for (b in s) { print_i64(*b as i64); } print(\"\\n\");", "valid", "979899\n"),
            ("v_ok", vacancy, r"    let @v: i64 = 10; match (bump(vacant &mut v, true)) { Result::Ok(()) => { print_i64(v); }, Result::Err(e) => { drop e; print_i64(-1); } } print(\"\\n\");", "valid", "11\n"),
            ("v_err_repair", vacancy, r"    let @v: i64 = 10; match (bump(vacant &mut v, false)) { Result::Ok(()) => { print_i64(v); }, Result::Err(e) => { v = 0; drop e; print_i64(v); } } print(\"\\n\");", "valid", "0\n"),
            ("v_err_no_repair_use", vacancy, r"    let @v: i64 = 10; match (bump(vacant &mut v, false)) { Result::Ok(()) => { print_i64(v); }, Result::Err(e) => { drop e; print_i64(v); } } print(\"\\n\");", "valid", "10\n"),
            ("v_forward_repair", vacancy_forward, r"    let @v: i64 = 5; match (outer(&mut v, false)) { Result::Ok(()) => { print_i64(v); }, Result::Err(e) => { drop e; print_i64(v); } } print(\"\\n\");", "valid", "0\n"),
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
