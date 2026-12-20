//! Regression coverage for the confirmed analysis soundness and precision
//! fixes. Critical cases must be rejected by `check`; precision cases must be
//! accepted (and executable).

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, checked as accepts, compile};
use some_lang::analysis::partitions::{ObservationLabel, PartitionKey};
use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{DiagnosticCode, ResourceLimitCode};
use some_lang::driver::{analyze_main, check_main};
use some_lang::ids::VariantId;

#[test]
fn generic_box_arguments_preserve_payload_loans() {
    let source = r#"
import /fmt/raw as out;
fn relay<T>(value: T) -> T { move value }
fn main() -> void {
    let @n: i64 = 42;
    let owner = relay(boxed(boxed(&n)));
    let inner = unbox(move owner);
    let r = unbox(move inner);
    out::write_i64(*r);
}
"#;
    accepts("boxed_loan.lang", source);
    let conflict = source.replace("let inner =", "n = 1; let inner =");
    rejects("boxed_loan_conflict.lang", &conflict);
}

#[test]
fn drop_through_exclusive_reference_vacates_referent() {
    let source = r#"
import /fmt/raw as out;
fn f(r: &mut i64) -> void { drop *r; }
fn main() -> void { let @x: i64 = 1; f(&mut x); out::write_i64(x); }
"#;
    rejects("drop_deref.lang", source);

    let aggregate = r#"
import /fmt/raw as out;
struct S { a: Box<i64>; }
fn f(s: &mut S) -> void { drop *s; }
fn main() -> void {
    let @s = S { a: boxed(1) };
    f(&mut s);
    out::write_i64(*s.a);
    drop s;
}
"#;
    rejects("drop_deref_aggregate.lang", aggregate);
}

#[test]
fn dynamic_drop_records_family_hole_across_calls_and_push() {
    let local = r#"
import /fmt/raw as out;
fn f(i: usize) -> void {
    let @a: Array<i64> = [10, 20, 30];
    drop a[i];
    out::write_i64(a[i]);
    drop a;
}
fn main() -> void { f(0); }
"#;
    rejects("dynamic_drop.lang", local);

    let cross_call = r#"
import /fmt/raw as out;
fn punch(a: &mut Array<i64>, i: usize) -> void { drop a[i]; }
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    punch(&mut a, 0);
    out::write_i64(a[0]);
    drop a;
}
"#;
    rejects("dynamic_drop_call.lang", cross_call);

    let cross_slice = r#"
import /fmt/raw as out;
fn f(a: &mut [i64], i: usize) -> void { drop a[i]; }
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    f(&mut a[..], 0);
    out::write_i64(a[0]);
    drop a;
}
"#;
    rejects("dynamic_drop_slice.lang", cross_slice);

    let pushed = r#"
import /fmt/raw as out;
fn f(i: usize) -> void {
    let @a: Array<i64> = [10, 20, 30];
    drop a[i];
    push(&mut a, 40);
    out::write_i64(a[i]);
    drop a;
}
fn main() -> void { f(0); }
"#;
    rejects("dynamic_drop_push.lang", pushed);
}

#[test]
fn loop_guard_does_not_readmit_dropped_field() {
    let source = r#"
import /fmt/raw as out;
struct R { a: Box<i64>; b: Box<i64>; }
fn go(n: i64) -> void {
    let @r = R { a: boxed(1), b: boxed(2) };
    drop r.a;
    let @i: i64 = 0;
    while (i < n) {
        if (i == 0) { let a = move r.a; drop a; }
        i += 1;
    }
    drop r;
    out::write_i64(0);
}
fn main() -> void { go(1); }
"#;
    rejects("loop_guarded_drop.lang", source);
}

#[test]
fn aggregate_element_holes_survive_push_and_remove() {
    let push = r#"
import /fmt/raw as out;
fn main() -> void {
    let @a: Array<[i64;2]> = [[1,2],[3,4]];
    let h = move a[1];
    push(&mut a, [7,8]);
    out::write_i64(a[1][0]);
    drop h;
    drop a;
}
"#;
    rejects("push_hole.lang", push);

    let remove = r#"
import /fmt/raw as out;
fn main() -> void {
    let @a: Array<[i64;2]> = [[1,2],[3,4],[5,6]];
    let h = move a[1];
    let w = remove(&mut a, 2);
    out::write_i64(a[1][0]);
    drop w;
    drop h;
    drop a;
}
"#;
    rejects("remove_hole.lang", remove);

    let nested = r#"
import /fmt/raw as out;
fn main() -> void {
    let @a: Array<Array<i64>> = [[1,2],[3,4]];
    let h = move a[1];
    push(&mut a, [7,8]);
    out::write_i64(a[1][0]);
    drop h;
    drop a;
}
"#;
    rejects("nested_push_hole.lang", nested);
}

#[test]
fn call_boolean_assumption_is_invalidated_by_a_write() {
    let source = r#"
fn f(@b: bool) -> void {
    b = false;
    let @x: i64 = 1;
    let y: i64 = move x;
    if (b) { x = 2; }
    let z: i64 = x;
}
fn main() -> void { f(true); }
"#;
    rejects("assume_overwrite.lang", source);

    let nonterminating = r#"
fn f(@b: bool) -> void {
    let @x: i64 = 1;
    let y: i64 = move x;
    b = false;
    while (b) { }
    let z: i64 = x;
}
fn main() -> void { f(true); }
"#;
    rejects("assume_nontermination.lang", nonterminating);
}

#[test]
fn mutable_borrow_poisons_boolean_constant() {
    let source = r#"
fn set_false(p: &mut bool) -> void { *p = false; }
fn main() -> void {
    let @b: bool = true;
    set_false(&mut b);
    let @x: i64 = 1;
    let y: i64 = move x;
    if (b) { x = 2; }
    let z: i64 = x;
}
"#;
    rejects("alias_const.lang", source);
}

#[test]
fn store_chain_reaches_a_true_entry_assumption() {
    let source = r#"
fn f(@b: bool) -> void {
    let c: bool = b;
    let @x: i64 = 1;
    let y: i64 = move x;
    if (c) { x = 2; }
    let z: i64 = x;
}
fn main() -> void { f(true); }
"#;
    accepts("store_chain.lang", source);
}

#[test]
fn split_half_element_copy_does_not_retain_the_half_loan() {
    let direct = r#"
import /fmt/raw as out;
fn main() -> void {
    let @a: Array<u8> = [65, 66];
    let (l, r) = split_at(&mut a[..], 1);
    out::write_i64(l[0] as i64);
    drop l;
    drop r;
    drop a;
}
"#;
    accepts("split_copy.lang", direct);

    let copied = r#"
import /fmt/raw as out;
fn main() -> void {
    let @a: Array<u8> = [65, 66];
    let (l, r) = split_at(&mut a[..], 1);
    let x: u8 = l[0];
    drop l;
    drop r;
    drop a;
    out::write_i64(x as i64);
}
"#;
    accepts("split_copy_scalar.lang", copied);

    let recombined = r#"
import /fmt/raw as out;
fn main() -> void {
    let @a: Array<u8> = [65, 66];
    let (l, r) = split_at(&mut a[..], 1);
    let x: u8 = l[0];
    let joined = recombine_slices(move l, move r);
    match (move joined) {
        Result::Ok(@j) => { out::write_i64(j[0] as i64); },
        Result::Err(_e) => { },
    }
    out::write_i64(x as i64);
}
"#;
    accepts("split_recombine.lang", recombined);
}

#[test]
fn copying_a_shared_reference_out_of_a_dereference_keeps_its_loan() {
    let nested = r#"
import /fmt/raw as out;
fn main() -> void {
    let x: i64 = 7;
    let r = &x;
    let rr = &r;
    let z = *rr;
    out::write_i64(*z);
}
"#;
    accepts("reference_out_of_deref.lang", nested);

    let call = r#"
import /fmt/raw as out;
fn dup(rr: & &i64) -> &i64 { *rr }
fn main() -> void {
    let x: i64 = 7;
    let r = &x;
    let z = dup(&r);
    out::write_i64(*z);
}
"#;
    accepts("reference_out_of_deref_call.lang", call);
}

#[test]
fn inline_array_expansion_hits_a_structured_resource_limit() {
    let source = r#"
fn f(a: [u8; 100000]) -> void { drop a; }
fn main() -> void { }
"#;
    let program = compile("large_inline_array.lang", source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("a huge inline array must stop at the preparation budget");
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
        )),
        "expected a preparation resource limit, got {diagnostics:?}"
    );
}

#[test]
fn partition_entries_are_bounded_per_state_not_per_program() {
    let source = r#"
fn main() -> void {
    let @x: i64 = 1;
    let y: i64 = x;
    drop y;
}
"#;
    let program = compile("per_state_entries.lang", source);
    let limits = AnalysisLimits::new(1_000_000, 1, 1_000_000);
    check_main(program, &limits).expect("one-entry states must fit a one-entry per-state budget");
}

#[test]
fn safe_nontermination_reports_may_abort() {
    let source = "fn spin() -> void { while (true) { } }\nfn main() -> void { spin(); }\n";
    let program = compile("spin.lang", source);
    let report = analyze_main(&program, &AnalysisLimits::default())
        .expect("safe nontermination must not be a capability failure");
    assert!(!report.analysis.bad, "safe nontermination must not be Bad");
    assert!(
        report.analysis.may_abort,
        "safe nontermination must report may-abort"
    );
}

#[test]
fn loop_status_distinguishes_bounded_and_overflowing_counters() {
    for (body, may_abort) in [
        ("let @i = 0; while (i < 5) { i += 1; }", false),
        ("for (i in 0..3) { let seen = i; }", false),
        ("let @i: i8 = 126; while (i < 127) { i += 2; }", true),
        (
            "let @i: u64 = 18446744073709551613; while (i < 18446744073709551615) { i += 1; }",
            false,
        ),
        (
            "let @i: i64 = -9223372036854775807; while (i > -9223372036854775808) { i -= 1; }",
            false,
        ),
        ("let @i: u8 = 1; while (i > 0) { i -= 2; }", true),
        ("let @i: i8 = 0; while (i < 2) { i = 127; i += 1; }", true),
        ("let @i: i8 = 126; while (i <= 127) { i += 1; }", true),
    ] {
        let program = compile("counter.lang", &format!("fn main() -> void {{ {body} }}"));
        let report = analyze_main(&program, &AnalysisLimits::default()).unwrap();
        assert_eq!(report.analysis.may_abort, may_abort, "{body}");
    }
    for (guard, step, may_abort) in [
        ("i < n", "i += 1", false),
        ("n < i", "i -= 1", false),
        ("i < n", "i += 2", true),
    ] {
        let source = format!(
            "fn step(@i: i64, n: i64) -> void {{ while ({guard}) {{ {step}; }} }}
            fn main() -> void {{ step(0, 3); }}"
        );
        let report = analyze_main(
            &compile("counter_param.lang", &source),
            &AnalysisLimits::default(),
        )
        .unwrap();
        assert_eq!(report.analysis.may_abort, may_abort, "{source}");
    }
}

#[test]
fn partition_key_contains_handles_unsorted_positional_keys() {
    let one = ObservationLabel::Tag(VariantId::from_u32(1));
    let two = ObservationLabel::Tag(VariantId::from_u32(2));
    let three = ObservationLabel::Tag(VariantId::from_u32(3));
    let key = PartitionKey::positional(vec![two, one]);
    assert!(key.contains(one));
    assert!(key.contains(two));
    assert!(!key.contains(three));
}

#[test]
fn bounded_subslice_can_exclude_an_existing_hole() {
    let source = r#"
import /fmt/raw as out;
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    let hole = move a[0];
    let s = &a[1..2];
    out::write_i64(s[0]);
    drop s;
    drop hole;
    drop a;
}
"#;
    accepts("bounded_subslice.lang", source);
}

#[test]
fn shared_views_of_partial_inline_arrays_require_only_the_selected_elements() {
    let source = r#"
fn first(xs: &[i64]) -> i64 { xs[0] }
fn main() -> void {
    let @a: [i64; 3] = [10, 20, 30];
    let old = move a[0];
    let view = &a[1..3];
    if (view[0] != 20 || first(view) != 20) { abort(); }
}
"#;
    program::run("inline_subslice.lang", source);
    program::run("inline_suffix.lang", &source.replace("1..3", "1.."));
    rejects("inline_includes_hole.lang", &source.replace("1..3", "0..3"));
    rejects(
        "inline_at_hole.lang",
        &source.replace("move a[0]", "move a[1]"),
    );
    rejects(
        "inline_whole.lang",
        &source.replace(
            "let view = &a[1..3];",
            "let x = move a; let view = &x[1..3];",
        ),
    );
    let unknown = source
        .replace("fn main()", "fn check(i: usize)")
        .replace("move a[0]", "move a[i]");
    rejects(
        "inline_unknown_hole.lang",
        &format!("{unknown} fn main() -> void {{ check(1); }}"),
    );
    let conditional = source
        .replace("fn main()", "fn check(flag: bool)")
        .replace("let old = move a[0];", "if (flag) { drop a[1]; }");
    rejects(
        "inline_conditional_hole.lang",
        &format!("{conditional} fn main() -> void {{ check(true); }}"),
    );
}

#[test]
fn an_exclusive_call_requires_restoration_of_nested_fields() {
    for action in ["drop (*s)[0].x;", "let old = move (*s)[0].x;"] {
        let source = format!(
            "struct Pair {{ x: i64; y: i64; }}
             fn take(s: &mut [Pair; 2]) -> void {{ {action} }}
             fn main() -> void {{
                 let @a: [Pair; 2] = [Pair {{ x: 10, y: 20 }}, Pair {{ x: 30, y: 40 }}];
                 take(&mut a);
                 if (a[0].y != 20 || a[1].x != 30) {{ abort(); }}
             }}"
        );
        rejects(
            "nested_element_vacant.lang",
            &source.replace("a[0].y", "a[0].x"),
        );
        let restored = source.replace(action, &format!("{action} (*s)[0].x = 20;"));
        program::run(
            "nested_element_restored.lang",
            &restored.replace("a[0].y", "a[0].x"),
        );
    }
}

#[test]
fn dynamic_member_repair_requires_the_same_index_and_field() {
    let source = r#"
struct Pair { x: i64; y: i64; }
fn take(s: &mut [Pair; 2], i: usize) -> void {
    drop (*s)[i].x;
    (*s)[i].x = 55;
}
fn main() -> void {
    let @a: [Pair; 2] = [Pair { x: 10, y: 20 }, Pair { x: 30, y: 40 }];
    take(&mut a, 0);
    if (a[0].x != 55) { abort(); }
}
"#;
    program::run("same_member_field.lang", source);
    for other in ["(*s)[i].y", "(*s)[1].x"] {
        rejects(
            "different_member_field.lang",
            &source.replace("(*s)[i].x = 55", &format!("{other} = 55")),
        );
    }
}

#[test]
fn nested_array_holes_follow_the_outer_slice_offset() {
    let source = r#"
struct Pair { x: i64; y: i64; }
fn drop_field(rows: &mut [[Pair; 2]], i: usize) -> void { drop rows[0][i].x; }
fn main() -> void {
    let @rows: [[Pair; 2]; 2] = [
        [Pair { x: 1, y: 2 }, Pair { x: 3, y: 4 }],
        [Pair { x: 5, y: 6 }, Pair { x: 7, y: 8 }]
    ];
    drop_field(&mut rows[1..], 0);
    if (rows[0][0].x != 1) { abort(); }
}
"#;
    program::run("nested_prefix.lang", source);
    rejects(
        "nested_suffix_hole.lang",
        &source.replace("rows[0][0].x", "rows[1][0].x"),
    );
}

#[test]
fn dynamic_index_respects_partial_record_fields() {
    for ty in ["Array<Pair>", "[Pair; 2]"] {
        let source = format!(
            "struct Pair {{ x: i64; y: i64; }}
             fn inspect(i: usize, flag: bool) -> void {{
                 let @a: {ty} = [Pair {{ x: 10, y: 20 }}, Pair {{ x: 30, y: 40 }}];
                 if (flag) {{ drop a[0].x; }}
                 if (a[i].y != 20) {{ abort(); }}
             }}
             fn main() -> void {{ inspect(0, true); }}"
        );
        program::run("dynamic_sibling.lang", &source);
        rejects("dynamic_field.lang", &source.replace("a[i].y", "a[i].x"));
    }
}
