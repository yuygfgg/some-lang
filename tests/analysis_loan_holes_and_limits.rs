//! Regression coverage for the confirmed analysis soundness and precision
//! fixes. Critical cases must be rejected by `check`; precision cases must be
//! accepted (and executable).

use some_lang::analysis::partitions::{ObservationLabel, PartitionKey};
use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode, ResourceLimitCode};
use some_lang::driver::{analyze_main, check_main, compile_source, CompiledProgram};
use some_lang::ids::VariantId;

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn accepts(name: &str, source: &str) {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
}

fn rejects(name: &str, source: &str) -> Vec<Diagnostic> {
    let program = compile(name, source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected `{name}` to fail with C001, got {diagnostics:?}"
    );
    diagnostics
}

#[test]
fn generic_box_arguments_preserve_payload_loans() {
    let source = r#"
fn relay<T>(value: T) -> T { move value }
fn main() -> void {
    let @n: i64 = 42;
    let owner = relay(boxed(boxed(&n)));
    let inner = unbox(move owner);
    let r = unbox(move inner);
    print_i64(*r);
}
"#;
    accepts("boxed_loan.lang", source);
    let conflict = source.replace("let inner =", "n = 1; let inner =");
    rejects("boxed_loan_conflict.lang", &conflict);
}

#[test]
fn k2_drop_through_exclusive_reference_vacates_referent() {
    let source = r#"
fn f(r: &mut i64) -> void { drop *r; }
fn main() -> void { let @x: i64 = 1; f(&mut x); print_i64(x); }
"#;
    rejects("k2_drop_deref.lang", source);

    let aggregate = r#"
struct S { a: Box<i64>; }
fn f(s: &mut S) -> void { drop *s; }
fn main() -> void {
    let @s = S { a: boxed(1) };
    f(&mut s);
    print_i64(*s.a);
    drop s;
}
"#;
    rejects("k2_drop_deref_aggregate.lang", aggregate);
}

#[test]
fn k3_dynamic_drop_records_family_hole_across_calls_and_push() {
    let local = r#"
fn f(i: usize) -> void {
    let @a: Array<i64> = [10, 20, 30];
    drop a[i];
    print_i64(a[i]);
    drop a;
}
fn main() -> void { f(0); }
"#;
    rejects("k3_dynamic_drop.lang", local);

    let cross_call = r#"
fn punch(a: &mut Array<i64>, i: usize) -> void { drop a[i]; }
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    punch(&mut a, 0);
    print_i64(a[0]);
    drop a;
}
"#;
    rejects("k3_dynamic_drop_call.lang", cross_call);

    let cross_slice = r#"
fn f(a: &mut [i64], i: usize) -> void { drop a[i]; }
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    f(&mut a[..], 0);
    print_i64(a[0]);
    drop a;
}
"#;
    rejects("k3_dynamic_drop_slice.lang", cross_slice);

    let pushed = r#"
fn f(i: usize) -> void {
    let @a: Array<i64> = [10, 20, 30];
    drop a[i];
    push(&mut a, 40);
    print_i64(a[i]);
    drop a;
}
fn main() -> void { f(0); }
"#;
    rejects("k3_dynamic_drop_push.lang", pushed);
}

#[test]
fn k4_loop_guard_does_not_readmit_dropped_field() {
    let source = r#"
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
    print_i64(0);
}
fn main() -> void { go(1); }
"#;
    rejects("k4_loop_guarded_drop.lang", source);
}

#[test]
fn k9_aggregate_element_holes_survive_push_and_remove() {
    let push = r#"
fn main() -> void {
    let @a: Array<[i64;2]> = [[1,2],[3,4]];
    let h = move a[1];
    push(&mut a, [7,8]);
    print_i64(a[1][0]);
    drop h;
    drop a;
}
"#;
    rejects("k9_push_hole.lang", push);

    let remove = r#"
fn main() -> void {
    let @a: Array<[i64;2]> = [[1,2],[3,4],[5,6]];
    let h = move a[1];
    let w = remove(&mut a, 2);
    print_i64(a[1][0]);
    drop w;
    drop h;
    drop a;
}
"#;
    rejects("k9_remove_hole.lang", remove);

    let nested = r#"
fn main() -> void {
    let @a: Array<Array<i64>> = [[1,2],[3,4]];
    let h = move a[1];
    push(&mut a, [7,8]);
    print_i64(a[1][0]);
    drop h;
    drop a;
}
"#;
    rejects("k9_nested_push_hole.lang", nested);
}

#[test]
fn h1_call_boolean_assumption_is_invalidated_by_a_write() {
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
    rejects("h1_assume_overwrite.lang", source);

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
    rejects("h1_assume_nontermination.lang", nonterminating);
}

#[test]
fn h2_mutable_borrow_poisons_boolean_constant() {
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
    rejects("h2_alias_const.lang", source);
}

#[test]
fn m11_store_chain_reaches_a_true_entry_assumption() {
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
    accepts("m11_store_chain.lang", source);
}

#[test]
fn m7_split_half_element_copy_does_not_retain_the_half_loan() {
    let direct = r#"
fn main() -> void {
    let @a: Array<u8> = [65, 66];
    let (l, r) = split_at(&mut a[..], 1);
    print_i64(l[0] as i64);
    drop l;
    drop r;
    drop a;
}
"#;
    accepts("m7_split_copy.lang", direct);

    let copied = r#"
fn main() -> void {
    let @a: Array<u8> = [65, 66];
    let (l, r) = split_at(&mut a[..], 1);
    let x: u8 = l[0];
    drop l;
    drop r;
    drop a;
    print_i64(x as i64);
}
"#;
    accepts("m7_split_copy_scalar.lang", copied);

    let recombined = r#"
fn main() -> void {
    let @a: Array<u8> = [65, 66];
    let (l, r) = split_at(&mut a[..], 1);
    let x: u8 = l[0];
    let joined = recombine_slices(move l, move r);
    match (move joined) {
        Result::Ok(@j) => { print_i64(j[0] as i64); },
        Result::Err(_e) => { },
    }
    print_i64(x as i64);
}
"#;
    accepts("m7_split_recombine.lang", recombined);
}

#[test]
fn m8_copying_a_shared_reference_out_of_a_dereference_keeps_its_loan() {
    let nested = r#"
fn main() -> void {
    let x: i64 = 7;
    let r = &x;
    let rr = &r;
    let z = *rr;
    print_i64(*z);
}
"#;
    accepts("m8_reference_out_of_deref.lang", nested);

    let call = r#"
fn dup(rr: & &i64) -> &i64 { *rr }
fn main() -> void {
    let x: i64 = 7;
    let r = &x;
    let z = dup(&r);
    print_i64(*z);
}
"#;
    accepts("m8_reference_out_of_deref_call.lang", call);
}

#[test]
fn h4_inline_array_expansion_hits_a_structured_resource_limit() {
    let source = r#"
fn f(a: [u8; 100000]) -> void { drop a; }
fn main() -> void { }
"#;
    let program = compile("h4_large_inline_array.lang", source);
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
fn c4_partition_entries_are_bounded_per_state_not_per_program() {
    let source = r#"
fn main() -> void {
    let @x: i64 = 1;
    let y: i64 = x;
    print_i64(y);
}
"#;
    let program = compile("c4_per_state_entries.lang", source);
    let limits = AnalysisLimits::new(1_000_000, 1, 1_000_000);
    check_main(program, &limits).expect("one-entry states must fit a one-entry per-state budget");
}

#[test]
fn l4_safe_nontermination_reports_may_abort() {
    let source = "fn spin() -> void { while (true) { } }\nfn main() -> void { spin(); }\n";
    let program = compile("l4_spin.lang", source);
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
        ("for (i in 0..3) { print_i64(i); }", false),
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
fn l5_partition_key_contains_handles_unsorted_positional_keys() {
    let one = ObservationLabel::Tag(VariantId::from_u32(1));
    let two = ObservationLabel::Tag(VariantId::from_u32(2));
    let three = ObservationLabel::Tag(VariantId::from_u32(3));
    let key = PartitionKey::positional(vec![two, one]);
    assert!(key.contains(one));
    assert!(key.contains(two));
    assert!(!key.contains(three));
}

#[test]
fn l6_bounded_subslice_can_exclude_an_existing_hole() {
    let source = r#"
fn main() -> void {
    let @a: Array<i64> = [10, 20, 30];
    let hole = move a[0];
    let s = &a[1..2];
    print_i64(s[0]);
    drop s;
    drop hole;
    drop a;
}
"#;
    accepts("l6_bounded_subslice.lang", source);
}
