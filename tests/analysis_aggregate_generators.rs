//! Regression coverage for the second adversarial analysis audit.
//!
//! Each rejected program is a concrete accepted-soundness hole found by the
//! audit; each accepted companion documents a valid pattern that must keep
//! checking and running.

mod support;

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{
    check_main, compile_mir_test_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn checked(name: &str, source: &str) -> CheckedProgram {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"))
}

fn accepts_and_runs(name: &str, source: &str) -> Vec<u8> {
    let checked = checked(name, source);
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

fn assert_c001(name: &str, diagnostics: &[Diagnostic]) {
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected `{name}` to fail with C001, got {diagnostics:?}"
    );
}

fn rejects(name: &str, source: &str) {
    let program = match compile_mir_test_source(name, source) {
        Ok(program) => program,
        Err(diagnostics) => {
            assert_c001(name, &diagnostics);
            return;
        }
    };
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    assert_c001(name, &diagnostics);
}

#[test]
fn field_and_aggregate_moves_respect_live_loans() {
    rejects(
        "audit2_move_borrowed_field.lang",
        "struct R { a: i64; b: i64; }\n\
         fn main() -> void {\n\
             let @r = R { a: 1, b: 2 };\n\
             let p = &r.b;\n\
             let b: i64 = move r.b;\n\
             drop b;\n\
             drop p;\n\
         }\n",
    );
    rejects(
        "audit2_move_borrowed_element.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2];\n\
             let p = &a[0];\n\
             let x = move a[0];\n\
             drop x;\n\
             drop p;\n\
             drop a;\n\
         }\n",
    );
    accepts_and_runs(
        "audit2_move_sibling_field.lang",
        "struct R { a: i64; b: i64; }\n\
         fn main() -> void {\n\
             let @r = R { a: 1, b: 2 };\n\
             let p = &r.a;\n\
             let b: i64 = move r.b;\n\
             print_i64(*p + b);\n\
             drop p;\n\
         }\n",
    );
}

#[test]
fn element_holes_survive_aggregate_moves_boxes_and_returns() {
    rejects(
        "audit2_struct_hole_move.lang",
        "struct P { a: Array<i64>; b: i64; }\n\
         fn main() -> void {\n\
             let @p = P { a: [1], b: 2 };\n\
             let x = move p.a[0];\n\
             let q = move p;\n\
             print_i64(q.a[0]);\n\
             drop q;\n\
             drop x;\n\
         }\n",
    );
    rejects(
        "audit2_box_array_hole_move.lang",
        "fn main() -> void {\n\
             let @b = boxed([1]);\n\
             let x = move (*b)[0];\n\
             let c = move b;\n\
             print_i64((*c)[0]);\n\
             drop c;\n\
             drop x;\n\
         }\n",
    );
    rejects(
        "audit2_array_hole_return.lang",
        "fn hole(@a: Array<i64>) -> Array<i64> {\n\
             let x = move a[0];\n\
             drop x;\n\
             move a\n\
         }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1];\n\
             let b = hole(move a);\n\
             print_i64(b[0]);\n\
             drop b;\n\
         }\n",
    );
    rejects(
        "audit2_slice_read_moved_element.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = array::<i64>();\n\
             push(&mut a, 10);\n\
             push(&mut a, 20);\n\
             let x: i64 = move a[0];\n\
             let s = &a[..];\n\
             print_i64((*s)[0]);\n\
             print_i64(x);\n\
         }\n",
    );
    accepts_and_runs(
        "audit2_push_after_hole.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let v = move a[0];\n\
             push(&mut a, 5);\n\
             print_i64(v);\n\
         }\n",
    );
}

#[test]
fn generator_frames_keep_loans_and_instance_identity() {
    rejects(
        "audit2_generic_struct_frame_move.lang",
        "struct Holder<G> { g: G; n: i64; }\n\
         gen scratch_mut() -> &mut i64 { let @scratch: [i64; 1] = [0]; let saved = &mut scratch; yield &mut (*saved)[0]; }\n\
         fn main() -> void {\n\
             let @h = Holder { g: scratch_mut(), n: 5 };\n\
             let a = next(&mut h.g);\n\
             drop a;\n\
             let @x = move h;\n\
             drop x;\n\
         }\n",
    );
    rejects(
        "audit2_drop_frame_live_item.lang",
        "gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }\n\
         fn main() -> void {\n\
             let @xs: [i64; 3] = [1, 2, 3];\n\
             let @g = each_mut(&mut xs);\n\
             let a = next(&mut g);\n\
             drop g;\n\
             drop a;\n\
         }\n",
    );
    accepts_and_runs(
        "audit2_two_sibling_frames.lang",
        "gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }\n\
         fn main() -> void {\n\
             let @xs: [i64; 3] = [1, 2, 3];\n\
             let @ys: [i64; 3] = [4, 5, 6];\n\
             let @g = each_mut(&mut xs);\n\
             let @h = each_mut(&mut ys);\n\
             let a = next(&mut g);\n\
             let b = next(&mut h);\n\
             drop a;\n\
             drop b;\n\
             drop h;\n\
             drop g;\n\
         }\n",
    );
}

#[test]
fn matrix_box_unbox_is_blocked_by_live_views() {
    rejects(
        "audit2_box_matrix_unbox_view.lang",
        "fn main() -> void {\n\
             let @b = boxed(matrix_from_values(2, 1, [1,2]));\n\
             let @v = matrix_rows(&mut *b);\n\
             let @m = unbox(move b);\n\
             drop v; drop m;\n\
         }\n",
    );
    rejects(
        "audit2_box_matrix_unbox_element.lang",
        "fn main() -> void {\n\
             let @b = boxed(matrix_from_values(2, 1, [1,2]));\n\
             let @v = matrix_rows(&mut *b);\n\
             let x = element_mut(&mut v, 0, 0); *x = 8; drop x;\n\
             let @m = unbox(move b);\n\
             drop v; drop m;\n\
         }\n",
    );
    accepts_and_runs(
        "audit2_box_matrix_unbox_after_view_drop.lang",
        "fn main() -> void {\n\
             let @b = boxed(matrix_from_values(2, 1, [1,2]));\n\
             let @v = matrix_rows(&mut *b);\n\
             drop v;\n\
             let @m = unbox(move b);\n\
             drop m;\n\
         }\n",
    );
}

#[test]
fn nested_callable_environments_do_not_reach_a_runtime_conflict() {
    assert_eq!(
        accepts_and_runs(
            "audit2_nested_callable_local.lang",
            "fn main() -> void { let f = |x: i64| x + 1; print_i64(f(f(1))); }\n",
        ),
        b"3",
    );
    assert_eq!(
        accepts_and_runs(
            "audit2_nested_callable_param.lang",
            "fn add(x: i64) -> i64 { x + 1 }\n\
             fn twice(f: fn(i64) -> i64, x: i64) -> i64 { f(f(x)) }\n\
             fn main() -> void { print_i64(twice(add, 7)); }\n",
        ),
        b"9",
    );
}

#[test]
fn loop_temporaries_from_calls_run_normally() {
    assert_eq!(
        accepts_and_runs(
            "audit2_while_condition_call.lang",
            "fn less(x: i64) -> bool { x < 3 }\n\
             fn main() -> void {\n\
                 let @i: i64 = 0;\n\
                 let @sum: i64 = 0;\n\
                 while (less(i)) { sum += 1; i += 1; }\n\
                 print_i64(sum);\n\
             }\n",
        ),
        b"3",
    );
    assert_eq!(
        accepts_and_runs(
            "audit2_for_compound_call.lang",
            "fn id(x: i64) -> i64 { x }\n\
             fn main() -> void {\n\
                 let @sum: i64 = 0;\n\
                 for (i in 0..2) { sum += id(i); }\n\
                 print_i64(sum);\n\
             }\n",
        ),
        b"1",
    );
}

#[test]
fn owned_array_iteration_keeps_the_hole() {
    rejects(
        "audit2_owned_iter_partial.lang",
        "fn main() -> void {\n\
             let @a: Array<Box<i64>> = array::<Box<i64>>();\n\
             push(&mut a, boxed(1));\n\
             push(&mut a, boxed(2));\n\
             let x = move a[0];\n\
             for (v in move a) { drop v; }\n\
             print_i64(unbox(move x));\n\
         }\n",
    );
}

#[test]
fn matrix_source_and_coverage_witnesses_are_real() {
    rejects(
        "audit2_append_cross_callsite.lang",
        "fn make() -> Matrix<i64> { matrix_from_values(2, 1, [1,2]) }\n\
         fn main() -> void {\n\
             let @a = make();\n\
             let @b = make();\n\
             let @va = matrix_rows(&mut a);\n\
             let @vb = matrix_rows(&mut b);\n\
             let (@ea, @ra) = split_rows(move va, 1);\n\
             append_rows(&mut vb, move ra);\n\
             drop ea; drop vb;\n\
         }\n",
    );
}
