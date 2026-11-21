//! Final stability coverage for analysis/MIR residuals.
//!
//! These tests pin the two final analysis fixes: callable result variance with
//! `never`, and the mutable-binding requirement for an exclusive `resume`
//! receiver. The conservatism cases are intentionally rejected because the
//! concrete runtime also rejects them; accepting them would be an
//! accepted-to-exit-4 regression.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode, TypeCode};
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked, CompiledProgram};
use some_lang::runtime::{AbortReasonKind, ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn accepts_and_runs(name: &str, source: &str) -> Vec<u8> {
    let program = compile(name, source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

#[test]
fn never_result_satisfies_an_expected_callable_result() {
    let source = "fn stop() -> never { abort() }\n\
        fn main() -> void { let f: fn() -> i64 = stop; print_i64(f()); }\n";
    let program = compile("stability_never_result.lang", source);
    let checked = check_main(program, &AnalysisLimits::default()).unwrap_or_else(|diagnostics| {
        panic!("callable result variance must check: {diagnostics:?}")
    });
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Aborted { reason, .. } => {
            assert_eq!(reason.kind, AbortReasonKind::SourceAbort);
        }
        other => panic!("expected the callable to abort, got {other:?}"),
    }
}

#[test]
fn immutable_generator_frame_resume_is_rejected() {
    let source = "gen c(n: i64) -> i64 { yield n; }\n\
        fn main() -> void {\n\
            let g = c(2);\n\
            match (next(&mut g)) {\n\
                Option::Some(v) => print_i64(v),\n\
                Option::None => {}\n\
            }\n\
        }\n";
    let diagnostics = compile_mir_test_source("stability_immutable_frame.lang", source)
        .expect_err("an exclusive resume borrow requires a mutable binding");
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Type(TypeCode::Mismatch)
        ) && diagnostic.message.contains("immutable binding")),
        "{diagnostics:?}"
    );

    let mutable = "gen c(n: i64) -> i64 { yield n; }\n\
        fn main() -> void {\n\
            let @g = c(2);\n\
            match (next(&mut g)) {\n\
                Option::Some(v) => print_i64(v),\n\
                Option::None => {}\n\
            }\n\
        }\n";
    assert_eq!(
        accepts_and_runs("stability_mutable_frame.lang", mutable),
        b"2"
    );
}

#[test]
fn immutable_boxed_frame_resume_is_rejected() {
    let source = "gen c(n: i64) -> i64 { yield n; }\n\
        fn main() -> void {\n\
            let source = boxed(c(2));\n\
            let a = next(&mut *source);\n\
            drop a;\n\
        }\n";
    let diagnostics = compile_mir_test_source("stability_immutable_boxed_frame.lang", source)
        .expect_err("an exclusive borrow through an immutable box requires `@`");
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Type(TypeCode::Mismatch)
        ) && diagnostic.message.contains("immutable binding")),
        "{diagnostics:?}"
    );
}

fn rejects_with_c001(name: &str, source: &str) {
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
}

#[test]
fn moved_box_payload_can_be_restored_by_assignment() {
    assert_eq!(
        accepts_and_runs(
            "stability_c05_box_reassign_after_move.lang",
            "fn main() -> void {\n\
                let @b = boxed(1);\n\
                let x: i64 = move *b;\n\
                *b = 9;\n\
                print_i64(*b + x);\n\
            }\n",
        ),
        b"10"
    );
}

#[test]
fn documented_conservatism_stays_rejected_because_the_runtime_rejects_it() {
    // c10: moving a suspended box-yielding frame while its yielded item lives
    // is blocked by the concrete frame-drop rule.
    rejects_with_c001(
        "stability_c10_gen_move_frame_box_yield.lang",
        "gen g() -> &mut i64 {\n\
            let @b = boxed(1);\n\
            yield &mut *b;\n\
        }\n\
        fn main() -> void {\n\
            let f = g();\n\
            let @h = move f;\n\
            let item = match (next(&mut h)) { Option::Some(v) => move v, Option::None => abort() };\n\
            let i = move h;\n\
            *item = 5;\n\
            drop i;\n\
            drop item;\n\
            print_i64(0);\n\
        }\n",
    );

    // The concrete interpreter reports an exclusive-access conflict for this
    // disjoint-looking array removal, so keep it statically rejected.
    rejects_with_c001(
        "stability_probe_array_remove_disjoint.lang",
        "fn main() -> void {\n\
            let @arr = array::<Matrix<i64>>();\n\
            push(&mut arr, matrix_from_values(2, 1, [1,2]));\n\
            push(&mut arr, matrix_from_values(2, 1, [3,4]));\n\
            let @v = matrix_rows(&mut arr[0]);\n\
            let @m = remove(&mut arr, 1);\n\
            let x = element_mut(&mut v, 1, 0); print_i64(*x); print(\"\\n\"); drop x;\n\
            drop v; drop m; clear(&mut arr);\n\
        }\n",
    );
}

#[test]
fn generator_growth_and_reentry_with_a_live_child_are_rejected() {
    // Growing an array that already stores a suspended self-borrowing frame
    // would relocate the frame's inline storage while the body still requires
    // its address. The concrete runtime blocks the relocation.
    rejects_with_c001(
        "stability_array_growth_suspended_self_borrow.lang",
        "gen scratch_mut() -> &mut i64 {\n\
            let @scratch: [i64; 1] = [0];\n\
            let saved = &mut scratch;\n\
            yield &mut (*saved)[0];\n\
        }\n\
        fn wrap<T>(x: T) -> Array<T> { let @a = array::<T>(); push(&mut a, move x); move a }\n\
        fn main() -> void {\n\
            let @a = wrap(scratch_mut());\n\
            let x = next(&mut a[0]);\n\
            drop x;\n\
            push(&mut a, scratch_mut());\n\
            drop a;\n\
        }\n",
    );

    // A second resume while the first yielded item is still live is blocked by
    // the concrete runtime's surviving-child rule, including for an external
    // yielded target.
    rejects_with_c001(
        "stability_resume_external_live_child.lang",
        "gen each_mut(xs: &mut [i64; 3]) -> &mut i64 {\n\
            let @i: usize = 0;\n\
            while (i < 3) { yield &mut (*xs)[i]; i += 1; }\n\
        }\n\
        fn main() -> void {\n\
            let @xs: [i64; 3] = [1, 2, 3];\n\
            let @g = each_mut(&mut xs);\n\
            let a = next(&mut g);\n\
            let b = next(&mut g);\n\
            drop a;\n\
            drop b;\n\
        }\n",
    );
}

#[test]
fn row_pipeline_stays_byte_identical() {
    let source = include_str!("../examples/row_pipeline.lang");
    let output = accepts_and_runs("stability_row_pipeline.lang", source);
    assert_eq!(output, include_bytes!("../examples/row_pipeline.stdout"));
}
