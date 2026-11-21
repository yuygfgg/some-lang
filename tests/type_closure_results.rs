//! Final type-inference regressions from the second adversarial audit.
//!
//! These pin the closure-result completion rule, the `never` block/cast
//! boundary, and immutable reference-descriptor reassignment.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked, CompiledProgram};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

#[test]
fn implicit_capture_writes_update_the_closure_field_across_calls() {
    runs("mutable_capture.lang", "fn main() -> void { let x = 0; let @f = || { x += 1; x }; print_i64(f()); print_i64(f()); print_i64(x); }", b"120");
}

#[test]
fn generic_function_arguments_share_inference_with_the_enclosing_call() {
    runs("inferred_function_argument.lang", "fn id<T>(x: T) -> T { move x } fn apply<T>(f: fn(T) -> T, x: T) -> T { f(move x) } fn main() -> void { let x: u8 = 7; print_i64(apply(id, x) as i64); }", b"7");
}

#[test]
fn closure_vacancy_markers_require_exclusive_reference_parameters() {
    rejects(
        "shared_vacant.lang",
        "enum E { Bad } fn main() -> void { let f = |vacant s: &i64| Result::Err(E::Bad); }",
        "vacant parameter must be a mutable reference",
    );
}

#[test]
fn captured_numeric_literals_take_their_type_from_outer_uses_and_callable_context() {
    runs("later_capture_constraint.lang", "fn main() -> void { let x = 1; let f = || x; let y: u8 = x; let z: u8 = f(); print_i64(z as i64); }", b"1");
    runs(
        "expected_capture_result.lang",
        "fn main() -> void { let x = 1; let f: fn() -> u8 = || x; print_i64(f() as i64); }",
        b"1",
    );
}

fn checks(name: &str, source: &str) {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
}

fn runs(name: &str, source: &str, expected: &[u8]) {
    let program = compile(name, source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => assert_eq!(output, expected),
        other => panic!("expected `{name}` to return, got {other:?}"),
    }
}

fn rejects(name: &str, source: &str, needle: &str) {
    let diagnostics = match compile_mir_test_source(name, source) {
        Err(diagnostics) => diagnostics,
        Ok(program) => match check_main(program, &AnalysisLimits::default()) {
            Ok(_) => panic!("expected `{name}` to be rejected"),
            Err(diagnostics) => diagnostics,
        },
    };
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "source rejection leaked an internal diagnostic: {diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains(needle)),
        "expected `{name}` to mention `{needle}`, got {diagnostics:?}"
    );
}

#[test]
fn error_only_vacant_closure_infers_its_result_from_the_body() {
    runs(
        "closure_vacant_error_only.lang",
        "enum E { Bad }\n\
         fn main() -> void {\n\
             let f = |vacant p: &mut i64| {\n\
                 let old = move *p;\n\
                 Result::Err(E::Bad)\n\
             };\n\
             drop f;\n\
         }",
        b"",
    );
    runs(
        "closure_vacant_error_only_call.lang",
        "enum E { Bad }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let f = |vacant p: &mut i64| {\n\
                 let old = move *p;\n\
                 Result::Err(E::Bad)\n\
             };\n\
             match (f(vacant &mut x)) {\n\
                 Result::Ok(v) => { drop v; },\n\
                 Result::Err(e) => { x = 2; drop e; },\n\
             }\n\
             print_i64(x);\n\
         }",
        b"2",
    );
}

#[test]
fn closure_result_value_components_without_evidence_are_bottom() {
    // An `Err`-only body never produces its `Ok` payload.
    checks(
        "closure_error_only.lang",
        "enum E { Bad } fn main() -> void { let f = || Result::Err(E::Bad); drop f; }",
    );
    // An `Ok`-only body never produces its error payload.
    checks(
        "closure_ok_only.lang",
        "fn main() -> void { let f = || Result::Ok(1); drop f; }",
    );
    // The same completion rule applies to other uninhabited value components.
    checks(
        "closure_none_only.lang",
        "fn main() -> void { let f = || Option::None; drop f; }",
    );
    // A call using the inferred bottom component still checks and runs.
    runs(
        "closure_error_only_match.lang",
        "enum E { Bad } fn main() -> void { let f = |x: i64| Result::Err(E::Bad); match (f(1)) { Result::Ok(v) => { drop v; }, Result::Err(e) => { drop e; } } }",
        b"",
    );
}

#[test]
fn unannotated_closure_parameters_still_require_context() {
    rejects(
        "closure_missing_parameter_type.lang",
        "fn main() -> void { let f = |x| x; }",
        "cannot infer",
    );
}

#[test]
fn never_bodies_must_diverge_and_casts_propagate_divergence() {
    rejects(
        "never_missing_return.lang",
        "fn f() -> never { let x = 1; } fn main() -> void {}",
        "must diverge",
    );
    checks(
        "never_cast.lang",
        "fn stop() -> never { abort() } fn f() -> i64 { stop() as i64 } fn main() -> void {}",
    );
    checks(
        "never_diverging_body.lang",
        "fn stop() -> never { abort() } fn main() -> void { stop(); }",
    );
}

#[test]
fn immutable_reference_descriptors_cannot_be_reassigned() {
    rejects(
        "immutable_reference_reassign.lang",
        "fn main() -> void { let @x = 1; let @y = 2; let r = &mut x; r = &mut y; }",
        "immutable binding",
    );
    runs(
        "mutable_reference_reassign.lang",
        "fn main() -> void { let @x: i64 = 1; let @y: i64 = 2; let @r = &mut x; r = &mut y; *r += 1; print_i64(*r); drop r; }",
        b"3",
    );
    runs(
        "write_through_immutable_descriptor.lang",
        "fn main() -> void { let @x: i64 = 1; let r = &mut x; *r += 1; drop r; print_i64(x); }",
        b"2",
    );
}

#[test]
fn annotated_vacant_closure_contracts_keep_their_result() {
    runs(
        "closure_vacant_annotated.lang",
        "enum E { Bad } fn main() -> void { let @x: i64 = 1; let f = |vacant p: &mut i64| { if (*p > 100) { Result::Ok(()) } else { Result::Err(E::Bad) } }; match (f(vacant &mut x)) { Result::Ok(()) => { print_i64(x); }, Result::Err(e) => { x = 2; drop e; } } print_i64(x); }",
        b"2",
    );
}
