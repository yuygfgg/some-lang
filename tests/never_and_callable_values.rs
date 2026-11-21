//! Final adversarial non-acceptance regressions.
//!
//! Never-valued sinks must lower to a terminated block without a value store,
//! copyable closures must survive a copy and still dispatch, records may hold
//! several independent callables, and calling a moved callable must be a
//! resource/type rejection rather than a structured unsupported feature.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode, TypeCode};
use some_lang::driver::{
    check_main, compile_mir_test_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::runtime::{AbortReasonKind, ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn check(name: &str, source: &str) -> CheckedProgram {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"))
}

fn accepts_and_aborts(name: &str, source: &str) {
    let checked = check(name, source);
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Aborted { reason, .. } => assert_eq!(
            reason.kind,
            AbortReasonKind::SourceAbort,
            "expected `{name}` to abort at the source `abort`"
        ),
        other => panic!("expected `{name}` to abort, got {other:?}"),
    }
}

fn accepts_and_returns(name: &str, source: &str, expected: &[u8]) {
    let checked = check(name, source);
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => assert_eq!(output, expected),
        other => panic!("expected `{name}` to run normally, got {other:?}"),
    }
}

fn rejects_without_unsupported(name: &str, source: &str) -> Vec<some_lang::diagnostic::Diagnostic> {
    let program = compile(name, source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    assert!(
        diagnostics.iter().all(|diagnostic| !matches!(
            diagnostic.code,
            DiagnosticCode::Internal(some_lang::diagnostic::InternalCode::NotImplemented)
        )),
        "expected `{name}` to fail with a resource/type error, not I003: {diagnostics:?}"
    );
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
                | DiagnosticCode::Type(TypeCode::Mismatch)
        )),
        "expected `{name}` to fail with C001/T001, got {diagnostics:?}"
    );
    diagnostics
}

#[test]
fn never_binding_sinks_abort_and_do_not_store_a_value() {
    accepts_and_aborts(
        "F11_never_binding.lang",
        "fn stop() -> never { abort() }\n\
         fn main() -> void {\n\
             let x: i64 = stop();\n\
         }\n",
    );
    accepts_and_aborts(
        "never_block.lang",
        "fn main() -> void {\n\
             let x: i64 = { abort() };\n\
         }\n",
    );
    accepts_and_aborts(
        "never_let.lang",
        "fn stop() -> never { abort() }\n\
         fn main() -> void {\n\
             let x: i64 = stop();\n\
         }\n",
    );
}

#[test]
fn statements_after_a_never_call_are_unreachable() {
    accepts_and_aborts(
        "never4.lang",
        "fn stop() -> never { abort() }\n\
         fn main() -> void {\n\
             let x = stop();\n\
             print_i64(1);\n\
         }\n",
    );
}

#[test]
fn never_assign_and_never_return_expressions_abort() {
    accepts_and_aborts(
        "d9_never_assign.lang",
        "fn main() -> void {\n\
             let x: i64 = abort();\n\
         }\n",
    );
    accepts_and_aborts(
        "d10_never_return_expr.lang",
        "fn f() -> i64 { return abort(); }\n\
         fn main() -> void { print_i64(f()); }\n",
    );
    accepts_and_aborts(
        "c02_let_abort_i64.lang",
        "fn main() -> void {\n\
             let x: i64 = abort();\n\
             print_i64(x);\n\
         }\n",
    );
}

#[test]
fn copyable_scalar_capture_closure_copies_dispatch_independently() {
    accepts_and_returns(
        "c_copy.lang",
        "fn main() -> void {\n\
             let off: i64 = 3;\n\
             let cl = |v: i64| v + off;\n\
             let cl2 = cl;\n\
             let a = cl(1);\n\
             let b = cl2(2);\n\
         }\n",
        b"",
    );
    accepts_and_returns(
        "clo2_e01_closure_copy.lang",
        "fn main() -> void {\n\
             let offset: i64 = 10;\n\
             let f = |v: i64| v + offset;\n\
             let g = f;\n\
             print_i64(f(1));\n\
             print_i64(g(2));\n\
         }\n",
        b"1112",
    );
}

#[test]
fn copyable_shared_capture_closure_copies_dispatch() {
    accepts_and_returns(
        "clo2_e03_closure_copy_sharedcap.lang",
        "fn main() -> void {\n\
             let x: i64 = 10;\n\
             let r = &x;\n\
             let f = |v: i64| v + *r;\n\
             let g = f;\n\
             print_i64(g(2));\n\
         }\n",
        b"12",
    );
}

#[test]
fn copying_a_noncopyable_closure_capture_stays_a_type_error() {
    let diagnostics = compile_mir_test_source(
        "clo2_e04_closure_copy_noncopy.lang",
        "fn main() -> void {\n\
             let a: Array<i64> = [1];\n\
             let f = || with (x = move a) { len(&x[..]) };\n\
             let g = f;\n\
             print_i64(g() as i64);\n\
         }\n",
    )
    .expect_err("copying a closure with an owned capture must be rejected");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(TypeCode::Mismatch))),
        "expected T001 for the noncopyable closure copy, got {diagnostics:?}"
    );
}

#[test]
fn record_with_multiple_callable_fields_dispatches_each_field() {
    accepts_and_returns(
        "c_record2.lang",
        "struct Pair { f: fn(i64) -> i64; g: fn(i64) -> i64; }\n\
         fn apply(p: Pair, v: i64) -> i64 { (p.f)((p.g)(v)) }\n\
         fn main() -> void {\n\
             let k: i64 = 2;\n\
             let p = Pair { f: |v: i64| v + k, g: |v: i64| v * k };\n\
             let x = apply(move p, 3);\n\
             print_i64(x);\n\
         }\n",
        b"8",
    );
}

#[test]
fn calling_a_moved_callable_is_a_resource_rejection() {
    let diagnostics = rejects_without_unsupported(
        "l_move_then_call.lang",
        "fn main() -> void {\n\
             let h: i64 = 1;\n\
             let f = || with (h = move h) { move h };\n\
             let g = move f;\n\
             let a = g();\n\
             let b = f();\n\
         }\n",
    );
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected the moved callable call to be a C001 resource rejection: {diagnostics:?}"
    );
}

#[test]
fn call_then_move_and_duplicate_consumption_remain_rejected() {
    accepts_and_returns(
        "l_call_then_move.lang",
        "fn main() -> void {\n\
             let h: i64 = 1;\n\
             let f = || with (h = move h) { move h };\n\
             let a = f();\n\
             let g = move f;\n\
         }\n",
        b"",
    );
    rejects_without_unsupported(
        "l_consume2.lang",
        "fn main() -> void {\n\
             let h: i64 = 1;\n\
             let f = || with (h = move h) { move h };\n\
             let a = f();\n\
             let b = f();\n\
         }\n",
    );
}
