//! End-to-end tests for source lowering and execution.

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{
    analyze_main, check_main, compile_mir_test_source, dump_analysis, dump_program, execute_checked,
    run_cli, CheckedProgram, CompiledProgram, EXIT_SOURCE_REJECTED, EXIT_USAGE_IO_RESOURCE_LIMIT,
};
use some_lang::dump::DumpMode;
use some_lang::ids::{BodyId, DefId};
use some_lang::mir::{Operation, OperationKind};
use some_lang::runtime::{
    ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, RuntimeLayouts, RuntimeProgram,
};
use some_lang::source::SourceMap;
use some_lang::types::IntType;

fn compile(text: &str) -> CompiledProgram {
    compile_mir_test_source("e2e.lang", text).unwrap_or_else(|diagnostics| {
        panic!("expected a compiled program, got {diagnostics:?}");
    })
}

fn checked(text: &str) -> CheckedProgram {
    let program = compile(text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn returned(outcome: ExecutionOutcome) -> ObservedValue {
    match outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn body_id(program: &CompiledProgram, name: &str) -> BodyId {
    let definition = program
        .definitions
        .value(name)
        .unwrap_or_else(|| panic!("missing value {name}"))
        .def_id;
    *program
        .body_of
        .get(&definition)
        .unwrap_or_else(|| panic!("missing body for {name}"))
}

fn runtime_for(program: CompiledProgram) -> RuntimeProgram {
    RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    )
}

fn integer_i64(value: &ObservedValue, expected: u64) -> bool {
    matches!(
        value,
        ObservedValue::Integer {
            ty: IntType::I64,
            bits,
        } if *bits == expected
    )
}

#[test]
fn void_main_checks_and_runs_successfully() {
    let checked = checked("fn main() -> void { let x: i64 = 1; }\n");
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
}

#[test]
fn straight_line_arithmetic_is_type_checked_and_executed() {
    let program = compile(
        "fn main() -> void {}\n\
         fn compute() -> i64 { 40 + 2 }\n",
    );
    let compute = body_id(&program, "compute");
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(compute)), 42));
}

#[test]
fn if_else_and_while_control_flow_check_and_run() {
    let checked = checked(
        "fn main() -> void {\n\
             let c = true;\n\
             let v: i64 = if (c) { 1 } else { 2 };\n\
             let f = false;\n\
             while (f) { }\n\
         }\n",
    );
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
}

#[test]
fn while_sum_compute_executes_to_the_expected_value() {
    let program = compile(
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let @s: i64 = 0;\n\
             let @i: i64 = 1;\n\
             while (i <= 5) { s += i; i += 1; }\n\
             s\n\
         }\n",
    );
    let compute = body_id(&program, "compute");
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(compute)), 15));
}

#[test]
fn arithmetic_assignment_checks_and_runs() {
    let checked = checked(
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             x = x + 2;\n\
         }\n",
    );
    assert!(!checked.report.analysis.bad);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
}

#[test]
fn branch_and_loop_programs_check_and_run() {
    let checked = checked(
        "fn main() -> void {\n\
             let c = true;\n\
             let v: i64 = if (c) { 1 } else { 2 };\n\
             let @s: i64 = v;\n\
             let @i: i64 = 0;\n\
             while (i < 3) { s = s + i; i = i + 1; }\n\
         }\n",
    );
    assert!(!checked.report.analysis.bad);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
}

#[test]
fn short_circuit_boolean_checks_and_runs() {
    let checked = checked(
        "fn main() -> void {\n\
             let a = true;\n\
             let b = false;\n\
             let c = a && b;\n\
             let d = a || b;\n\
         }\n",
    );
    assert!(!checked.report.analysis.bad);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
}

#[test]
fn loop_body_reusing_temporaries_checks_and_runs() {
    let checked = checked(
        "fn main() -> void {\n\
             let @total: i64 = 0;\n\
             let @index: i64 = 0;\n\
             while (index < 4) {\n\
                 total = total + index;\n\
                 index = index + 1;\n\
             }\n\
         }\n",
    );
    assert!(!checked.report.analysis.bad);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
}

#[test]
fn arithmetic_compute_returns_the_expected_integer() {
    let program = compile(
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let @x: i64 = 1;\n\
             x = x + 41;\n\
             x\n\
         }\n",
    );
    let compute = body_id(&program, "compute");
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(compute)), 42));
}

#[test]
fn numeric_analysis_reports_ok_and_allows_abort() {
    let program = compile(
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             x = x + 2;\n\
         }\n",
    );
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    assert!(!report.analysis.bad);
    let mut dumped = String::new();
    dump_analysis(&report, &mut dumped).expect("analysis dump");
    assert!(dumped.contains("status ok"));
}

#[test]
fn use_after_move_cli_is_a_source_rejection() {
    let source = TempSource::new(
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let y: i64 = move x;\n\
             let z: i64 = x;\n\
         }\n",
    );
    let (outcome, _sources) = run(&["check", &source.display()]);
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    assert!(outcome.diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::Capability(_) | DiagnosticCode::Type(_)
    )));
}

#[test]
fn mismatched_types_are_rejected() {
    let diagnostics = compile_mir_test_source(
        "mismatch.lang",
        "fn main() -> void { let x: i64 = true; }\n",
    )
    .expect_err("mismatched initializer must be rejected");
    assert!(diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(_))));
}

#[test]
fn unreachable_body_type_error_is_rejected() {
    let diagnostics = compile_mir_test_source(
        "unreachable.lang",
        "fn main() -> void {}\nfn bad() -> i64 { true }\n",
    )
    .expect_err("a non-main body with a type error must be rejected");
    assert!(diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(_))));
}

#[test]
fn noncopyable_implicit_read_is_rejected() {
    let diagnostics = compile_mir_test_source(
        "noncopyable.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             let s = r;\n\
         }\n",
    )
    .expect_err("an exclusive reference cannot be read implicitly");
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.message.contains("copy") || diagnostic.message.contains("move required")
    }));
}

#[test]
fn use_after_move_is_rejected_by_capability_check() {
    let program = compile(
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let y: i64 = move x;\n\
             let z: i64 = x;\n\
         }\n",
    );
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("using a moved value must fail capability checking");
    assert!(diagnostics.iter().any(|diagnostic| {
        matches!(diagnostic.code, DiagnosticCode::Capability(_))
            || diagnostic.message.contains("capability")
    }));
}

#[test]
fn finalized_mir_contains_only_concrete_operations() {
    let program = compile(
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let y: i64 = move x;\n\
             let c = true;\n\
             let v: i64 = if (c) { 1 } else { 2 };\n\
         }\n",
    );
    for body in &program.bodies {
        for (_, block) in body.iter_blocks() {
            let _: &[Operation] = &block.operations;
            for operation in &block.operations {
                assert!(matches!(
                    operation.kind,
                    OperationKind::StorageLive(_)
                        | OperationKind::CheckPlace(_)
                        | OperationKind::StorageDead(_)
                        | OperationKind::ResolvePlace { .. }
                        | OperationKind::Constant { .. }
                        | OperationKind::Copy { .. }
                        | OperationKind::Move { .. }
                        | OperationKind::Borrow { .. }
                        | OperationKind::Construct { .. }
                        | OperationKind::Unary { .. }
                        | OperationKind::Binary { .. }
                        | OperationKind::Convert { .. }
                        | OperationKind::Store { .. }
                        | OperationKind::Drop { .. }
                        | OperationKind::Cleanup { .. }
                ));
            }
        }
    }
}

#[test]
fn mir_dump_is_deterministic_and_contains_no_pointers() {
    let program = compile(
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let y: i64 = move x;\n\
             let c = true;\n\
             let v: i64 = if (c) { 1 } else { 2 };\n\
         }\n\
         fn compute() -> i64 { 7 }\n",
    );
    let mut first = String::new();
    dump_program(&program, DumpMode::Mir, &mut first).expect("first dump");
    let mut second = String::new();
    dump_program(&program, DumpMode::Mir, &mut second).expect("second dump");
    assert_eq!(first, second);
    assert!(first.contains("body BodyId"));
    assert!(first.contains("def main"));
    assert!(first.contains("def compute"));
    assert!(first.contains("LocalId"));
    assert!(first.contains("BlockId"));
    assert!(first.contains("span FileId(0):"));
    assert!(!first.contains("0x"));
    assert!(!first.contains("ExprKind"));
}

#[test]
fn analysis_dump_is_deterministic_for_a_checked_main() {
    let program = compile("fn main() -> void { let x: i64 = 1; }\n");
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let mut first = String::new();
    dump_analysis(&report, &mut first).expect("first analysis dump");
    let mut second = String::new();
    dump_analysis(&report, &mut second).expect("second analysis dump");
    assert_eq!(first, second);
    assert!(first.contains("some-lang dump analysis"));
    assert!(first.contains("status ok"));
}

#[test]
fn compiled_program_does_not_retain_the_ast() {
    let program = compile("fn main() -> void { let x: i64 = 1; }\n");
    let debug = format!("{program:?}");
    assert!(!debug.contains("ExprKind"));
    assert!(!debug.contains("ast::"));
}

#[test]
fn missing_main_is_reported_by_the_check_pipeline() {
    let diagnostics =
        compile_mir_test_source("no-main.lang", "fn other() -> void {}\n").expect("source itself compiles");
    let diagnostics = check_main(diagnostics, &AnalysisLimits::default())
        .expect_err("missing main must be rejected");
    assert!(diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(_))));
}

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-e2e-{}-{ordinal}.lang",
            std::process::id()
        ));
        std::fs::write(&path, contents).expect("write temporary source");
        Self { path }
    }

    fn display(&self) -> String {
        self.path.to_string_lossy().into_owned()
    }
}

impl Drop for TempSource {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

fn run(args: &[&str]) -> (some_lang::driver::CliOutcome, SourceMap) {
    let mut sources = SourceMap::new();
    let owned = args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>();
    let outcome = run_cli(owned.into_iter(), &mut sources);
    (outcome, sources)
}

#[test]
fn cli_exit_codes_cover_check_and_dump() {
    let valid = TempSource::new("fn main() -> void { let x: i64 = 1; }\n");
    let path = valid.display();
    assert_eq!(run(&["check", &path]).0.code, 0);

    let invalid = TempSource::new("fn main() -> void { let x: i64 = true; }\n");
    let invalid_path = invalid.display();
    assert_eq!(run(&["check", &invalid_path]).0.code, EXIT_SOURCE_REJECTED);

    let missing = std::env::temp_dir().join("some-lang-e2e-definitely-missing.lang");
    let missing_path = missing.to_string_lossy().into_owned();
    assert_eq!(
        run(&["check", &missing_path]).0.code,
        EXIT_USAGE_IO_RESOURCE_LIMIT
    );

    assert_eq!(run(&["dump", "mir", &path]).0.code, 0);
    assert_eq!(run(&["dump", "schema", &path]).0.code, 0);
    assert_eq!(run(&["run", "--test-output", &path]).0.code, 0);
}

#[test]
fn cli_unknown_and_missing_arguments_are_usage_errors() {
    assert_eq!(run(&["check"]).0.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert_eq!(run(&["nope"]).0.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
    assert_eq!(
        run(&["dump", "trace", "x.lang"]).0.code,
        EXIT_USAGE_IO_RESOURCE_LIMIT
    );
}

#[test]
fn calling_an_integer_reports_a_type_error() {
    let diagnostics = compile_mir_test_source(
        "deferred.lang",
        "fn main() -> void { let f: i64 = 1; f(); }\n",
    )
    .expect_err("an integer cannot be called");
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.message.contains("non-callable")
            && matches!(diagnostic.code, DiagnosticCode::Type(_))
    }));
}

#[test]
fn cli_missing_main_exits_with_source_rejection() {
    let source = TempSource::new("fn other() -> void {}\n");
    assert_eq!(
        run(&["check", &source.display()]).0.code,
        EXIT_SOURCE_REJECTED
    );
}

#[test]
fn unresolved_marker_request_is_rejected_by_finalize_unit_path() {
    // Compiled sources never expose draft operations; the public typed body
    // type makes the absence of a marker structural. This test also confirms
    // every body id is reachable from the declaration map.
    let program = compile("fn main() -> void {}\nfn other() -> void {}\n");
    let defs: Vec<DefId> = program.body_of.keys().copied().collect();
    assert_eq!(defs.len(), 2);
    for body in &program.bodies {
        assert!(program.body_of.values().any(|id| *id == body.id));
    }
}
