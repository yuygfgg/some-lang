//! Runtime regression coverage for registry-driven intrinsic dispatch.
//!
//! The concrete machine must select intrinsic behavior from
//! `CallTarget::Intrinsic(IntrinsicId)` and the runtime registry. These cases
//! deliberately use ambiguous destination and argument shapes so a type-shape
//! heuristic would choose a different operation (or abort) than the id.

mod support;

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{
    check_main, compile_source, execute_checked, intrinsic_registry, CheckedProgram,
    CompiledProgram, EXIT_SUCCESS,
};
use some_lang::ids::{BodyId, CallSiteId, IntrinsicId, TypeDefId};
use some_lang::mir::{BodyKind, CallTarget, Operand};
use some_lang::runtime::{
    AbortReasonKind, ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, RuntimeLayouts,
    RuntimePrelude, RuntimeProgram, TraceEventKind, UnsupportedFeature,
};
use some_lang::types::prelude::IntrinsicKind;
use some_lang::types::IntType;

use support::mir_builder::{value_argument, ProgramBuilder};
use support::prelude::{intrinsic_id, unregistered_intrinsic_id};

type Registry = BTreeMap<IntrinsicId, IntrinsicKind>;

fn compile(text: &str) -> CompiledProgram {
    compile_source("regression_runtime_intrinsics.lang", text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"))
}

fn checked(text: &str) -> CheckedProgram {
    let program = compile(text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn output_of(outcome: ExecutionOutcome) -> Vec<u8> {
    match outcome {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-runtime-intrinsic-{}-{ordinal}.lang",
            std::process::id()
        ));
        std::fs::write(&path, contents).expect("write temporary source");
        Self { path }
    }
}

impl Drop for TempSource {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

fn run_cli_source(contents: &str) -> Output {
    let source = TempSource::new(contents);
    Command::new(env!("CARGO_BIN_EXE_some-lang"))
        .arg("run")
        .arg(&source.path)
        .output()
        .expect("spawn some-lang run")
}

fn registry(entries: &[(IntrinsicId, IntrinsicKind)]) -> Registry {
    entries.iter().copied().collect()
}

fn run_intrinsic_call(
    id: IntrinsicId,
    registry: Registry,
    destination_never: bool,
    make_argument: impl FnOnce(&mut ProgramBuilder) -> Option<Operand>,
) -> ExecutionOutcome {
    let mut builder = ProgramBuilder::new();
    let u8_ty = builder.types_mut().u8();
    let void_ty = builder.void_type();
    let never_ty = builder.types_mut().never();
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let destination_ty = if destination_never { never_ty } else { void_ty };
    let argument = make_argument(&mut builder);
    let body_id = {
        let mut body = builder.body_builder(signature, BodyKind::Function);
        let scope = body.root_scope();
        let _return_local = body.return_local(void_ty, scope);
        let destination = body.temporary(destination_ty, scope);
        let destination = body.direct_place(destination);
        let call_block = body.block();
        let continuation = body.block();
        body.set_current(call_block);
        let arguments = argument.into_iter().map(value_argument).collect();
        body.call(
            CallSiteId::from_u32(0),
            CallTarget::Intrinsic(id),
            arguments,
            destination,
            continuation,
        );
        body.set_current(continuation);
        body.return_();
        let finished = body.finish();
        let body_id = finished.id;
        builder.add_body(finished);
        body_id
    };
    let program = builder.finish();
    let runtime = RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    )
    .with_intrinsics(registry)
    .with_prelude(RuntimePrelude {
        u8_type: Some(u8_ty),
        ..RuntimePrelude::default()
    });
    Machine::new(&runtime, ExecutionLimits::unlimited()).execute(body_id)
}

fn run_array_intrinsic_call(array: IntrinsicId, registry: Registry) -> ExecutionOutcome {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let array_ty = builder.nominal_type(TypeDefId::from_u32(0), vec![i64_ty]);
    let signature = builder.register_signature(Vec::new(), array_ty, BodyKind::Function);
    let body_id = {
        let mut body = builder.body_builder(signature, BodyKind::Function);
        let scope = body.root_scope();
        let return_local = body.return_local(array_ty, scope);
        let return_place = body.direct_place(return_local);
        let destination = body.temporary(array_ty, scope);
        let destination_place = body.direct_place(destination);
        body.block();
        body.emit_storage_live(return_local);
        body.emit_storage_live(destination);
        let call_block = body.current_block().expect("setup block");
        let continuation = body.block();
        body.set_current(call_block);
        body.call_with_type_args(
            CallSiteId::from_u32(0),
            CallTarget::Intrinsic(array),
            Vec::new(),
            destination_place,
            continuation,
            vec![i64_ty],
        );
        body.set_current(continuation);
        body.emit_move(destination_place, return_place);
        body.return_();
        let finished = body.finish();
        let body_id = finished.id;
        builder.add_body(finished);
        body_id
    };
    let program = builder.finish();
    let runtime = RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    )
    .with_intrinsics(registry);
    Machine::new(&runtime, ExecutionLimits::unlimited()).execute(body_id)
}

fn unsupported(output: ExecutionOutcome) -> Vec<u8> {
    match output {
        ExecutionOutcome::Unsupported {
            feature: UnsupportedFeature::Intrinsic,
            output,
            ..
        } => output,
        other => panic!("expected structured intrinsic Unsupported, got {other:?}"),
    }
}

#[test]
fn print_and_print_i64_dispatch_by_id_not_destination_shape() {
    let program = compile("fn main() -> void {}\n");
    let print = intrinsic_id(&program.definitions, "print");
    let print_i64 = intrinsic_id(&program.definitions, "print_i64");

    // Both calls use a `never` destination. A destination-type heuristic would
    // classify these as `abort`.
    let print_outcome = run_intrinsic_call(
        print,
        registry(&[(print, IntrinsicKind::Print)]),
        true,
        |builder| Some(Operand::Constant(builder.byte_string_constant(b"hello"))),
    );
    assert_eq!(output_of(print_outcome), b"hello");

    let i64_outcome = run_intrinsic_call(
        print_i64,
        registry(&[(print_i64, IntrinsicKind::PrintI64)]),
        true,
        |builder| {
            let i64_ty = builder.integer_type(IntType::I64);
            Some(Operand::Constant(builder.int_constant(i64_ty, 42)))
        },
    );
    assert_eq!(output_of(i64_outcome), b"42");
}

#[test]
fn explicit_registry_kind_wins_over_prelude_metadata() {
    let program = compile("fn main() -> void {}\n");
    let print = intrinsic_id(&program.definitions, "print");
    let print_i64 = intrinsic_id(&program.definitions, "print_i64");

    let as_i64 = run_intrinsic_call(
        print,
        registry(&[(print, IntrinsicKind::PrintI64)]),
        true,
        |builder| {
            let i64_ty = builder.integer_type(IntType::I64);
            Some(Operand::Constant(builder.int_constant(i64_ty, 9)))
        },
    );
    assert_eq!(output_of(as_i64), b"9");

    let as_text = run_intrinsic_call(
        print_i64,
        registry(&[(print_i64, IntrinsicKind::Print)]),
        true,
        |builder| Some(Operand::Constant(builder.byte_string_constant(b"text"))),
    );
    assert_eq!(output_of(as_text), b"text");
}

#[test]
fn unregistered_and_deferred_intrinsic_ids_are_structured_unsupported() {
    let program = compile("fn main() -> void {}\n");
    let print = intrinsic_id(&program.definitions, "print");
    let print_i64 = intrinsic_id(&program.definitions, "print_i64");
    let unknown = unregistered_intrinsic_id(&program.definitions);

    // A byte-string argument would make the old shape heuristic print.
    let unknown_output = unsupported(run_intrinsic_call(
        unknown,
        registry(&[(print, IntrinsicKind::Print)]),
        false,
        |builder| {
            Some(Operand::Constant(
                builder.byte_string_constant(b"must not print"),
            ))
        },
    ));
    assert!(unknown_output.is_empty());

    // A registered id missing from an explicitly built registry is also
    // unregistered for that runtime.
    let strict_output = unsupported(run_intrinsic_call(
        print,
        registry(&[(print_i64, IntrinsicKind::PrintI64)]),
        true,
        |builder| {
            Some(Operand::Constant(
                builder.byte_string_constant(b"must not print"),
            ))
        },
    ));
    assert!(strict_output.is_empty());

    // A registered matrix constructor reports a structured malformed-call
    // error when the call supplies no matrix arguments at all. It must not be
    // disguised as an unsupported feature.
    let matrix = intrinsic_id(&program.definitions, "matrix_from_values");
    match run_intrinsic_call(
        matrix,
        registry(&[(matrix, IntrinsicKind::MatrixFromValues)]),
        false,
        |_| None,
    ) {
        ExecutionOutcome::RuntimeError { error, .. } => {
            assert_eq!(
                error.kind,
                some_lang::runtime::RuntimeErrorKind::TypeMismatch
            );
        }
        other => panic!("expected a malformed-call runtime error, got {other:?}"),
    }
}

#[test]
fn array_intrinsic_is_supported_by_registry_id() {
    let program = compile("fn main() -> void {}\n");
    let array = intrinsic_id(&program.definitions, "array");

    let outcome = run_array_intrinsic_call(array, registry(&[(array, IntrinsicKind::Array)]));
    match outcome {
        ExecutionOutcome::Returned {
            value: ObservedValue::Array {
                capacity, elements, ..
            },
            ..
        } => {
            assert_eq!(capacity, 0);
            assert!(elements.is_empty());
        }
        other => panic!("expected array construction to return normally, got {other:?}"),
    }
}

#[test]
fn source_level_parse_i64_runs_through_the_driver() {
    let source = "fn main() -> void {\n\
                      let parsed = parse_i64(\"12\");\n\
                      match (parsed) {\n\
                          Result::Ok(value) => { print_i64(value); },\n\
                          Result::Err(error) => { drop error; abort(); },\n\
                      }\n\
                  }\n";
    let checked = checked(source);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert_eq!(output_of(outcome), b"12");
}

fn parse_i64_match_source(literal: &str) -> String {
    format!(
        "fn main() -> void {{\n\
             let parsed = parse_i64(\"{literal}\");\n\
             match (parsed) {{\n\
                 Result::Ok(value) => {{ print_i64(value); }},\n\
                 Result::Err(error) => {{ drop error; print_i64(-1); }},\n\
             }}\n\
         }}\n"
    )
}

fn assert_cli_run(literal: &str, expected_stdout: &[u8]) {
    let output = run_cli_source(&parse_i64_match_source(literal));
    assert_eq!(
        output.status.code(),
        Some(EXIT_SUCCESS),
        "parse_i64({literal:?}) stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        output.stdout, expected_stdout,
        "parse_i64({literal:?}) stdout"
    );
}

#[test]
fn cli_parse_i64_ok_and_err_paths_print_and_exit_zero() {
    assert_cli_run("12", b"12");
    assert_cli_run("not a number", b"-1");
}

#[test]
fn cli_parse_i64_out_of_range_invalid_and_empty_are_err() {
    assert_cli_run("9223372036854775808", b"-1");
    assert_cli_run("-9223372036854775809", b"-1");
    assert_cli_run("12x", b"-1");
    assert_cli_run("", b"-1");
}

#[test]
fn abort_intrinsic_dispatches_by_id_and_preserves_prior_output_without_cleanup() {
    let definitions = compile("fn main() -> void {}\n").definitions;
    let print = intrinsic_id(&definitions, "print");
    let abort = intrinsic_id(&definitions, "abort");

    let mut builder = ProgramBuilder::new();
    let u8_ty = builder.types_mut().u8();
    let void_ty = builder.void_type();
    let i64_ty = builder.integer_type(IntType::I64);
    let never_ty = builder.types_mut().never();
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let text = builder.byte_string_constant(b"before abort");
    let one = builder.int_constant(i64_ty, 1);
    let body_id = {
        let mut body = builder.body_builder(signature, BodyKind::Function);
        let scope = body.root_scope();
        let _return_local = body.return_local(void_ty, scope);
        let x = body.binding(i64_ty, scope);
        let x_place = body.direct_place(x);
        let print_destination = body.temporary(never_ty, scope);
        let print_destination = body.direct_place(print_destination);
        let abort_destination = body.temporary(never_ty, scope);
        let abort_destination = body.direct_place(abort_destination);
        let call_block = body.block();
        let after_print = body.block();
        let after_abort = body.block();
        body.set_current(call_block);
        body.emit_storage_live(x);
        body.emit_constant(one, x_place);
        body.call(
            CallSiteId::from_u32(0),
            CallTarget::Intrinsic(print),
            vec![value_argument(Operand::Constant(text))],
            print_destination,
            after_print,
        );
        body.set_current(after_print);
        body.call(
            CallSiteId::from_u32(1),
            CallTarget::Intrinsic(abort),
            Vec::new(),
            abort_destination,
            after_abort,
        );
        body.set_current(after_abort);
        body.return_();
        let finished = body.finish();
        let body_id = finished.id;
        builder.add_body(finished);
        body_id
    };
    let program = builder.finish();
    let runtime = RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    )
    .with_intrinsics(registry(&[
        (print, IntrinsicKind::Print),
        (abort, IntrinsicKind::Abort),
    ]))
    .with_prelude(RuntimePrelude {
        u8_type: Some(u8_ty),
        ..RuntimePrelude::default()
    });
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    match outcome {
        ExecutionOutcome::Aborted { reason, output, .. } => {
            assert_eq!(reason.kind, AbortReasonKind::SourceAbort);
            assert_eq!(output, b"before abort");
        }
        other => panic!("expected source abort, got {other:?}"),
    }
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 0);
    assert_eq!(machine.trace().count(TraceEventKind::StorageDead), 0);
}

#[test]
fn driver_registry_covers_every_registered_intrinsic_and_is_deterministic() {
    let program = compile("fn main() -> void { print(\"registry\"); }\n");
    let definitions = &program.definitions;
    let first = intrinsic_registry(definitions);
    let second = intrinsic_registry(definitions);

    assert_eq!(first, second);
    assert_eq!(first.len(), definitions.intrinsics().len());
    for intrinsic in definitions.intrinsics() {
        assert_eq!(
            first.get(&intrinsic.id),
            Some(&intrinsic.intrinsic_kind),
            "registry missing or mismatching {}",
            intrinsic.name
        );
    }

    for (name, kind) in [
        ("print", IntrinsicKind::Print),
        ("print_i64", IntrinsicKind::PrintI64),
        ("abort", IntrinsicKind::Abort),
        ("array", IntrinsicKind::Array),
        ("parse_i64", IntrinsicKind::ParseI64),
    ] {
        let definition = definitions
            .intrinsics()
            .iter()
            .find(|intrinsic| intrinsic.name == name)
            .unwrap_or_else(|| panic!("missing intrinsic {name}"));
        assert_eq!(first.get(&definition.id), Some(&kind), "kind for {name}");
    }
}

#[test]
fn source_prints_and_abort_run_through_the_built_registry_deterministically() {
    let source = "fn main() -> void {\n\
                      print(\"a\");\n\
                      print_i64(-7);\n\
                      print(\"\\n\");\n\
                  }\n";
    let first = checked(source);
    let first_outcome = execute_checked(&first, ExecutionLimits::unlimited());
    let first_output = output_of(first_outcome);
    let second = checked(source);
    let second_outcome = execute_checked(&second, ExecutionLimits::unlimited());
    let second_output = output_of(second_outcome);

    assert_eq!(first_output, b"a-7\n");
    assert_eq!(first_output, second_output);

    let abort_source = "fn main() -> void {\n\
                            print(\"before abort\");\n\
                            abort();\n\
                        }\n";
    let outcome = execute_checked(&checked(abort_source), ExecutionLimits::unlimited());
    match outcome {
        ExecutionOutcome::Aborted { reason, output, .. } => {
            assert_eq!(reason.kind, AbortReasonKind::SourceAbort);
            assert_eq!(output, b"before abort");
        }
        other => panic!("expected source abort, got {other:?}"),
    }
}

#[test]
fn existing_source_body_ids_still_execute_after_registry_changes() {
    let program = compile("fn main() -> void { print(\"ok\"); }\n");
    let definition = program
        .definitions
        .value("main")
        .expect("main definition")
        .def_id;
    let main: BodyId = *program.body_of.get(&definition).expect("main body");
    let runtime = some_lang::driver::build_runtime_program(&program);
    assert!(!runtime.intrinsics().is_empty());
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    assert_eq!(output_of(outcome), b"ok");
}
