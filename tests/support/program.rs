//! Shared assertions for tests that compile MIR fixtures.

use std::collections::BTreeMap;

use some_lang::analysis::{
    prepare_body_shape, AnalysisLimits, PreparedBodyShapeTable, RoleAllocator,
};
use some_lang::diagnostic::{Diagnostic, DiagnosticCode};
use some_lang::driver::{
    check_main, compile_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::ids::BodyId;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, ObservedValue};

pub fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected {name} to compile, got {diagnostics:?}"))
}

pub fn checked(name: &str, source: &str) -> CheckedProgram {
    check_main(compile(name, source), &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected {name} to check, got {diagnostics:?}"))
}

pub fn run(name: &str, source: &str) -> Vec<u8> {
    match execute_checked(&checked(name, source), ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected {name} to return, got {other:?}"),
    }
}

pub fn capability_rejection(name: &str, source: &str) -> Vec<Diagnostic> {
    let diagnostics = check_main(compile(name, source), &AnalysisLimits::default())
        .err()
        .unwrap_or_else(|| panic!("expected {name} to fail with a capability rejection"));
    assert_capability(name, &diagnostics);
    diagnostics
}

pub fn assert_capability(name: &str, diagnostics: &[Diagnostic]) {
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Capability(_))),
        "expected {name} to fail with a capability diagnostic, got {diagnostics:?}"
    );
}

pub fn returned(outcome: ExecutionOutcome) -> ObservedValue {
    match outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

pub fn body_id(program: &CompiledProgram, name: &str) -> BodyId {
    let value = program
        .definitions
        .value(name)
        .unwrap_or_else(|| panic!("missing value {name}"));
    *program
        .body_of
        .get(&value.def_id)
        .unwrap_or_else(|| panic!("missing body for {name}"))
}

pub fn prepare_all(program: &CompiledProgram) -> PreparedBodyShapeTable {
    let declared: BTreeMap<_, _> = program
        .body_of
        .iter()
        .filter_map(|(definition, body)| {
            program
                .definitions
                .signature_for(*definition)
                .map(|sig| (*body, sig.id))
        })
        .collect();
    let bodies: BTreeMap<_, _> = program.bodies.iter().map(|body| (body.id, body)).collect();
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    for (id, body) in bodies {
        let adjusted = declared
            .get(&id)
            .filter(|&&signature| signature != body.signature)
            .map(|&signature| {
                let mut adjusted = body.clone();
                adjusted.signature = signature;
                adjusted
            });
        prepared.insert(
            prepare_body_shape(
                adjusted.as_ref().unwrap_or(body),
                &program.types,
                &program.definitions,
                &mut allocator,
            )
            .expect("prepare body"),
        );
    }
    prepared
}

/// Inspect the final concrete state of a checked execution, including its C host output.
pub fn inspect<T>(
    program: &CheckedProgram,
    finish: impl FnOnce(&some_lang::runtime::Machine) -> T,
) -> (ExecutionOutcome, T) {
    let mut finish = Some(finish);
    let mut state = None;
    let outcome = some_lang::driver::execute_checked_with_observer(
        program,
        ExecutionLimits::unlimited(),
        |machine, result| {
            if result.is_some() {
                state = Some(finish.take().unwrap()(machine));
            }
        },
    );
    let state =
        state.unwrap_or_else(|| panic!("execution failed before entering MIR: {outcome:?}"));
    (outcome, state)
}

pub fn live_values(machine: &some_lang::runtime::Machine) -> Vec<ObservedValue> {
    machine
        .storage()
        .iter_cells()
        .filter(|(cell, _)| machine.storage().is_live(*cell))
        .map(|(cell, _)| machine.storage().observe(cell))
        .filter(|value| !matches!(value, ObservedValue::Vacant))
        .collect()
}
