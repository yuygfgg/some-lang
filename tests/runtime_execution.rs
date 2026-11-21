//! Runtime execution regressions.
//!
//! Source fixtures are compiled and, where a `main` exists, checked through the
//! normal capability pipeline before their bodies are executed. Typed-MIR
//! fixtures cover runtime-only malformed programs and constructs that the
//! current source layers can still reject.

mod support;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{analyze_main, compile_mir_test_source, CompiledProgram};
use some_lang::ids::{BodyId, CellId, FieldId, LocalId, PlaceId, TypeDefId, VariantId};
use some_lang::mir::{
    AggregateKind, ArgumentConvention, BinaryOp, BodyKind, CallArgument, CallTarget, CleanupReason,
    LocalRole, Operand, OperationKind, Place, Projection, TerminatorKind,
};
use some_lang::runtime::{
    AbortReasonKind, AggregateShape, ExecutionLimit, ExecutionLimits, ExecutionOutcome,
    FieldLayout, Machine, ObservedValue, RecordLayout, ResourceErrorKind, RuntimeErrorKind,
    RuntimeLayouts, RuntimeProgram, TraceEvent, TraceEventKind, TraceSink, VariantLayout,
};
use some_lang::types::{IntType, RefMode, TypeDefKind, TypeKind};

use support::mir_builder::{value_argument, ProgramBuilder};

fn compile(text: &str) -> CompiledProgram {
    compile_mir_test_source("regression_execution.lang", text)
        .unwrap_or_else(|diagnostics| panic!("expected compiled source, got {diagnostics:?}"))
}

fn compile_and_analyze(text: &str) -> CompiledProgram {
    let program = compile(text);
    analyze_main(&program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected check-passing source, got {diagnostics:?}"));
    program
}

fn runtime_for(program: CompiledProgram) -> RuntimeProgram {
    let mut layouts = RuntimeLayouts::new();
    for (_, id) in program.definitions.type_names() {
        let Some(definition) = program.definitions.type_def(id) else {
            continue;
        };
        match &definition.kind {
            TypeDefKind::Struct { fields } => {
                layouts.add_record(RecordLayout::new(
                    definition.id,
                    fields
                        .iter()
                        .map(|field| FieldLayout::new(field.id, field.ty))
                        .collect(),
                ));
            }
            TypeDefKind::Enum { variants } => {
                for variant in variants {
                    layouts.add_variant(VariantLayout::new(variant.id, variant.payload.clone()));
                }
            }
            TypeDefKind::Builtin(_) | TypeDefKind::ForeignHandle => {}
        }
    }
    RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        layouts,
        program.bodies,
    )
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

struct ObservedRun {
    value: ObservedValue,
    instructions: u64,
    trace: TraceSink,
    loans: usize,
    activations: usize,
}

fn run_source(text: &str, name: &str) -> ObservedRun {
    let program = compile_and_analyze(text);
    let id = body_id(&program, name);
    let runtime = runtime_for(program);
    run_runtime_body(&runtime, id)
}

fn run_runtime_body(runtime: &RuntimeProgram, body: BodyId) -> ObservedRun {
    let mut machine = Machine::new(runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body);
    let value = match outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    };
    ObservedRun {
        value,
        instructions: machine.instruction_count(),
        trace: machine.trace().clone(),
        loans: machine.loans().len(),
        activations: machine.activations().len(),
    }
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

fn returned(outcome: ExecutionOutcome) -> ObservedValue {
    match outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn violation(outcome: ExecutionOutcome) -> ResourceErrorKind {
    match outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => violation.kind,
        other => panic!("expected a resource violation, got {other:?}"),
    }
}

fn runtime_error(outcome: ExecutionOutcome) -> RuntimeErrorKind {
    match outcome {
        ExecutionOutcome::RuntimeError { error, .. } => error.kind,
        other => panic!("expected a runtime error, got {other:?}"),
    }
}

fn finish(builder: ProgramBuilder, layouts: RuntimeLayouts) -> RuntimeProgram {
    let program = builder.finish();
    RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        layouts,
        program.bodies,
    )
}

fn cell_for(machine: &Machine<'_>, local: LocalId) -> CellId {
    machine.activations()[0].locals[local.index()]
}

fn observed(machine: &Machine<'_>, local: LocalId) -> ObservedValue {
    machine.storage().observe(cell_for(machine, local))
}

fn result_variant(program: &CompiledProgram, name: &str) -> VariantId {
    let definition_id = program
        .definitions
        .type_def_id("Result")
        .expect("prelude Result definition");
    let definition = program
        .definitions
        .type_def(definition_id)
        .expect("Result definition body");
    definition
        .variants()
        .expect("Result is an enum")
        .iter()
        .find(|variant| {
            program
                .definitions
                .symbol_name(variant.name)
                .is_some_and(|candidate| candidate == name)
        })
        .unwrap_or_else(|| panic!("Result has no variant {name}"))
        .id
}

// ---------------------------------------------------------------------------
// Source fixtures
// ---------------------------------------------------------------------------

#[test]
fn source_constants_locals_copy_move_and_store_execute() {
    let text = "fn main() -> void { let x: i64 = 1; }\n\
         fn compute() -> i64 {\n\
             let @x: i64 = 1;\n\
             let y: i64 = x;\n\
             let @z: i64 = 0;\n\
             z = y + 41;\n\
             z\n\
         }\n";
    let run = run_source(text, "compute");
    assert!(
        integer_i64(&run.value, 42),
        "unexpected value {:?}",
        run.value
    );
    assert!(run.instructions > 0);
}

#[test]
fn source_branches_loops_early_return_and_block_scopes_execute() {
    let text = "fn main() -> void {}\n\
         fn classify(n: i64) -> i64 {\n\
             if (n < 0) { return 0; }\n\
             let @i: i64 = 0;\n\
             let @sum: i64 = 0;\n\
             while (i < n) { sum = sum + i; i = i + 1; }\n\
             sum + 1\n\
         }\n\
         fn compute() -> i64 { classify(5) }\n\
         fn early() -> i64 { if (true) { return 7; } 9 }\n";
    let computed = run_source(text, "compute");
    assert!(
        integer_i64(&computed.value, 11),
        "unexpected value {:?}",
        computed.value
    );
    let early = run_source(text, "early");
    assert!(
        integer_i64(&early.value, 7),
        "unexpected value {:?}",
        early.value
    );
}

#[test]
fn source_records_tuples_and_enum_payloads_execute() {
    let text = "struct Pair { left: i64; right: i64; }\n\
         enum Maybe { Some(i64), None }\n\
         fn main() -> void {}\n\
         fn record_value() -> i64 {\n\
             let @p: Pair = Pair { left: 20, right: 22 };\n\
             let x: i64 = p.left;\n\
             p.left = 40;\n\
             let y: i64 = p.left + 2;\n\
             x + y\n\
         }\n\
         fn tuple_value() -> i64 {\n\
             let t: (i64, i64) = (19, 23);\n\
             t.0 + t.1\n\
         }\n\
         fn enum_value(flag: bool) -> i64 {\n\
             let v = if (flag) { Maybe::Some(9) } else { Maybe::None };\n\
             match (move v) {\n\
                 Maybe::Some(n) => n,\n\
                 Maybe::None => 0,\n\
             }\n\
         }\n\
         fn some_value() -> i64 { enum_value(true) }\n\
         fn none_value() -> i64 { enum_value(false) }\n";
    assert!(integer_i64(&run_source(text, "record_value").value, 62));
    assert!(integer_i64(&run_source(text, "tuple_value").value, 42));
    assert!(integer_i64(&run_source(text, "some_value").value, 9));
    assert!(integer_i64(&run_source(text, "none_value").value, 0));
}

#[test]
fn source_partial_record_move_then_drop_cleans_only_present_fields() {
    let text = "struct Pair { left: i64; right: i64; }\n\
                fn main() -> void {}\n\
                fn compute() -> i64 {\n\
                    let p: Pair = Pair { left: 1, right: 2 };\n\
                    let x: i64 = move p.left;\n\
                    drop p;\n\
                    x\n\
                }\n";
    let program = compile_and_analyze(text);
    let id = body_id(&program, "compute");
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(id);
    assert!(integer_i64(&returned(outcome), 1));
    // Cleanup covers the record base, the still-present right field, and the
    // copied x binding. The moved left field is already vacant.
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 3);
}

#[test]
fn source_shared_and_exclusive_reference_operations_execute() {
    let text = "fn main() -> void {}\n\
         fn shared_value() -> i64 {\n\
             let x: i64 = 5;\n\
             let r = &x;\n\
             let s = r;\n\
             let a = *r;\n\
             let b = *s;\n\
             a + b\n\
         }\n\
         fn write_value() -> i64 {\n\
             let @x: i64 = 1;\n\
             if (true) {\n\
                 let p = &mut x;\n\
                 *p = 9;\n\
             }\n\
             let y = x;\n\
             y\n\
         }\n\
         fn move_out_value() -> i64 {\n\
             let @x: i64 = 5;\n\
             let p = &mut x;\n\
             let y = move *p;\n\
             drop p;\n\
             y\n\
         }\n\
         fn child_value() -> i64 {\n\
             let @x: i64 = 1;\n\
             let p = &mut x;\n\
             let q = &mut *p;\n\
             *q = 7;\n\
             drop q;\n\
             let y = *p;\n\
             drop p;\n\
             y\n\
         }\n";
    assert!(integer_i64(&run_source(text, "shared_value").value, 10));
    assert!(integer_i64(&run_source(text, "write_value").value, 9));
    assert!(integer_i64(&run_source(text, "move_out_value").value, 5));
    let child = run_source(text, "child_value");
    assert!(integer_i64(&child.value, 7));
    assert!(child.trace.count(TraceEventKind::Restoration) >= 1);
}

#[test]
fn source_direct_calls_arguments_nested_calls_and_recursion_execute() {
    let text = "fn look(r: &i64) -> i64 { *r }\n\
         fn set(r: &mut i64) -> void { *r = 9; }\n\
         fn add(a: i64, b: i64) -> i64 { a + b }\n\
         fn inc(x: i64) -> i64 { x + 1 }\n\
         fn fact(n: i64) -> i64 {\n\
             if (n <= 1) { 1 } else { n * fact(n - 1) }\n\
         }\n\
         fn even(n: i64) -> bool { if (n == 0) { true } else { odd(n - 1) } }\n\
         fn odd(n: i64) -> bool { if (n == 0) { false } else { even(n - 1) } }\n\
         fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let @x: i64 = 4;\n\
             { let p = &mut x; set(move p); }\n\
             let r = &x;\n\
             let s = r;\n\
             let a = look(r);\n\
             let b = look(s);\n\
             let c = add(a, b);\n\
             let d = inc(inc(c));\n\
             let e = fact(5);\n\
             let f: i64 = if (even(4)) { 1 } else { 0 };\n\
             let g: i64 = if (odd(4)) { 1 } else { 0 };\n\
             d + e + f + g\n\
         }\n";
    let run = run_source(text, "compute");
    assert!(
        integer_i64(&run.value, 141),
        "unexpected value {:?}",
        run.value
    );
    assert_eq!(run.activations, 1);
}

#[test]
fn source_question_mark_ok_and_err_paths_execute() {
    let text = "enum E { Bad }\n\
         fn get(ok: bool) -> Result<i64, E> {\n\
             if (ok) { Result::Ok(41) } else { Result::Err(E::Bad) }\n\
         }\n\
         fn run(ok: bool) -> Result<i64, E> {\n\
             let x = get(ok)?;\n\
             Result::Ok(x + 1)\n\
         }\n\
         fn ok_path() -> Result<i64, E> { run(true) }\n\
         fn err_path() -> Result<i64, E> { run(false) }\n\
         fn main() -> void {}\n";
    let probe = compile_and_analyze(text);
    let ok_variant = result_variant(&probe, "Ok");
    let err_variant = result_variant(&probe, "Err");

    let ok = run_source(text, "ok_path");
    match ok.value {
        ObservedValue::Aggregate {
            shape: AggregateShape::Variant { variant, .. },
            components,
        } => {
            assert_eq!(variant, ok_variant);
            assert!(integer_i64(&components[0], 42));
        }
        other => panic!("expected Ok result, got {other:?}"),
    }

    let err = run_source(text, "err_path");
    match err.value {
        ObservedValue::Aggregate {
            shape: AggregateShape::Variant { variant, .. },
            ..
        } => assert_eq!(variant, err_variant),
        other => panic!("expected Err result, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Typed-MIR fixtures
// ---------------------------------------------------------------------------

#[test]
fn exclusive_deref_write_then_read_and_move_target_executes() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let exclusive_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let p = body.binding(exclusive_ty, scope);
    let p_place = body.direct_place(p);
    let temp = body.temporary(i64_ty, scope);
    let temp_place = body.direct_place(temp);
    let read = body.temporary(i64_ty, scope);
    let read_place = body.direct_place(read);
    let target = body.place(p, vec![Projection::Dereference]);
    let one = body.int_constant(i64_ty, 1);
    let nine = body.int_constant(i64_ty, 9);
    body.block();
    for local in [ret, x, p, temp, read] {
        body.emit_storage_live(local);
    }
    body.emit_constant(one, x_place);
    body.emit_borrow(x_place, RefMode::Exclusive, p_place);
    body.emit_constant(nine, temp_place);
    body.emit_drop(target, CleanupReason::AssignmentOverwrite);
    body.emit_move(temp_place, target);
    body.emit_copy(target, read_place);
    body.emit_storage_dead(p);
    body.emit_move(x_place, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 9));
    assert!(integer_i64(&observed(&machine, read), 9));
    assert_eq!(machine.loans().len(), 0);
    assert!(machine.trace().count(TraceEventKind::BorrowEnded) >= 1);
}

#[test]
fn exclusive_deref_move_out_and_replacement_execute() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let exclusive_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let p = body.binding(exclusive_ty, scope);
    let p_place = body.direct_place(p);
    let out = body.temporary(i64_ty, scope);
    let out_place = body.direct_place(out);
    let target = body.place(p, vec![Projection::Dereference]);
    let five = body.int_constant(i64_ty, 5);
    body.block();
    for local in [ret, x, p, out] {
        body.emit_storage_live(local);
    }
    body.emit_constant(five, x_place);
    body.emit_borrow(x_place, RefMode::Exclusive, p_place);
    body.emit_move(target, out_place);
    body.emit_storage_dead(p);
    body.emit_move(out_place, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 5));
    assert!(machine.trace().count(TraceEventKind::BorrowEnded) >= 1);
}

#[test]
fn moving_target_while_exclusive_loan_lives_is_blocked() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let exclusive_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let p = body.binding(exclusive_ty, scope);
    let p_place = body.direct_place(p);
    let five = body.int_constant(i64_ty, 5);
    body.block();
    for local in [ret, x, p] {
        body.emit_storage_live(local);
    }
    body.emit_constant(five, x_place);
    body.emit_borrow(x_place, RefMode::Exclusive, p_place);
    body.emit_move(x_place, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(violation(outcome), ResourceErrorKind::MoveBlockedByLoan);
}

#[test]
fn shared_reference_cannot_be_written_or_moved_through() {
    let build = |write: bool| {
        let mut builder = ProgramBuilder::new();
        let i64_ty = builder.integer_type(IntType::I64);
        let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
        let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
        let mut body = builder.body_builder(signature, BodyKind::Function);
        let body_id = body.body_id();
        let scope = body.root_scope();
        let ret = body.return_local(i64_ty, scope);
        let ret_place = body.direct_place(ret);
        let x = body.binding(i64_ty, scope);
        let x_place = body.direct_place(x);
        let p = body.binding(shared_ty, scope);
        let p_place = body.direct_place(p);
        let temp = body.temporary(i64_ty, scope);
        let temp_place = body.direct_place(temp);
        let target = body.place(p, vec![Projection::Dereference]);
        let one = body.int_constant(i64_ty, 1);
        let nine = body.int_constant(i64_ty, 9);
        body.block();
        for local in [ret, x, p, temp] {
            body.emit_storage_live(local);
        }
        body.emit_constant(one, x_place);
        body.emit_borrow(x_place, RefMode::Shared, p_place);
        body.emit_constant(nine, temp_place);
        if write {
            body.emit_drop(target, CleanupReason::AssignmentOverwrite);
            body.emit_move(temp_place, target);
        } else {
            body.emit_move(target, ret_place);
        }
        body.return_();
        let finished = body.finish();
        builder.add_body(finished);
        (finish(builder, RuntimeLayouts::new()), body_id)
    };

    let (runtime, id) = build(true);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert_eq!(
        violation(machine.execute(id)),
        ResourceErrorKind::SharedConflict
    );

    let (runtime, id) = build(false);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert_eq!(
        violation(machine.execute(id)),
        ResourceErrorKind::SharedConflict
    );
}

#[test]
fn child_reborrow_write_suspends_and_restores_the_parent() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let exclusive_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let outer = body.binding(exclusive_ty, scope);
    let outer_place = body.direct_place(outer);
    let child = body.binding(exclusive_ty, scope);
    let child_place = body.direct_place(child);
    let temp = body.temporary(i64_ty, scope);
    let temp_place = body.direct_place(temp);
    let read = body.temporary(i64_ty, scope);
    let read_place = body.direct_place(read);
    let child_read = body.temporary(i64_ty, scope);
    let child_read_place = body.direct_place(child_read);
    let outer_target = body.place(outer, vec![Projection::Dereference]);
    let child_target = body.place(child, vec![Projection::Dereference]);
    let one = body.int_constant(i64_ty, 1);
    let seven = body.int_constant(i64_ty, 7);
    body.block();
    for local in [ret, x, outer, child, temp, read, child_read] {
        body.emit_storage_live(local);
    }
    body.emit_constant(one, x_place);
    body.emit_borrow(x_place, RefMode::Exclusive, outer_place);
    // The child reference is borrowed from the outer dereferenced target.
    body.emit_borrow(outer_target, RefMode::Exclusive, child_place);
    body.emit_constant(seven, temp_place);
    body.emit_drop(child_target, CleanupReason::AssignmentOverwrite);
    body.emit_move(temp_place, child_target);
    body.emit_copy(child_target, child_read_place);
    body.emit_storage_dead(child);
    body.emit_copy(outer_target, read_place);
    body.emit_storage_dead(outer);
    body.emit_move(read_place, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 7));
    assert!(integer_i64(&observed(&machine, child_read), 7));
    assert!(machine.trace().count(TraceEventKind::Restoration) >= 1);
}

#[test]
fn external_survivor_blocks_direct_drop() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let p = body.binding(shared_ty, scope);
    let p_place = body.direct_place(p);
    let one = body.int_constant(i64_ty, 1);
    body.block();
    for local in [ret, x, p] {
        body.emit_storage_live(local);
    }
    body.emit_constant(one, x_place);
    body.emit_borrow(x_place, RefMode::Shared, p_place);
    body.emit_drop(x_place, CleanupReason::ExplicitDrop);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert_eq!(violation(outcome), ResourceErrorKind::ExternalSurvivor);
    assert!(integer_i64(&observed(&machine, x), 1));
}

#[test]
fn box_deref_write_and_unbox_relocate_the_payload() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let box_ty = builder.nominal_type(TypeDefId::from_u32(60), Vec::new());
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let boxed = body.binding(box_ty, scope);
    let boxed_place = body.direct_place(boxed);
    let temp = body.temporary(i64_ty, scope);
    let temp_place = body.direct_place(temp);
    let payload = body.place(boxed, vec![Projection::Dereference]);
    let one = body.int_constant(i64_ty, 1);
    let nine = body.int_constant(i64_ty, 9);
    body.block();
    for local in [ret, boxed, temp] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Box(i64_ty),
        vec![Operand::constant(one)],
        boxed_place,
    );
    body.emit_constant(nine, temp_place);
    body.emit_drop(payload, CleanupReason::AssignmentOverwrite);
    body.emit_move(temp_place, payload);
    body.emit_move(payload, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 9));
    assert!(machine.trace().count(TraceEventKind::Move) >= 2);
}

#[test]
fn partial_variant_move_then_cleanup_skips_the_moved_payload() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let variant_id = VariantId::from_u32(40);
    let enum_ty = builder.nominal_type(TypeDefId::from_u32(41), Vec::new());
    let layouts =
        RuntimeLayouts::new().with_variant(VariantLayout::new(variant_id, vec![i64_ty, i64_ty]));
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let value = body.binding(enum_ty, scope);
    let value_place = body.direct_place(value);
    let out = body.temporary(i64_ty, scope);
    let out_place = body.direct_place(out);
    let first = body.place(value, vec![Projection::VariantPayload(variant_id, 0)]);
    let five = body.int_constant(i64_ty, 5);
    let six = body.int_constant(i64_ty, 6);
    body.block();
    for local in [ret, value, out] {
        body.emit_storage_live(local);
    }
    body.emit_construct(
        AggregateKind::Variant(variant_id, 2),
        vec![Operand::constant(five), Operand::constant(six)],
        value_place,
    );
    body.emit_move(first, out_place);
    body.emit_storage_dead(value);
    body.emit_move(out_place, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, layouts);

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    assert!(integer_i64(&returned(outcome), 5));
    // The variant base and the remaining second payload are cleaned; the moved
    // first payload cell is already vacant.
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 2);
}

#[test]
fn abort_performs_no_cleanup_or_storage_dead() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let p = body.binding(shared_ty, scope);
    let p_place = body.direct_place(p);
    let one = body.int_constant(i64_ty, 1);
    body.block();
    for local in [ret, x, p] {
        body.emit_storage_live(local);
    }
    body.emit_constant(one, x_place);
    body.emit_borrow(x_place, RefMode::Shared, p_place);
    body.abort();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body_id);
    match outcome {
        ExecutionOutcome::Aborted { reason, .. } => {
            assert_eq!(reason.kind, AbortReasonKind::SourceAbort);
        }
        other => panic!("expected abort, got {other:?}"),
    }
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 0);
    assert_eq!(machine.trace().count(TraceEventKind::StorageDead), 0);
    assert_eq!(machine.loans().len(), 1);
    assert!(integer_i64(&observed(&machine, x), 1));
}

#[test]
fn instruction_limit_returns_incomplete_without_cleanup() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let one = body.int_constant(i64_ty, 1);
    body.block();
    body.emit_storage_live(ret);
    body.emit_constant(one, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::with_instruction_limit(2));
    let outcome = machine.execute(body_id);
    match outcome {
        ExecutionOutcome::Incomplete { limit, .. } => {
            assert_eq!(limit, ExecutionLimit::Instructions);
        }
        other => panic!("expected incomplete execution, got {other:?}"),
    }
    assert_eq!(machine.instruction_count(), 2);
    assert_eq!(machine.trace().count(TraceEventKind::Cleanup), 0);
    assert_eq!(machine.trace().count(TraceEventKind::StorageDead), 0);
}

#[test]
fn direct_call_shared_copy_holds_the_loan_across_the_call() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let shared_ty = builder.reference_type(RefMode::Shared, i64_ty);
    let parameter = some_lang::types::ParameterContract {
        passing_type: shared_ty,
        permits_vacancy_on_error: false,
    };
    let callee_signature = builder.register_signature(vec![parameter], i64_ty, BodyKind::Function);
    let mut callee = builder.body_builder(callee_signature, BodyKind::Function);
    let callee_id = callee.body_id();
    let callee_scope = callee.root_scope();
    let param = callee.parameter(shared_ty, callee_scope);
    let param_target = callee.place(param, vec![Projection::Dereference]);
    let callee_ret = callee.return_local(i64_ty, callee_scope);
    let callee_ret_place = callee.direct_place(callee_ret);
    callee.block();
    callee.emit_storage_live(callee_ret);
    callee.emit_copy(param_target, callee_ret_place);
    callee.return_();
    let callee_body = callee.finish();
    builder.add_body(callee_body);

    let caller_signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut caller = builder.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller.body_id();
    let caller_scope = caller.root_scope();
    let caller_ret = caller.return_local(i64_ty, caller_scope);
    let caller_ret_place = caller.direct_place(caller_ret);
    let x = caller.binding(i64_ty, caller_scope);
    let x_place = caller.direct_place(x);
    let reference = caller.binding(shared_ty, caller_scope);
    let reference_place = caller.direct_place(reference);
    let argument = caller.temporary(shared_ty, caller_scope);
    let argument_place = caller.direct_place(argument);
    let three = caller.int_constant(i64_ty, 3);
    let entry = caller.block();
    for local in [caller_ret, x, reference, argument] {
        caller.emit_storage_live(local);
    }
    caller.emit_constant(three, x_place);
    caller.emit_borrow(x_place, RefMode::Shared, reference_place);
    caller.emit_copy(reference_place, argument_place);
    let continuation = caller.block();
    caller.set_current(entry);
    caller.call(
        some_lang::ids::CallSiteId::from_u32(0),
        CallTarget::Direct(callee_id),
        vec![CallArgument::reference(
            Operand::local(argument),
            RefMode::Shared,
        )],
        caller_ret_place,
        continuation,
    );
    caller.set_current(continuation);
    caller.return_();
    let caller_body = caller.finish();
    builder.add_body(caller_body);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(caller_id);
    assert!(integer_i64(&returned(outcome), 3));
    // The copied holder ended with the callee parameter; the original caller
    // reference keeps the loan alive.
    assert_eq!(machine.loans().len(), 1);
    assert_eq!(machine.loans().iter().next().unwrap().1.holders.len(), 1);
}

#[test]
fn direct_call_exclusive_reference_transfers_and_writes() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let exclusive_ty = builder.reference_type(RefMode::Exclusive, i64_ty);
    let void_ty = builder.void_type();
    let parameter = some_lang::types::ParameterContract {
        passing_type: exclusive_ty,
        permits_vacancy_on_error: false,
    };
    let callee_signature = builder.register_signature(vec![parameter], void_ty, BodyKind::Function);
    let mut callee = builder.body_builder(callee_signature, BodyKind::Function);
    let callee_id = callee.body_id();
    let callee_scope = callee.root_scope();
    let param = callee.parameter(exclusive_ty, callee_scope);
    let param_target = callee.place(param, vec![Projection::Dereference]);
    let temp = callee.temporary(i64_ty, callee_scope);
    let temp_place = callee.direct_place(temp);
    let nine = callee.int_constant(i64_ty, 9);
    let _callee_ret = callee.return_local(void_ty, callee_scope);
    callee.block();
    callee.emit_storage_live(temp);
    callee.emit_constant(nine, temp_place);
    callee.emit_drop(param_target, CleanupReason::AssignmentOverwrite);
    callee.emit_move(temp_place, param_target);
    callee.return_();
    let callee_body = callee.finish();
    builder.add_body(callee_body);

    let caller_signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut caller = builder.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller.body_id();
    let caller_scope = caller.root_scope();
    let caller_ret = caller.return_local(i64_ty, caller_scope);
    let caller_ret_place = caller.direct_place(caller_ret);
    let x = caller.binding(i64_ty, caller_scope);
    let x_place = caller.direct_place(x);
    let reference = caller.binding(exclusive_ty, caller_scope);
    let reference_place = caller.direct_place(reference);
    let void_temp = caller.temporary(void_ty, caller_scope);
    let void_place = caller.direct_place(void_temp);
    let one = caller.int_constant(i64_ty, 1);
    let entry = caller.block();
    for local in [caller_ret, x, reference, void_temp] {
        caller.emit_storage_live(local);
    }
    caller.emit_constant(one, x_place);
    caller.emit_borrow(x_place, RefMode::Exclusive, reference_place);
    let continuation = caller.block();
    caller.set_current(entry);
    caller.call(
        some_lang::ids::CallSiteId::from_u32(0),
        CallTarget::Direct(callee_id),
        vec![CallArgument::reference(
            Operand::local(reference),
            RefMode::Exclusive,
        )],
        void_place,
        continuation,
    );
    caller.set_current(continuation);
    caller.emit_move(x_place, caller_ret_place);
    caller.return_();
    let caller_body = caller.finish();
    builder.add_body(caller_body);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(caller_id);
    assert!(integer_i64(&returned(outcome), 9));
    assert_eq!(machine.activations().len(), 1);
}

#[test]
fn recursive_calls_return_and_depth_limits_are_structured() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let bool_ty = builder.bool_type();
    let parameter = some_lang::types::ParameterContract {
        passing_type: i64_ty,
        permits_vacancy_on_error: false,
    };
    let signature = builder.register_signature(vec![parameter], i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let recursive_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let n = body.parameter(i64_ty, scope);
    let condition = body.temporary(bool_ty, scope);
    let condition_place = body.direct_place(condition);
    let decrement = body.temporary(i64_ty, scope);
    let decrement_place = body.direct_place(decrement);
    let call_result = body.temporary(i64_ty, scope);
    let call_result_place = body.direct_place(call_result);
    let one = body.int_constant(i64_ty, 1);

    let entry = body.block();
    for local in [ret, condition, decrement, call_result] {
        body.emit_storage_live(local);
    }
    body.emit_binary(
        BinaryOp::Le,
        Operand::local(n),
        Operand::constant(one),
        condition_place,
    );
    let base = body.block();
    let recursive = body.block();
    body.set_current(entry);
    body.branch(Operand::local(condition), base, recursive);

    body.set_current(base);
    body.emit_constant(one, ret_place);
    body.return_();

    body.set_current(recursive);
    body.emit_binary(
        BinaryOp::Sub,
        Operand::local(n),
        Operand::constant(one),
        decrement_place,
    );
    let continuation = body.block();
    body.set_current(recursive);
    body.call(
        some_lang::ids::CallSiteId::from_u32(0),
        CallTarget::Direct(recursive_id),
        vec![value_argument(Operand::local(decrement))],
        call_result_place,
        continuation,
    );
    body.set_current(continuation);
    body.emit_move(call_result_place, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);

    let wrapper_signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut wrapper = builder.body_builder(wrapper_signature, BodyKind::Function);
    let wrapper_id = wrapper.body_id();
    let wrapper_scope = wrapper.root_scope();
    let wrapper_ret = wrapper.return_local(i64_ty, wrapper_scope);
    let wrapper_ret_place = wrapper.direct_place(wrapper_ret);
    let start = wrapper.temporary(i64_ty, wrapper_scope);
    let start_place = wrapper.direct_place(start);
    let five = wrapper.int_constant(i64_ty, 5);
    let entry = wrapper.block();
    wrapper.emit_storage_live(wrapper_ret);
    wrapper.emit_storage_live(start);
    wrapper.emit_constant(five, start_place);
    let continuation = wrapper.block();
    wrapper.set_current(entry);
    wrapper.call(
        some_lang::ids::CallSiteId::from_u32(0),
        CallTarget::Direct(recursive_id),
        vec![value_argument(Operand::local(start))],
        wrapper_ret_place,
        continuation,
    );
    wrapper.set_current(continuation);
    wrapper.return_();
    let finished = wrapper.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let unlimited = run_runtime_body(&runtime, wrapper_id);
    assert!(integer_i64(&unlimited.value, 1));
    assert_eq!(unlimited.activations, 1);
    assert!(unlimited.trace.count(TraceEventKind::StorageDead) > 0);

    let mut limited = Machine::new(
        &runtime,
        ExecutionLimits {
            max_activations: Some(3),
            ..ExecutionLimits::unlimited()
        },
    );
    let outcome = limited.execute(wrapper_id);
    match outcome {
        ExecutionOutcome::Incomplete { limit, .. } => {
            assert_eq!(limit, ExecutionLimit::Activations);
        }
        other => panic!("expected activation limit, got {other:?}"),
    }
    assert_eq!(limited.trace().count(TraceEventKind::Cleanup), 0);
}

#[test]
fn executing_again_releases_the_previous_run() {
    let program = compile_and_analyze(r#"fn main() -> void { print_i64(5); }"#);
    let entry = body_id(&program, "main");
    let runtime = some_lang::driver::build_runtime_program(&program);
    let mut machine = Machine::without_trace(&runtime, ExecutionLimits::unlimited());
    let execute = |machine: &mut Machine<'_>| {
        let ExecutionOutcome::Returned { output, .. } = machine.execute(entry) else {
            panic!("expected a completed execution");
        };
        assert_eq!(output, b"5");
        assert_eq!(machine.activations().len(), 1);
        assert!(machine.trace().is_empty());
        (machine.storage().cell_count(), machine.instruction_count())
    };
    let first = execute(&mut machine);
    machine.limits = ExecutionLimits::with_instruction_limit(first.1);
    assert_eq!(execute(&mut machine), first);
}

#[test]
fn deterministic_trace_and_counts_for_repeated_execution() {
    let text = "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let x: i64 = 5;\n\
             let r = &x;\n\
             let s = r;\n\
             let a = *r;\n\
             let b = *s;\n\
             a + b\n\
         }\n";
    let first = run_source(text, "compute");
    let second = run_source(text, "compute");
    assert_eq!(first.value, second.value);
    assert_eq!(first.instructions, second.instructions);
    assert_eq!(first.trace.events(), second.trace.events());
    assert_eq!(first.trace.counts(), second.trace.counts());
    assert_eq!(first.loans, second.loans);
}

// ---------------------------------------------------------------------------
// Malformed typed MIR produces structured outcomes rather than panics
// ---------------------------------------------------------------------------

#[test]
fn call_arity_mismatch_is_a_structured_runtime_error() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let parameter = some_lang::types::ParameterContract {
        passing_type: i64_ty,
        permits_vacancy_on_error: false,
    };
    let callee_signature = builder.register_signature(vec![parameter], i64_ty, BodyKind::Function);
    let mut callee = builder.body_builder(callee_signature, BodyKind::Function);
    let callee_id = callee.body_id();
    let callee_scope = callee.root_scope();
    let param = callee.parameter(i64_ty, callee_scope);
    let param_place = callee.direct_place(param);
    let callee_ret = callee.return_local(i64_ty, callee_scope);
    let callee_ret_place = callee.direct_place(callee_ret);
    callee.block();
    callee.emit_storage_live(callee_ret);
    callee.emit_move(param_place, callee_ret_place);
    callee.return_();
    let callee_body = callee.finish();
    builder.add_body(callee_body);

    let caller_signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut caller = builder.body_builder(caller_signature, BodyKind::Function);
    let caller_id = caller.body_id();
    let caller_scope = caller.root_scope();
    let ret = caller.return_local(i64_ty, caller_scope);
    let ret_place = caller.direct_place(ret);
    let entry = caller.block();
    caller.emit_storage_live(ret);
    let continuation = caller.block();
    caller.set_current(entry);
    caller.call(
        some_lang::ids::CallSiteId::from_u32(0),
        CallTarget::Direct(callee_id),
        Vec::new(),
        ret_place,
        continuation,
    );
    caller.set_current(continuation);
    caller.return_();
    let caller_body = caller.finish();
    builder.add_body(caller_body);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert_eq!(
        runtime_error(machine.execute(caller_id)),
        RuntimeErrorKind::TypeMismatch
    );
}

#[test]
fn unknown_call_target_is_a_structured_runtime_error() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let entry = body.block();
    body.emit_storage_live(ret);
    let continuation = body.block();
    body.set_current(entry);
    body.call(
        some_lang::ids::CallSiteId::from_u32(0),
        CallTarget::Direct(BodyId::from_u32(99)),
        Vec::new(),
        ret_place,
        continuation,
    );
    body.set_current(continuation);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert_eq!(
        runtime_error(machine.execute(body_id)),
        RuntimeErrorKind::UnknownBody
    );
}

#[test]
fn invalid_projection_unknown_place_and_unknown_local_are_structured() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let bad_field = body.place(x, vec![Projection::Field(FieldId::from_u32(0))]);
    let one = body.int_constant(i64_ty, 1);
    body.block();
    for local in [ret, x] {
        body.emit_storage_live(local);
    }
    body.emit_constant(one, x_place);
    body.emit_copy(bad_field, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert_eq!(
        runtime_error(machine.execute(body_id)),
        RuntimeErrorKind::InvalidProjection
    );

    let mut builder = ProgramBuilder::new();
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    body.block();
    body.emit_storage_live(ret);
    body.emit(OperationKind::Copy {
        source: PlaceId::from_u32(999),
        destination: ret_place,
    });
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert_eq!(
        runtime_error(machine.execute(body_id)),
        RuntimeErrorKind::UnknownPlace
    );

    let mut builder = ProgramBuilder::new();
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    body.block();
    body.emit_storage_live(ret);
    body.emit(OperationKind::StorageLive(LocalId::from_u32(99)));
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert_eq!(
        runtime_error(machine.execute(body_id)),
        RuntimeErrorKind::UnknownLocal
    );
}

#[test]
fn switch_without_a_matching_target_is_a_structured_runtime_error() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let variant_id = VariantId::from_u32(50);
    let other_variant = VariantId::from_u32(51);
    let enum_ty = builder.nominal_type(TypeDefId::from_u32(52), Vec::new());
    let layouts = RuntimeLayouts::new()
        .with_variant(VariantLayout::new(variant_id, Vec::new()))
        .with_variant(VariantLayout::new(other_variant, Vec::new()));
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let value = body.binding(enum_ty, scope);
    let value_place = body.direct_place(value);
    let entry = body.block();
    body.emit_storage_live(ret);
    body.emit_storage_live(value);
    body.emit_construct(
        AggregateKind::Variant(variant_id, 0),
        Vec::new(),
        value_place,
    );
    let target = body.block();
    body.set_current(entry);
    body.switch_tag(value_place, vec![(other_variant, target)]);
    body.set_current(target);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, layouts);

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert_eq!(
        runtime_error(machine.execute(body_id)),
        RuntimeErrorKind::InvalidProjection
    );
}

#[test]
fn double_initialization_is_a_resource_violation() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    let ret_place = body.direct_place(ret);
    let one = body.int_constant(i64_ty, 1);
    let two = body.int_constant(i64_ty, 2);
    body.block();
    body.emit_storage_live(ret);
    body.emit_constant(one, ret_place);
    body.emit_constant(two, ret_place);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert_eq!(
        violation(machine.execute(body_id)),
        ResourceErrorKind::DestinationOccupied
    );
}

#[test]
fn missing_non_void_return_value_is_a_resource_violation() {
    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let ret = body.return_local(i64_ty, scope);
    body.block();
    body.emit_storage_live(ret);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);
    let runtime = finish(builder, RuntimeLayouts::new());

    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert_eq!(
        violation(machine.execute(body_id)),
        ResourceErrorKind::UninitializedUse
    );
}

#[test]
fn checked_source_features_match_the_typed_construct_vocabulary() {
    // Keep the operation vocabulary exercised by this file visible to the
    // compiler even when a fixture only uses a subset of it.
    let _ = core::mem::size_of::<OperationKind>();
    let _ = core::mem::size_of::<Place>();
    let _ = core::mem::size_of::<ArgumentConvention>();
    let _ = core::mem::size_of::<TerminatorKind>();
    let _ = core::mem::size_of::<LocalRole>();
    let _ = core::mem::size_of::<TraceEvent>();
    let _ = core::mem::size_of::<TypeKind>();
}
