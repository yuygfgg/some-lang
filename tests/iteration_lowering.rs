#[path = "support/program.rs"]
pub mod program;

use program::{body_id, returned};
use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{
    build_runtime_program, check_main, compile_source, execute_checked, CompiledProgram,
};
use some_lang::frontend::parse_source;
use some_lang::ids::LocalId;
use some_lang::mir::body::{LocalRole, OperationKind, TerminatorKind, TypedBody};
use some_lang::mir::draft::{DraftBody, DraftOpKind};
use some_lang::mir::place::Projection;
use some_lang::mir::{lower_program, ConstantPool, LowerOutput, SignatureTable};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine, ObservedValue};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::{IntType, RefMode, TypeKind, TypeTerm};

struct Lowered {
    output: LowerOutput,
    definitions: Definitions,
}

impl Lowered {
    fn body(&self, name: &str) -> &DraftBody {
        let value = self.definitions.value(name).expect("value");
        let body_id = *self
            .output
            .program
            .body_of
            .get(&value.def_id)
            .expect("body");
        self.output.program.body(body_id).expect("draft body")
    }
}

fn lower(text: &str) -> Lowered {
    let mut sources = SourceMap::new();
    let file = sources
        .add_file("iteration.lang", text)
        .expect("source file");
    let parsed = parse_source(file, text);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let mut collected = Definitions::collect(&parsed.file);
    assert!(
        collected.diagnostics.is_empty(),
        "{:?}",
        collected.diagnostics
    );
    let mut types = collected.types;
    let mut signatures = SignatureTable::new();
    let mut constants = ConstantPool::new();
    let output = lower_program(
        &parsed.file,
        &mut collected.definitions,
        &mut types,
        &mut signatures,
        &mut constants,
    );
    Lowered {
        output,
        definitions: collected.definitions,
    }
}

fn compiled(text: &str) -> CompiledProgram {
    compile_source("iteration.lang", text)
        .unwrap_or_else(|diagnostics| panic!("expected compilation, got {diagnostics:?}"))
}

fn typed_body<'a>(program: &'a CompiledProgram, name: &str) -> &'a TypedBody {
    let definition = program.definitions.value(name).expect("value").def_id;
    let body_id = *program.body_of.get(&definition).expect("body");
    program
        .bodies
        .iter()
        .find(|body| body.id == body_id)
        .expect("typed body")
}

fn runtime_for(program: CompiledProgram) -> some_lang::runtime::RuntimeProgram {
    build_runtime_program(&program)
}

fn run_compute(program: CompiledProgram) -> ObservedValue {
    let compute = body_id(&program, "compute");
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    returned(machine.execute(compute))
}

fn run_named(program: CompiledProgram, name: &str) -> ObservedValue {
    let body = body_id(&program, name);
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    returned(machine.execute(body))
}

fn assert_i64(value: &ObservedValue, expected: u64) {
    match value {
        ObservedValue::Integer { ty, bits } if *ty == IntType::I64 && *bits == expected => {}
        other => panic!("expected i64 {expected}, got {other:?}"),
    }
}

fn direct_local(body: &DraftBody, place: &some_lang::ids::PlaceId) -> Option<LocalId> {
    body.place(*place)
        .filter(|place| place.is_direct())
        .map(|place| place.base)
}

fn operations(body: &DraftBody) -> Vec<&DraftOpKind> {
    body.blocks
        .iter()
        .flat_map(|(_, block)| block.operations.iter())
        .map(|operation| &operation.kind)
        .collect()
}

fn has_indexed_borrow(body: &DraftBody, mode: RefMode) -> bool {
    operations(body).into_iter().any(|operation| {
        matches!(
            operation,
            DraftOpKind::Concrete(OperationKind::Borrow {
                source,
                mode: actual,
                ..
            }) if *actual == mode
                && body.place(*source).is_some_and(|place| {
                    place
                        .projections
                        .iter()
                        .any(|projection| {
                            matches!(
                                projection,
                                Projection::Index(_) | Projection::IndexCursor(_)
                            )
                        })
                })
        )
    })
}

fn has_indexed_move(body: &DraftBody) -> bool {
    operations(body).into_iter().any(|operation| {
        matches!(
            operation,
            DraftOpKind::Concrete(OperationKind::Move { source, .. })
                if body.place(*source).is_some_and(|place| {
                    place
                        .projections
                        .iter()
                        .any(|projection| {
                            matches!(
                                projection,
                                Projection::Index(_) | Projection::IndexCursor(_)
                            )
                        })
                })
        )
    })
}

fn dropped_binding(body: &DraftBody) -> Option<LocalId> {
    operations(body).into_iter().find_map(|operation| {
        let DraftOpKind::Concrete(OperationKind::Drop { target, .. }) = operation else {
            return None;
        };
        let local = direct_local(body, target)?;
        let declaration = body.local(local)?;
        (declaration.role == LocalRole::Binding
            && matches!(declaration.ty, TypeTerm::Reference { .. }))
        .then_some(local)
    })
}

fn shared_slice_source() -> &'static str {
    "fn main() -> void {\n\
         let values: [i64; 3] = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in &values[..]) { sum += *value; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: [i64; 3] = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in &values[..]) { sum += *value; }\n\
         sum\n\
     }\n"
}

fn exclusive_slice_source() -> &'static str {
    "fn main() -> void {\n\
         let @values: [i64; 3] = [1, 2, 3];\n\
         for (value in &mut values[..]) { *value += 10; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let @values: [i64; 3] = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in &mut values[..]) { *value += 10; }\n\
         for (value in &values[..]) { sum += *value; }\n\
         sum\n\
     }\n"
}

fn owned_array_source() -> &'static str {
    "fn main() -> void {\n\
         let values: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let values: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (value in move values) { sum += value; }\n\
         sum\n\
     }\n"
}

#[test]
fn shared_slice_iteration_lends_indexed_element_references() {
    let lowered = lower(shared_slice_source());
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("compute");
    assert!(has_indexed_borrow(body, RefMode::Shared));
    let binding = body
        .locals
        .iter()
        .find_map(|(_, declaration)| {
            (declaration.role == LocalRole::Binding
                && matches!(
                    declaration.ty,
                    TypeTerm::Reference {
                        mode: RefMode::Shared,
                        ..
                    }
                ))
            .then_some(declaration)
        })
        .expect("shared item binding");
    assert!(matches!(
        binding.ty,
        TypeTerm::Reference {
            mode: RefMode::Shared,
            ..
        }
    ));
}

#[test]
fn exclusive_slice_iteration_lends_indexed_element_references() {
    let lowered = lower(exclusive_slice_source());
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("compute");
    assert!(has_indexed_borrow(body, RefMode::Exclusive));
    assert!(body.locals.iter().any(|(_, declaration)| {
        declaration.role == LocalRole::Binding
            && matches!(
                declaration.ty,
                TypeTerm::Reference {
                    mode: RefMode::Exclusive,
                    ..
                }
            )
    }));
}

#[test]
fn owned_array_iteration_moves_indexed_elements() {
    let lowered = lower(owned_array_source());
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("compute");
    assert!(has_indexed_move(body));
    assert!(operations(body).into_iter().any(|operation| {
        let DraftOpKind::Concrete(OperationKind::Drop { target, .. }) = operation else {
            return false;
        };
        direct_local(body, target).is_some_and(|local| {
            body.local(local).is_some_and(|declaration| {
                matches!(
                    declaration.ty,
                    TypeTerm::Nominal {
                        definition,
                        ..
                    } if lowered
                        .definitions
                        .type_def(definition)
                        .and_then(|definition| definition.builtin())
                        == Some(some_lang::types::definitions::BuiltinType::Array)
                )
            })
        })
    }));
}

#[test]
fn tuple_item_pattern_destructures_owned_array_elements() {
    let program = compiled(
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let pairs: Array<(i64, i64)> = [(1, 2), (3, 4)];\n\
             let @sum: i64 = 0;\n\
             for ((left, right) in move pairs) { sum += left + right; }\n\
             sum\n\
         }\n",
    );
    let body = typed_body(&program, "compute");
    assert!(
        body.iter_locals()
            .filter(|(_, declaration)| {
                declaration.role == LocalRole::Binding
                    && matches!(
                        program.types.get(declaration.ty),
                        Some(TypeKind::Integer(IntType::I64))
                    )
            })
            .count()
            >= 3
    );
    assert_i64(&run_compute(program), 10);
}

#[test]
fn empty_slice_and_owned_array_iterate_zero_times() {
    let slice = compiled(
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let values: [i64; 0] = [];\n\
             let @sum: i64 = 0;\n\
             for (value in &values[..]) { sum += *value; }\n\
             sum\n\
         }\n",
    );
    assert_i64(&run_compute(slice), 0);

    let array = compiled(
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let values: Array<i64> = [];\n\
             let @sum: i64 = 0;\n\
             for (value in move values) { sum += value; }\n\
             sum\n\
         }\n",
    );
    assert_i64(&run_compute(array), 0);

    let empty_by_name = compiled(
        "fn main() -> void {}\n\
         fn compute() -> i64 { 0 }\n\
         fn compute_empty() -> i64 {\n\
             let values: [i64; 0] = [];\n\
             let @sum: i64 = 0;\n\
             for (value in &values[..]) { sum += *value; }\n\
             sum\n\
         }\n",
    );
    assert_i64(&run_named(empty_by_name, "compute_empty"), 0);
}

#[test]
fn break_and_continue_end_the_item_loan_each_iteration() {
    let program = compiled(
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let values: [i64; 4] = [1, 2, 3, 4];\n\
             let @sum: i64 = 0;\n\
             for (value in &values[..]) {\n\
                 if (*value == 2) { continue; }\n\
                 if (*value == 4) { break; }\n\
                 sum += *value;\n\
             }\n\
             sum\n\
         }\n",
    );
    assert_i64(&run_compute(program), 4);

    let lowered = lower(
        "fn main() -> void {\n\
             let values: [i64; 4] = [1, 2, 3, 4];\n\
             for (value in &values[..]) { }\n\
         }\n",
    );
    let body = lowered.body("main");
    let binding = dropped_binding(body).expect("binding drop");
    let declaration = body.local(binding).expect("binding local");
    assert!(matches!(
        declaration.ty,
        TypeTerm::Reference {
            mode: RefMode::Shared,
            ..
        }
    ));
    assert!(body.blocks.iter().any(|(_, block)| {
        matches!(block.terminator.kind, TerminatorKind::Goto(_))
            && block.operations.iter().any(|operation| {
                matches!(
                    &operation.kind,
                    DraftOpKind::Concrete(OperationKind::Drop { target, .. })
                        if direct_local(body, target) == Some(binding)
                )
            })
    }));
}

#[test]
fn nested_slice_loops_produce_the_cartesian_sum() {
    let program = compiled(
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let values: [i64; 3] = [1, 2, 3];\n\
             let @sum: i64 = 0;\n\
             for (left in &values[..]) {\n\
                 for (right in &values[..]) { sum += *left * *right; }\n\
             }\n\
             sum\n\
         }\n",
    );
    assert_i64(&run_compute(program), 36);
}

#[test]
fn non_iterable_source_is_rejected() {
    let diagnostics = compile_source("iteration.lang", "fn main() -> void { for (x in 5) { } }\n")
        .expect_err("integer source is not iterable");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("not iterable")),
        "{diagnostics:?}"
    );
}

#[test]
fn collection_loop_lowering_is_deterministic() {
    let first = lower(shared_slice_source());
    let second = lower(shared_slice_source());
    assert_eq!(
        format!("{:?}", first.output.program.bodies),
        format!("{:?}", second.output.program.bodies)
    );
    assert_eq!(
        format!("{:?}", first.output.program.constants),
        format!("{:?}", second.output.program.constants)
    );
}

#[test]
fn shared_and_exclusive_slice_loops_check_and_run() {
    for source in [shared_slice_source(), exclusive_slice_source()] {
        let checked = check_main(compiled(source), &AnalysisLimits::default())
            .unwrap_or_else(|diagnostics| panic!("expected checked program, got {diagnostics:?}"));
        assert!(!checked.report.analysis.bad);
        let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
        assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
    }
    assert_i64(&run_compute(compiled(shared_slice_source())), 6);
    assert_i64(&run_compute(compiled(exclusive_slice_source())), 36);
}

#[test]
fn owned_array_loop_checks_and_runs() {
    let program = compiled(owned_array_source());
    assert_i64(&run_compute(program), 6);

    let checked = check_main(compiled(owned_array_source()), &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected checked program, got {diagnostics:?}"));
    assert!(!checked.report.analysis.bad);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
}

#[test]
fn source_type_is_recorded_on_every_loop_operation() {
    let lowered = lower(shared_slice_source());
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("compute");
    for (_, block) in body.blocks.iter() {
        for operation in &block.operations {
            assert_ne!(operation.source.primary, some_lang::ids::Span::synthetic());
        }
        assert_ne!(
            block.terminator.source.primary,
            some_lang::ids::Span::synthetic()
        );
    }
}

#[test]
fn cursor_exhaustion_requires_the_original_counted_loop() {
    use some_lang::mir::{BinaryOp, Operand, Terminator, VerifyContext};

    let program = compiled(
        r#"
fn main() -> void {
    let items = [1, 2];
    for (item in move items) {
        if (item == 1) { continue; }
        break;
    }
}
"#,
    );
    let body = typed_body(&program, "main");
    let verify = VerifyContext::new(&program.signatures)
        .with_types(&program.types)
        .with_definitions(&program.definitions)
        .with_constants(&program.constants);
    assert!(verify.verify_body(body).is_empty());
    let (header, guard) = body
        .iter_blocks()
        .find(|(_, block)| block.terminator.owned_cursor().is_some())
        .unwrap();
    let TerminatorKind::Branch {
        then_block,
        else_block,
        ..
    } = guard.terminator.kind
    else {
        panic!("cursor guard")
    };
    let step = body
        .iter_blocks()
        .find(|(_, block)| {
            block.operations.iter().any(|op| {
                matches!(
                    op.kind,
                    OperationKind::Binary {
                        op: BinaryOp::Add,
                        ..
                    }
                )
            })
        })
        .unwrap()
        .0;
    let init = body
        .iter_blocks()
        .find(|(id, block)| *id != step && block.terminator.kind == TerminatorKind::Goto(header))
        .unwrap()
        .0;
    let forged = |body: &TypedBody| {
        let issues = verify.verify_body(body);
        assert!(
            issues.iter().any(|issue| issue.message.contains("cursor")),
            "{issues:?}"
        );
    };

    // Raw IndexCursor moves cannot be attached to an ordinary branch.
    let mut raw = body.clone();
    let term = &mut raw.blocks[header].terminator;
    *term = Terminator::new(term.source, term.kind.clone());
    forged(&raw);

    let mut reversed = body.clone();
    if let TerminatorKind::Branch {
        then_block,
        else_block,
        ..
    } = &mut reversed.blocks[header].terminator.kind
    {
        std::mem::swap(then_block, else_block);
    }
    forged(&reversed);

    let mut skip = body.clone();
    skip.blocks[init].terminator.kind = TerminatorKind::Goto(step);
    forged(&skip);

    let mut bypass = body.clone();
    bypass.blocks[then_block].terminator.kind = TerminatorKind::Goto(header);
    forged(&bypass);

    let mut wrong_step = body.clone();
    let zero = match body.blocks[init].operations[0].kind {
        OperationKind::Store {
            incoming: Operand::Constant(id),
            ..
        } => id,
        _ => panic!("initial cursor"),
    };
    for op in &mut wrong_step.blocks[step].operations {
        if let OperationKind::Binary { right, .. } = &mut op.kind {
            *right = Operand::Constant(zero);
        }
    }
    forged(&wrong_step);

    // Reusing the index as the bound would make the first guard false.
    let mut empty = body.clone();
    for op in &mut empty.blocks[header].operations {
        if let OperationKind::Binary { left, right, .. } = &mut op.kind {
            *right = *left;
        }
    }
    forged(&empty);

    let mut tamper = body.clone();
    tamper.blocks[then_block]
        .operations
        .push(body.blocks[init].operations[0].clone());
    forged(&tamper);

    let mut from_break = body.clone();
    from_break.blocks[else_block].terminator.kind = TerminatorKind::Goto(step);
    forged(&from_break);
}
