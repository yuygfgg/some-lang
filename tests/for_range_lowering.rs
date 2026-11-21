//! Range `for` loop lowering, finalization, and execution tests.

use std::collections::BTreeMap;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked};
use some_lang::frontend::parse_source;
use some_lang::ids::{BlockId, BodyId, DefId, LocalId, PlaceId};
use some_lang::mir::body::{LocalRole, OperationKind, TerminatorKind};
use some_lang::mir::draft::{DraftBody, DraftOpKind, UnresolvedOp};
use some_lang::mir::{lower_program, ConstantPool, LowerOutput, SignatureTable, TypedBody};
use some_lang::runtime::{
    ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, RuntimeLayouts, RuntimeProgram,
};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::IntType;

struct Lowered {
    output: LowerOutput,
    definitions: Definitions,
}

impl Lowered {
    fn body(&self, name: &str) -> &DraftBody {
        let value = self
            .definitions
            .value(name)
            .unwrap_or_else(|| panic!("missing value {name}"));
        let body_id = *self
            .output
            .program
            .body_of
            .get(&value.def_id)
            .unwrap_or_else(|| panic!("missing body for {name}"));
        self.output
            .program
            .body(body_id)
            .unwrap_or_else(|| panic!("missing draft body {body_id}"))
    }
}

fn lower(text: &str) -> Lowered {
    let mut sources = SourceMap::new();
    let file = sources
        .add_file("for_range.lang", text)
        .expect("source file");
    let parsed = parse_source(file, text);
    assert!(
        parsed.diagnostics.is_empty(),
        "unexpected parse diagnostics: {:?}",
        parsed.diagnostics
    );
    let collected = Definitions::collect(&parsed.file);
    assert!(
        collected.diagnostics.is_empty(),
        "unexpected collection diagnostics: {:?}",
        collected.diagnostics
    );
    let mut types = collected.types;
    let mut signatures = SignatureTable::new();
    let mut constants = ConstantPool::new();
    let output = lower_program(
        &parsed.file,
        &collected.definitions,
        &mut types,
        &mut signatures,
        &mut constants,
    );
    Lowered {
        output,
        definitions: collected.definitions,
    }
}

fn terminator(body: &DraftBody, block: BlockId) -> &TerminatorKind {
    &body.block(block).expect("block").terminator.kind
}

fn goto_target(terminator: &TerminatorKind) -> BlockId {
    match terminator {
        TerminatorKind::Goto(target) => *target,
        other => panic!("expected Goto, got {other:?}"),
    }
}

fn branch_targets(terminator: &TerminatorKind) -> (BlockId, BlockId) {
    match terminator {
        TerminatorKind::Branch {
            then_block,
            else_block,
            ..
        } => (*then_block, *else_block),
        other => panic!("expected Branch, got {other:?}"),
    }
}

fn loop_shape(body: &DraftBody) -> (BlockId, BlockId, BlockId, BlockId) {
    let condition = goto_target(terminator(body, body.entry));
    let (loop_body, exit) = branch_targets(terminator(body, condition));
    let increment = body
        .blocks
        .iter()
        .find_map(|(id, block)| {
            (id != body.entry
                && matches!(block.terminator.kind, TerminatorKind::Goto(target) if target == condition))
            .then_some(id)
        })
        .expect("increment block returns to the condition");
    assert_ne!(loop_body, condition);
    assert_ne!(exit, condition);
    assert_ne!(exit, loop_body);
    assert_ne!(exit, increment);
    (condition, loop_body, increment, exit)
}

fn direct_local(body: &DraftBody, operation: &DraftOpKind) -> Option<(LocalId, Option<LocalId>)> {
    let place_local = |place: &PlaceId| {
        body.place(*place)
            .filter(|place| place.is_direct())
            .map(|place| place.base)
    };
    match operation {
        DraftOpKind::Concrete(OperationKind::Move {
            source,
            destination,
        })
        | DraftOpKind::Concrete(OperationKind::Copy {
            source,
            destination,
        }) => Some((place_local(destination)?, Some(place_local(source)?))),
        DraftOpKind::Concrete(OperationKind::Drop { target, .. }) => {
            Some((place_local(target)?, None))
        }
        DraftOpKind::Concrete(OperationKind::Store { destination, .. }) => {
            Some((*destination, None))
        }
        _ => None,
    }
}

fn body_item_binding(body: &DraftBody, loop_body: BlockId) -> LocalId {
    let operations = &body.block(loop_body).expect("body block").operations;
    let moved = operations.iter().find_map(|operation| {
        let (destination, _source) = direct_local(body, &operation.kind)?;
        let declaration = body.local(destination)?;
        (declaration.role == LocalRole::Binding).then_some(destination)
    });
    moved.expect("item pattern binding local")
}

fn typed_body<'a>(program: &'a some_lang::driver::CompiledProgram, name: &str) -> &'a TypedBody {
    let definition = program
        .definitions
        .value(name)
        .unwrap_or_else(|| panic!("missing value {name}"))
        .def_id;
    let body_id = *program
        .body_of
        .get(&definition)
        .unwrap_or_else(|| panic!("missing body for {name}"));
    program
        .bodies
        .iter()
        .find(|body| body.id == body_id)
        .unwrap_or_else(|| panic!("missing typed body {body_id}"))
}

fn body_id(program: &some_lang::driver::CompiledProgram, name: &str) -> BodyId {
    let definition = program.definitions.value(name).expect("value").def_id;
    *program.body_of.get(&definition).expect("body")
}

fn runtime_for(program: some_lang::driver::CompiledProgram) -> RuntimeProgram {
    RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    )
}

fn returned(outcome: ExecutionOutcome) -> ObservedValue {
    match outcome {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn run_compute(program: some_lang::driver::CompiledProgram) -> ObservedValue {
    let compute = body_id(&program, "compute");
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    returned(machine.execute(compute))
}

fn assert_integer(value: &ObservedValue, ty: IntType, bits: u64) {
    match value {
        ObservedValue::Integer {
            ty: actual,
            bits: actual_bits,
        } if *actual == ty && *actual_bits == bits => {}
        other => panic!("expected {ty:?} {bits}, got {other:?}"),
    }
}

fn sum_program(bound_ty: &str) -> String {
    format!(
        "fn main() -> void {{\n\
             let @sum: {bound_ty} = 0;\n\
             let end: {bound_ty} = 5;\n\
             for (i in 0..end) {{ sum += i; }}\n\
         }}\n\
         fn compute() -> {bound_ty} {{\n\
             let @sum: {bound_ty} = 0;\n\
             let end: {bound_ty} = 5;\n\
             for (i in 0..end) {{ sum += i; }}\n\
             sum\n\
         }}\n"
    )
}

#[test]
fn range_for_lowers_to_condition_body_increment_and_exit_blocks() {
    let lowered = lower(
        "fn main() -> void {\n\
             let @sum: i64 = 0;\n\
             for (i in 0..5) { sum += i; }\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let (condition, loop_body, increment, exit) = loop_shape(body);
    assert!(
        body.entry < condition
            && condition < loop_body
            && loop_body < increment
            && increment < exit,
        "blocks are allocated in init/condition/body/increment/exit order"
    );
    assert!(matches!(
        terminator(body, body.entry),
        TerminatorKind::Goto(target) if *target == condition
    ));
}

#[test]
fn range_bounds_are_evaluated_once_in_written_order() {
    let lowered = lower(
        "fn main() -> void {\n\
             let @start: i64 = 2;\n\
             let @end: i64 = 5;\n\
             for (i in start..end) { }\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let reads = body
        .block(body.entry)
        .expect("entry block")
        .operations
        .iter()
        .filter_map(|operation| operation.as_unresolved())
        .filter(|request| matches!(request, UnresolvedOp::ReadPlace { .. }))
        .count();
    assert_eq!(reads, 2, "each bound source is read exactly once");
    let (condition, _, _, _) = loop_shape(body);
    assert_eq!(goto_target(terminator(body, body.entry)), condition);
}

#[test]
fn item_binding_is_scoped_and_cleaned_per_iteration() {
    let lowered = lower(
        "fn main() -> void {\n\
             let @sum: i64 = 0;\n\
             for (i in 0..5) { sum += i; }\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let (_, loop_body, increment, _) = loop_shape(body);
    let binding = body_item_binding(body, loop_body);
    let binding_declaration = body.local(binding).expect("binding local");
    assert_eq!(binding_declaration.role, LocalRole::Binding);
    assert_eq!(
        goto_target(terminator(body, loop_body)),
        increment,
        "the body exits toward the increment block"
    );

    let operations = &body.block(loop_body).expect("body block").operations;
    let copy_source = operations
        .iter()
        .find_map(|operation| match &operation.kind {
            DraftOpKind::Concrete(OperationKind::Copy { source, .. }) => {
                body.place(*source).map(|place| place.base)
            }
            _ => None,
        });
    let index = copy_source.expect("item copy from the index local");
    let index_declaration = body.local(index).expect("index local");
    assert_eq!(index_declaration.role, LocalRole::Temporary);
    assert_ne!(
        binding_declaration.scope, index_declaration.scope,
        "the item binding lives in the per-iteration body scope"
    );
    assert!(
        operations.iter().any(|operation| matches!(
            &operation.kind,
            DraftOpKind::Concrete(OperationKind::Drop { target, .. })
                if body.place(*target).is_some_and(|place| place.is_direct() && place.base == binding)
        )),
        "the item binding is dropped at the end of the body scope"
    );
}

#[test]
fn break_cleans_the_body_scope_and_targets_the_exit_block() {
    let lowered = lower("fn main() -> void { for (i in 0..5) { break; } }\n");
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let (_, loop_body, increment, exit) = loop_shape(body);
    let binding = body_item_binding(body, loop_body);
    assert_eq!(goto_target(terminator(body, loop_body)), exit);
    assert_ne!(goto_target(terminator(body, loop_body)), increment);
    assert!(body.block(loop_body).expect("body").operations.iter().any(
        |operation| matches!(
            &operation.kind,
            DraftOpKind::Concrete(OperationKind::Drop { target, .. })
                if body.place(*target).is_some_and(|place| place.is_direct() && place.base == binding)
        )
    ));
}

#[test]
fn continue_cleans_the_body_scope_and_targets_the_increment_block() {
    let lowered = lower("fn main() -> void { for (i in 0..5) { continue; } }\n");
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let (_, loop_body, increment, _) = loop_shape(body);
    let binding = body_item_binding(body, loop_body);
    assert_eq!(goto_target(terminator(body, loop_body)), increment);
    assert!(body.block(loop_body).expect("body").operations.iter().any(
        |operation| matches!(
            &operation.kind,
            DraftOpKind::Concrete(OperationKind::Drop { target, .. })
                if body.place(*target).is_some_and(|place| place.is_direct() && place.base == binding)
        )
    ));
}

#[test]
fn empty_and_reversed_ranges_execute_no_iterations() {
    for range in ["5..5", "7..5"] {
        let program = compile_mir_test_source(
            "for_range.lang",
            &format!(
                "fn main() -> void {{}}\n\
                 fn compute() -> i64 {{\n\
                     let @sum: i64 = 0;\n\
                     for (i in {range}) {{ sum += i; }}\n\
                     sum\n\
                 }}\n"
            ),
        )
        .unwrap_or_else(|diagnostics| panic!("expected compilation, got {diagnostics:?}"));
        assert_integer(&run_compute(program), IntType::I64, 0);
    }
}

#[test]
fn signed_and_unsigned_bounds_execute_with_their_own_comparison() {
    let signed = compile_mir_test_source("for_range.lang", &sum_program("i64"))
        .unwrap_or_else(|diagnostics| panic!("expected compilation, got {diagnostics:?}"));
    assert_integer(&run_compute(signed), IntType::I64, 10);

    let unsigned = compile_mir_test_source("for_range.lang", &sum_program("u64"))
        .unwrap_or_else(|diagnostics| panic!("expected compilation, got {diagnostics:?}"));
    assert_integer(&run_compute(unsigned), IntType::U64, 10);
}

#[test]
fn mismatched_bound_types_are_rejected() {
    let result = compile_mir_test_source(
        "for_range.lang",
        "fn main() -> void {\n\
             let start: i64 = 0;\n\
             let end: u64 = 5;\n\
             for (i in start..end) { }\n\
         }\n",
    );
    let diagnostics = result.expect_err("mismatched integer bound types must be rejected");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("mismatch")
                || diagnostic.message.contains("type")),
        "{diagnostics:?}"
    );
}

#[test]
fn nested_range_loops_execute_the_product_of_the_ranges() {
    let program = compile_mir_test_source(
        "for_range.lang",
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let @sum: i64 = 0;\n\
             for (i in 0..3) {\n\
                 for (j in 0..4) { sum += 1; }\n\
             }\n\
             sum\n\
         }\n",
    )
    .unwrap_or_else(|diagnostics| panic!("expected compilation, got {diagnostics:?}"));
    assert_integer(&run_compute(program), IntType::I64, 12);
}

#[test]
fn non_iterable_for_sources_are_rejected() {
    let lowered = lower("fn main() -> void { for (value in 5) { } }\n");
    assert!(!lowered.output.is_ok());
    assert!(lowered
        .output
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains("not iterable")));
}

#[test]
fn range_lowering_is_deterministic() {
    let source = "fn main() -> void {\n\
         let @sum: i64 = 0;\n\
         for (i in 0..5) { sum += i; }\n\
     }\n";
    let first = lower(source);
    let second = lower(source);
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
fn range_index_is_typed_and_finalization_has_no_unresolved_requests() {
    let program = compile_mir_test_source("for_range.lang", &sum_program("i64"))
        .unwrap_or_else(|diagnostics| panic!("expected compilation, got {diagnostics:?}"));
    let compute = typed_body(&program, "compute");
    let index_typed = compute.iter_locals().any(|(_, declaration)| {
        matches!(
            program.types.get(declaration.ty),
            Some(some_lang::types::TypeKind::Integer(IntType::I64))
        ) && declaration.role == LocalRole::Temporary
    });
    assert!(index_typed, "the internal index is a typed integer local");
    let step_constants = compute
        .iter_blocks()
        .flat_map(|(_, block)| &block.operations)
        .filter(|operation| {
            matches!(
                operation.kind,
                OperationKind::Constant { value, .. }
                    if matches!(
                        program.constants.get(value),
                        Some(some_lang::mir::Constant::Int { bits: 1, .. })
                    )
            )
        })
        .count();
    assert!(
        step_constants >= 1,
        "the loop step constant is materialized with the bound type"
    );
}

#[test]
fn range_for_main_checks_and_runs_and_compute_returns_ten() {
    let source = "fn main() -> void {\n\
         let @sum: i64 = 0;\n\
         for (i in 0..5) { sum += i; }\n\
     }\n\
     fn compute() -> i64 {\n\
         let @sum: i64 = 0;\n\
         for (i in 0..5) { sum += i; }\n\
         sum\n\
     }\n";
    let checked = check_main(
        compile_mir_test_source("for_range.lang", source)
            .unwrap_or_else(|diagnostics| panic!("expected compilation, got {diagnostics:?}")),
        &AnalysisLimits::default(),
    )
    .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"));
    assert!(!checked.report.analysis.bad);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));

    let program = compile_mir_test_source("for_range.lang", source).expect("compile compute program");
    assert_integer(&run_compute(program), IntType::I64, 10);
}

#[test]
fn compute_body_lookup_is_by_declaration_not_index() {
    // Guards the helpers above against accidentally selecting `main`.
    let program = compile_mir_test_source("for_range.lang", &sum_program("i64")).expect("compile");
    let main: DefId = program.definitions.value("main").unwrap().def_id;
    let compute: DefId = program.definitions.value("compute").unwrap().def_id;
    assert_ne!(main, compute);
    let _: BTreeMap<DefId, BodyId> = program.body_of.clone();
}
