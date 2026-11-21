//! Interprocedural tabulation, driver integration, and recursion tests.

mod support;

use std::collections::BTreeMap;

use some_lang::analysis::{
    analyze_program, prepare_body_shape, AnalysisFailure, AnalysisLimits, PreparedBodyShapeTable,
    ProgramAnalysis, RoleAllocator,
};
use some_lang::diagnostic::{DiagnosticCode, ResourceLimitCode};
use some_lang::driver::{
    analyze_main, check_main, compile_mir_test_source, dump_analysis, execute_checked, AnalysisReport,
    CompiledProgram,
};
use some_lang::ids::{BodyId, CallSiteId};
use some_lang::mir::{BodyKind, CallArgument, CallTarget, Operand, TerminatorKind, TypedBody};
use some_lang::runtime::{
    ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, RuntimeLayouts, RuntimeProgram,
};
use some_lang::types::definitions::Definitions as TypeDefinitions;
use some_lang::types::{IntType, ParameterContract, RefMode};
use support::mir_builder::ProgramBuilder;

fn compile(text: &str) -> CompiledProgram {
    compile_mir_test_source("interprocedural.lang", text).unwrap_or_else(|diagnostics| {
        panic!("expected a compiled program, got {diagnostics:?}");
    })
}

#[test]
fn a_constant_comparison_loop_has_the_same_status_in_both_solvers() {
    let program = compile("fn main() -> void { while (1 == 1) { } }");
    let limits = AnalysisLimits::default();
    let report = analyze_main(&program, &limits).unwrap();
    let body = &program.bodies[0];
    let prepared = report.bodies_prepared.get(body.id).unwrap();
    let solo = some_lang::analysis::solver::analyze_body(body, &prepared.shape, &limits).unwrap();
    assert!(solo.return_states.is_empty() && solo.may_abort);
    assert!(report
        .analysis
        .contexts
        .get(report.root)
        .unwrap()
        .exits
        .is_empty());
    assert!(report.analysis.may_abort);
}

#[test]
fn a_generator_abort_is_observed_only_on_the_resume_that_reaches_it() {
    for count in 0..=2 {
        let resume = "{ let item = next(&mut frame); drop item; }".repeat(count);
        let program = compile(&format!(
            "gen g() -> i64 {{ yield 1; abort(); }}
             fn main() -> void {{ let @frame = g(); {resume} }}"
        ));
        let report = analyze_main(&program, &AnalysisLimits::default()).unwrap();
        assert!(!report.analysis.bad);
        assert_eq!(report.analysis.may_abort, count == 2);
    }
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

fn integer_i64(value: &ObservedValue, expected: u64) -> bool {
    matches!(
        value,
        ObservedValue::Integer {
            ty: IntType::I64,
            bits,
        } if *bits == expected
    )
}

fn prepare_all(program: &CompiledProgram) -> PreparedBodyShapeTable {
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    let bodies: BTreeMap<BodyId, &TypedBody> =
        program.bodies.iter().map(|body| (body.id, body)).collect();
    let declared: BTreeMap<BodyId, some_lang::ids::SignatureId> = program
        .body_of
        .iter()
        .filter_map(|(definition, body)| {
            program
                .definitions
                .signature_for(*definition)
                .map(|signature| (*body, signature.id))
        })
        .collect();
    for (body_id, body) in bodies {
        let adjusted = declared
            .get(&body_id)
            .copied()
            .filter(|signature| *signature != body.signature)
            .map(|signature| {
                let mut clone = body.clone();
                clone.signature = signature;
                clone
            });
        let input = adjusted.as_ref().unwrap_or(body);
        prepared.insert(
            prepare_body_shape(input, &program.types, &program.definitions, &mut allocator)
                .unwrap(),
        );
    }
    prepared
}

fn analyze_source_root(
    program: &mut CompiledProgram,
    root: BodyId,
    limits: &AnalysisLimits,
) -> Result<ProgramAnalysis, AnalysisFailure> {
    let prepared = prepare_all(program);
    let bodies: BTreeMap<BodyId, TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let definitions = program.definitions.clone();
    analyze_program(
        root,
        &bodies,
        &prepared,
        &mut program.types,
        &definitions,
        limits,
    )
}

fn analyze_test_program(
    program: support::mir_builder::TestProgram,
    root: BodyId,
    limits: &AnalysisLimits,
) -> Result<ProgramAnalysis, AnalysisFailure> {
    let bodies: BTreeMap<BodyId, TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    let definitions = TypeDefinitions::new();
    for body in bodies.values() {
        prepared.insert(
            prepare_body_shape(body, &program.types, &definitions, &mut allocator).unwrap(),
        );
    }
    let mut types = program.types;
    analyze_program(root, &bodies, &prepared, &mut types, &definitions, limits)
}

fn contexts_for_body(analysis: &ProgramAnalysis, body: BodyId) -> Vec<some_lang::ids::ContextId> {
    analysis
        .contexts
        .iter()
        .filter(|(_, data)| data.key().body == body)
        .map(|(context, _)| context)
        .collect()
}

fn context_body(analysis: &ProgramAnalysis, context: some_lang::ids::ContextId) -> BodyId {
    analysis.contexts.get(context).unwrap().key().body
}

fn calls(body: &TypedBody) -> Vec<&TerminatorKind> {
    body.iter_blocks()
        .filter_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Call { .. } => Some(&block.terminator.kind),
            _ => None,
        })
        .collect()
}

fn call_arguments(body: &TypedBody) -> Vec<Vec<CallArgument>> {
    body.iter_blocks()
        .filter_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Call { arguments, .. } => Some(arguments.clone()),
            _ => None,
        })
        .collect()
}

fn call_targets(body: &TypedBody) -> Vec<CallTarget> {
    body.iter_blocks()
        .filter_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Call { target, .. } => Some(target.clone()),
            _ => None,
        })
        .collect()
}

#[test]
fn direct_call_checks_and_executes_and_arguments_are_ordered_once() {
    let program = compile(
        "fn add(a: i64, b: i64) -> i64 { a + b }\n\
         fn main() -> void { let r: i64 = add(1, 2); }\n\
         fn compute() -> i64 { add(10, 20) }\n",
    );
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    assert!(!report.analysis.bad);
    let add = body_id(&program, "add");
    assert_eq!(contexts_for_body(&report.analysis, add).len(), 1);

    let compute = body_id(&program, "compute");
    let compute_body = program
        .bodies
        .iter()
        .find(|body| body.id == compute)
        .expect("compute body");
    let calls = calls(compute_body);
    assert_eq!(calls.len(), 1);
    let arguments = call_arguments(compute_body);
    assert_eq!(arguments.len(), 1);
    assert_eq!(arguments[0].len(), 2);
    assert_eq!(call_targets(compute_body), vec![CallTarget::Direct(add)]);

    let runtime = RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    );
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(compute)), 30));
}

#[test]
fn alpha_equivalent_callers_reuse_one_callee_context_and_keep_destinations() {
    let mut pb = ProgramBuilder::new();
    let i64_ty = pb.integer_type(IntType::I64);
    let i64_contract = ParameterContract {
        passing_type: i64_ty,
        permits_vacancy_on_error: false,
    };
    let pick_sig = pb.register_signature(vec![i64_contract], i64_ty, BodyKind::Function);
    let mut pick_builder = pb.body_builder(pick_sig, BodyKind::Function);
    let pick_id = pick_builder.body_id();
    let pick_scope = pick_builder.root_scope();
    let pick_parameter = pick_builder.parameter(i64_ty, pick_scope);
    let pick_parameter_place = pick_builder.direct_place(pick_parameter);
    let pick_return = pick_builder.return_local(i64_ty, pick_scope);
    let pick_return_place = pick_builder.direct_place(pick_return);
    pick_builder.block();
    pick_builder.emit_storage_live(pick_parameter);
    pick_builder.emit_storage_live(pick_return);
    pick_builder.emit_move(pick_parameter_place, pick_return_place);
    pick_builder.return_();
    let body = pick_builder.finish();
    pb.add_body(body);

    let void_ty = pb.void_type();
    let mut callers = Vec::new();
    for (site, value) in [(0_u32, 1_u128), (1, 2)] {
        let signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
        let mut builder = pb.body_builder(signature, BodyKind::Function);
        let caller = builder.body_id();
        let scope = builder.root_scope();
        let ret = builder.return_local(i64_ty, scope);
        let ret_place = builder.direct_place(ret);
        let entry = builder.block();
        let continuation = builder.block();
        builder.set_current(entry);
        builder.emit_storage_live(ret);
        let constant = builder.int_constant(i64_ty, value);
        builder.call(
            CallSiteId::from_u32(site),
            CallTarget::Direct(pick_id),
            vec![CallArgument::value(Operand::Constant(constant))],
            ret_place,
            continuation,
        );
        builder.set_current(continuation);
        builder.return_();
        let body = builder.finish();
        pb.add_body(body);
        callers.push(caller);
    }

    let reference_ty = pb.reference_type(RefMode::Shared, i64_ty);
    let signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut builder = pb.body_builder(signature, BodyKind::Function);
    let third_caller = builder.body_id();
    let scope = builder.root_scope();
    let ret = builder.return_local(i64_ty, scope);
    let ret_place = builder.direct_place(ret);
    let x = builder.binding(i64_ty, scope);
    let x_place = builder.direct_place(x);
    let reference = builder.binding(reference_ty, scope);
    let reference_place = builder.direct_place(reference);
    let entry = builder.block();
    let continuation = builder.block();
    builder.set_current(entry);
    builder.emit_storage_live(ret);
    builder.emit_storage_live(x);
    builder.emit_storage_live(reference);
    let three = builder.int_constant(i64_ty, 3);
    builder.emit_constant(three, x_place);
    builder.emit_borrow(x_place, RefMode::Shared, reference_place);
    builder.call(
        CallSiteId::from_u32(2),
        CallTarget::Direct(pick_id),
        vec![CallArgument::value(Operand::local(x))],
        ret_place,
        continuation,
    );
    builder.set_current(continuation);
    builder.emit_drop(reference_place, some_lang::mir::CleanupReason::ExplicitDrop);
    builder.return_();
    let body = builder.finish();
    pb.add_body(body);

    let signature = pb.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut builder = pb.body_builder(signature, BodyKind::Function);
    let main_id = builder.body_id();
    let scope = builder.root_scope();
    let ret = builder.return_local(void_ty, scope);
    let _ret_place = builder.direct_place(ret);
    let entry = builder.block();
    let first = builder.block();
    let second = builder.block();
    let third = builder.block();
    let mut destinations = Vec::new();
    builder.set_current(entry);
    builder.emit_storage_live(ret);
    for (site, caller_id, continuation) in [
        (0_u32, callers[0], first),
        (1, callers[1], second),
        (2, third_caller, third),
    ] {
        let destination = builder.binding(i64_ty, scope);
        let destination_place = builder.direct_place(destination);
        builder.emit_storage_live(destination);
        destinations.push(destination_place);
        builder.call(
            CallSiteId::from_u32(site),
            CallTarget::Direct(caller_id),
            Vec::new(),
            destination_place,
            continuation,
        );
        builder.set_current(continuation);
    }
    builder.return_();
    let body = builder.finish();
    pb.add_body(body);

    let analysis = analyze_test_program(pb.finish(), main_id, &AnalysisLimits::default())
        .expect("program analysis");
    assert!(!analysis.bad);
    let pick_contexts = contexts_for_body(&analysis, pick_id);
    assert_eq!(
        pick_contexts.len(),
        2,
        "one shared and one loan-bearing context"
    );

    let mut waiters_by_callee: BTreeMap<some_lang::ids::ContextId, Vec<_>> = BTreeMap::new();
    for (_, waiter) in analysis.waiters.iter() {
        if context_body(&analysis, waiter.callee) == pick_id {
            waiters_by_callee
                .entry(waiter.callee)
                .or_default()
                .push(waiter);
        }
    }
    assert_eq!(waiters_by_callee.len(), 2);
    let shared = waiters_by_callee
        .values()
        .find(|waiters| waiters.len() == 2)
        .expect("shared callee has two waiters");
    assert_ne!(shared[0].caller, shared[1].caller);
    assert!(
        shared[0].mapping.caller_destination_slot != shared[1].mapping.caller_destination_slot,
        "each caller keeps its own destination slot"
    );
    let third = waiters_by_callee
        .values()
        .find(|waiters| waiters.len() == 1)
        .expect("third caller has its own context");
    assert_eq!(
        third[0].caller,
        analysis
            .contexts
            .iter()
            .find(|(_, data)| data.key().body == third_caller)
            .map(|(context, _)| context)
            .expect("third caller context")
    );
}

#[test]
fn shared_reference_return_replaces_caller_state_and_external_loan_still_blocks() {
    fn fixture(keep_external: bool) -> (support::mir_builder::TestProgram, BodyId) {
        let mut pb = ProgramBuilder::new();
        let i64_ty = pb.integer_type(IntType::I64);
        let void_ty = pb.void_type();
        let reference_ty = pb.reference_type(RefMode::Shared, i64_ty);
        let hold_sig = pb.register_signature(
            vec![ParameterContract {
                passing_type: reference_ty,
                permits_vacancy_on_error: false,
            }],
            void_ty,
            BodyKind::Function,
        );
        let mut hold = pb.body_builder(hold_sig, BodyKind::Function);
        let hold_id = hold.body_id();
        let hold_scope = hold.root_scope();
        let parameter = hold.parameter(reference_ty, hold_scope);
        let _parameter_place = hold.direct_place(parameter);
        let ret = hold.return_local(void_ty, hold_scope);
        let ret_place = hold.direct_place(ret);
        hold.block();
        hold.emit_storage_live(parameter);
        hold.emit_storage_live(ret);
        let unit = hold.unit_constant();
        hold.emit_constant(unit, ret_place);
        hold.return_();
        let body = hold.finish();
        pb.add_body(body);

        let caller_sig = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
        let mut caller = pb.body_builder(caller_sig, BodyKind::Function);
        let caller_id = caller.body_id();
        let scope = caller.root_scope();
        let ret = caller.return_local(i64_ty, scope);
        let ret_place = caller.direct_place(ret);
        let x = caller.binding(i64_ty, scope);
        let x_place = caller.direct_place(x);
        let internal = caller.binding(reference_ty, scope);
        let internal_place = caller.direct_place(internal);
        let entry = caller.block();
        let continuation = caller.block();
        caller.set_current(entry);
        caller.emit_storage_live(ret);
        caller.emit_storage_live(x);
        caller.emit_storage_live(internal);
        let one = caller.int_constant(i64_ty, 1);
        caller.emit_constant(one, x_place);
        caller.emit_borrow(x_place, RefMode::Shared, internal_place);
        let external_place = if keep_external {
            let external = caller.binding(reference_ty, scope);
            let place = caller.direct_place(external);
            caller.emit_storage_live(external);
            caller.emit_borrow(x_place, RefMode::Shared, place);
            Some(place)
        } else {
            None
        };
        caller.call(
            CallSiteId::from_u32(0),
            CallTarget::Direct(hold_id),
            vec![CallArgument::reference(
                Operand::local(internal),
                RefMode::Shared,
            )],
            ret_place,
            continuation,
        );
        caller.set_current(continuation);
        caller.emit_drop(internal_place, some_lang::mir::CleanupReason::ExplicitDrop);
        caller.emit_move(x_place, ret_place);
        let _ = external_place;
        caller.return_();
        let body = caller.finish();
        pb.add_body(body);
        (pb.finish(), caller_id)
    }

    let (program, caller) = fixture(false);
    let analysis =
        analyze_test_program(program, caller, &AnalysisLimits::default()).expect("analysis");
    assert!(!analysis.bad, "internal loan ends before the move");
    assert!(!analysis
        .contexts
        .get(analysis.roots[0])
        .expect("root")
        .exits
        .is_empty());

    let (program, caller) = fixture(true);
    let analysis =
        analyze_test_program(program, caller, &AnalysisLimits::default()).expect("analysis");
    assert!(analysis.bad, "a surviving external loan blocks the move");
}

#[test]
fn factorial_and_mutual_recursion_converge_and_execute() {
    let program = compile(
        "fn factorial(n: i64) -> i64 {\n\
             if (n <= 1) { 1 } else { n * factorial(n - 1) }\n\
         }\n\
         fn is_even(n: i64) -> bool {\n\
             if (n == 0) { true } else { is_odd(n - 1) }\n\
         }\n\
         fn is_odd(n: i64) -> bool {\n\
             if (n == 0) { false } else { is_even(n - 1) }\n\
         }\n\
         fn main() -> void {\n\
             let a: i64 = factorial(5);\n\
             let b = is_even(4);\n\
         }\n\
         fn compute() -> i64 { factorial(5) }\n",
    );
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    assert!(!report.analysis.bad);
    let factorial = body_id(&program, "factorial");
    assert_eq!(contexts_for_body(&report.analysis, factorial).len(), 1);

    let factorial_body = program
        .bodies
        .iter()
        .find(|body| body.id == factorial)
        .expect("factorial body");
    let recursive_calls = recursive_call_count(factorial_body, factorial);
    assert_eq!(recursive_calls, 1);

    let compute = body_id(&program, "compute");
    let runtime = RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    );
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    assert!(integer_i64(&returned(machine.execute(compute)), 120));

    let mut limited = Machine::new(&runtime, ExecutionLimits::with_instruction_limit(5));
    assert!(matches!(
        limited.execute(compute),
        ExecutionOutcome::Incomplete { .. }
    ));
}

fn recursive_call_count(body: &TypedBody, target: BodyId) -> usize {
    body.iter_blocks()
        .filter(|(_, block)| {
            matches!(
                &block.terminator.kind,
                TerminatorKind::Call {
                    target: CallTarget::Direct(callee),
                    ..
                } if *callee == target
            )
        })
        .count()
}

#[test]
fn a_caller_inherits_divergence_even_when_another_branch_returns() {
    for branch in ["while (true) { }", "while (true) { touch(); }", "spin();"] {
        let source = format!(
            "fn spin() -> void {{ spin(); }} fn touch() -> void {{ }}
            fn maybe(b: bool) -> void {{ if (b) {{ {branch} }} }}
            fn flag() -> bool {{ let a: [i64; 1] = [0]; a[0] != 0 }}
            fn main() -> void {{ maybe(flag()); }}"
        );
        let report = analyze_main(&compile(&source), &AnalysisLimits::default()).unwrap();
        assert!(report.analysis.may_abort, "{branch}");
    }
}

#[test]
fn safe_nontermination_has_no_exits_but_is_not_bad() {
    let mut program = compile(
        "fn spin() -> void { spin(); }\n\
         fn main() -> void { spin(); }\n",
    );
    let spin = body_id(&program, "spin");
    let analysis =
        analyze_source_root(&mut program, spin, &AnalysisLimits::default()).expect("analysis");
    let root = analysis.roots[0];
    let root_data = analysis.contexts.get(root).expect("root");
    assert!(!root_data.bad);
    assert!(root_data.exits.is_empty());

    let check = compile(
        "fn spin() -> void { spin(); }\n\
         fn main() -> void { spin(); }\n",
    );
    assert!(check_main(check, &AnalysisLimits::default()).is_ok());
}

#[test]
fn invalid_prefix_before_recursion_is_bad() {
    let mut program = compile(
        "fn loop_bad(n: i64) -> i64 {\n\
             let @x: i64 = 1;\n\
             let y: i64 = move x;\n\
             let z: i64 = x;\n\
             loop_bad(n)\n\
         }\n\
         fn main() -> void { let r: i64 = loop_bad(1); }\n",
    );
    let loop_bad = body_id(&program, "loop_bad");
    let analysis =
        analyze_source_root(&mut program, loop_bad, &AnalysisLimits::default()).expect("analysis");
    assert!(analysis.bad);
}

#[test]
fn status_propagates_without_exits() {
    let mut program = compile(
        "fn bad() -> i64 {\n\
             let @x: i64 = 1;\n\
             let y: i64 = move x;\n\
             let z: i64 = x;\n\
             0\n\
         }\n\
         fn main() -> void { let r: i64 = bad(); }\n",
    );
    let bad = body_id(&program, "bad");
    let analysis =
        analyze_source_root(&mut program, bad, &AnalysisLimits::default()).expect("analysis");
    let bad_context = contexts_for_body(&analysis, bad)[0];
    let bad_data = analysis.contexts.get(bad_context).expect("bad context");
    assert!(bad_data.bad);
    assert!(bad_data.exits.is_empty());

    let mut pb = ProgramBuilder::new();
    let void_ty = pb.void_type();
    let stop_sig = pb.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut stop_builder = pb.body_builder(stop_sig, BodyKind::Function);
    let stop = stop_builder.body_id();
    let stop_scope = stop_builder.root_scope();
    let stop_ret = stop_builder.return_local(void_ty, stop_scope);
    let stop_ret_place = stop_builder.direct_place(stop_ret);
    stop_builder.block();
    stop_builder.emit_storage_live(stop_ret);
    let unit = stop_builder.unit_constant();
    stop_builder.emit_constant(unit, stop_ret_place);
    stop_builder.abort();
    let stop_body = stop_builder.finish();
    pb.add_body(stop_body);

    let main_sig = pb.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut main_builder = pb.body_builder(main_sig, BodyKind::Function);
    let main = main_builder.body_id();
    let main_scope = main_builder.root_scope();
    let main_ret = main_builder.return_local(void_ty, main_scope);
    let main_ret_place = main_builder.direct_place(main_ret);
    let main_dest = main_builder.binding(void_ty, main_scope);
    let main_dest_place = main_builder.direct_place(main_dest);
    let entry = main_builder.block();
    let continuation = main_builder.block();
    main_builder.set_current(entry);
    main_builder.emit_storage_live(main_ret);
    main_builder.emit_storage_live(main_dest);
    main_builder.call(
        CallSiteId::from_u32(0),
        CallTarget::Direct(stop),
        Vec::new(),
        main_dest_place,
        continuation,
    );
    main_builder.set_current(continuation);
    main_builder.emit_move(main_dest_place, main_ret_place);
    main_builder.return_();
    let main_body = main_builder.finish();
    pb.add_body(main_body);

    let analysis =
        analyze_test_program(pb.finish(), main, &AnalysisLimits::default()).expect("analysis");
    let stop_context = contexts_for_body(&analysis, stop)[0];
    let stop_data = analysis.contexts.get(stop_context).expect("abort context");
    assert!(!stop_data.bad);
    assert!(stop_data.may_abort);
    assert!(stop_data.exits.is_empty());
    let main_context = contexts_for_body(&analysis, main)[0];
    let main_data = analysis.contexts.get(main_context).expect("caller context");
    assert!(!main_data.bad);
    assert!(main_data.may_abort);
    assert!(main_data.exits.is_empty());
}

#[test]
fn generic_identity_creates_one_context_per_type_argument() {
    let source = "fn identity<T>(value: T) -> T { move value }\n\
         fn main() -> void {\n\
             let a: i64 = 1;\n\
             let b: i32 = 2;\n\
             let x: i64 = identity::<i64>(a);\n\
             let y: i32 = identity::<i32>(b);\n\
         }\n";
    let mut program = compile(source);
    let identity = body_id(&program, "identity");
    let main = body_id(&program, "main");
    let analysis =
        analyze_source_root(&mut program, main, &AnalysisLimits::default()).expect("analysis");
    assert!(!analysis.bad);
    let identity_contexts = contexts_for_body(&analysis, identity);
    assert_eq!(identity_contexts.len(), 2);
    let mut arguments: Vec<Vec<some_lang::ids::TypeId>> = identity_contexts
        .iter()
        .map(|context| {
            analysis
                .contexts
                .get(*context)
                .unwrap()
                .key()
                .type_arguments
                .clone()
        })
        .collect();
    arguments.sort();
    arguments.dedup();
    assert_eq!(arguments.len(), 2);

    let diagnostics = compile_mir_test_source(
        "move.lang",
        "fn identity<T>(value: T) -> T { move value }\n\
         fn main() -> void {\n\
             let @a: i64 = 1;\n\
             let r = &mut a;\n\
             let x: &mut i64 = identity(r);\n\
         }\n",
    )
    .expect_err("a noncopyable generic argument cannot be read implicitly");
    assert!(diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(_))));
}

#[test]
fn analysis_limits_force_incompleteness_without_acceptance() {
    let source = "fn add(a: i64, b: i64) -> i64 { a + b }\n\
         fn main() -> void { let r: i64 = add(1, 2); }\n";
    let program = compile(source);

    let limits = AnalysisLimits::default().with_max_contexts(1);
    let diagnostics = analyze_main(&program, &limits).expect_err("specialization budget");
    assert!(diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
    )));

    let limits = AnalysisLimits::default().with_max_waiters(0);
    let diagnostics = analyze_main(&program, &limits).expect_err("waiter limit");
    assert!(diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Context)
    )));

    let limits = AnalysisLimits {
        max_work_items: 0,
        ..AnalysisLimits::default()
    };
    let diagnostics = analyze_main(&program, &limits).expect_err("work limit");
    assert!(diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Context)
    )));
}

#[test]
fn repeated_analysis_and_dump_are_deterministic() {
    let program = compile(
        "fn add(a: i64, b: i64) -> i64 { a + b }\n\
         fn main() -> void {\n\
             let a: i64 = add(1, 2);\n\
             let b: i64 = add(3, 4);\n\
         }\n",
    );
    let first = analyze_main(&program, &AnalysisLimits::default()).expect("first");
    let second = analyze_main(&program, &AnalysisLimits::default()).expect("second");
    assert_eq!(first.roots(), second.roots());
    let mut first_dump = String::new();
    dump_analysis(&first, &mut first_dump).expect("first dump");
    let mut second_dump = String::new();
    dump_analysis(&second, &mut second_dump).expect("second dump");
    assert_eq!(first_dump, second_dump);
    assert!(first_dump.contains("status ok"));
    assert!(first_dump.contains("contexts"));
    assert!(first_dump.contains("waiters:"));
    assert!(!first_dump.contains("0x"));

    let checked = check_main(program, &AnalysisLimits::default()).expect("checked");
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
}

trait ReportRoots {
    fn roots(&self) -> Vec<some_lang::ids::ContextId>;
}

impl ReportRoots for AnalysisReport {
    fn roots(&self) -> Vec<some_lang::ids::ContextId> {
        self.analysis.roots.clone()
    }
}
