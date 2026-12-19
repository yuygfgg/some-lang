//! Regression tests for interprocedural capability boundaries.
//!
//! The suite covers
//! reference-parameter call/return, shared-holder accounting, caller argument
//! temporaries, exclusive-target restoration, and recursion.

#[path = "support/program.rs"]
pub mod program;
mod support;

use std::collections::BTreeMap;

use program::{body_id, checked as accepts, compile, returned};
use some_lang::analysis::{
    analyze_program, prepare_body_shape, AnalysisFailure, AnalysisLimits, PreparedBodyShapeTable,
    ProgramAnalysis, RoleAllocator,
};
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{analyze_main, check_main, dump_analysis, CompiledProgram};
use some_lang::ids::{BodyId, CallSiteId};
use some_lang::mir::{BodyKind, CallArgument, CallTarget, Operand, TypedBody};
use some_lang::runtime::{ExecutionLimits, Machine, ObservedValue, RuntimeLayouts, RuntimeProgram};
use some_lang::types::definitions::Definitions as TypeDefinitions;
use some_lang::types::{IntType, ParameterContract, RefMode};
use support::mir_builder::ProgramBuilder;

fn rejects(name: &str, text: &str) -> Vec<Diagnostic> {
    let program = compile(name, text);
    match check_main(program, &AnalysisLimits::default()) {
        Ok(_) => panic!("expected `{name}` to be rejected"),
        Err(diagnostics) => diagnostics,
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

fn execute_function(program: CompiledProgram, name: &str) -> ObservedValue {
    let body = body_id(&program, name);
    let runtime = RuntimeProgram::new(
        program.signatures,
        program.constants,
        program.types,
        RuntimeLayouts::new(),
        program.bodies,
    );
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    returned(machine.execute(body))
}

fn has_capability(diagnostics: &[Diagnostic], code: CapabilityCode) -> bool {
    diagnostics
        .iter()
        .any(|d| d.code == DiagnosticCode::Capability(code))
}

#[test]
fn a_shared_subslice_keeps_its_absolute_range_across_calls() {
    let source = r#"
import /fmt/raw as out;
fn first(s: &[i64]) -> i64 { s[0] }
fn relay(s: &[i64]) -> i64 { first(s) }
fn main() -> void {
    let @a: Array<i64> = [1, 2, 3];
    drop a[0];
    out::write_i64(relay(&a[1..3]));
}
"#;
    accepts("subslice_forward.lang", source);
    let hole = source.replace(
        "out::write_i64(relay(&a[1..3]));",
        "out::write_i64(relay(&a[1..3])); out::write_i64(a[0]);",
    );
    assert!(has_capability(
        &rejects("subslice_owner_hole.lang", &hole),
        CapabilityCode::PartialInitialization
    ));
}

#[test]
fn an_owned_array_passes_each_reference_to_its_index_and_releases_unused_ones() {
    accepts(
        "array_reference_arguments.lang",
        r#"
import /fmt/raw as out;
fn write(a: Array<&mut i64>) -> void { *a[1] = 7; }
fn main() -> void {
    let @x = 1;
    let @y = 2;
    let a: Array<&mut i64> = [&mut x, &mut y];
    write(move a);
    out::write_i64(x);
    out::write_i64(y);
}
"#,
    );
}

#[test]
fn touch_shared_reference_is_accepted() {
    accepts(
        "touch.lang",
        "fn touch(r: &i64) -> void { }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &x;\n\
             touch(r);\n\
             drop r;\n\
         }\n",
    );
}

#[test]
fn read_result_is_used_and_accepted() {
    accepts(
        "read.lang",
        "fn read(r: &i64) -> i64 { *r }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &x;\n\
             let a: i64 = read(r);\n\
             drop r;\n\
             let y: i64 = move x;\n\
         }\n",
    );
}

#[test]
fn shared_reference_can_be_read_twice_and_then_target_moved() {
    accepts(
        "read_twice.lang",
        "fn read(r: &i64) -> i64 { *r }\n\
         fn main() -> void {\n\
             let @x: i64 = 7;\n\
             let r = &x;\n\
             let a: i64 = read(r);\n\
             let b: i64 = read(r);\n\
             drop r;\n\
             let y: i64 = move x;\n\
         }\n",
    );
}

#[test]
fn same_shared_reference_can_be_touched_twice() {
    accepts(
        "reuse.lang",
        "fn touch(r: &i64) -> void { }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &x;\n\
             touch(r);\n\
             touch(r);\n\
             drop r;\n\
             let y: i64 = move x;\n\
         }\n",
    );
}

#[test]
fn touch_two_references_then_move_each_target() {
    accepts(
        "two_targets.lang",
        "fn touch(r: &i64) -> void { }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let @y: i64 = 2;\n\
             let rx = &x;\n\
             let ry = &y;\n\
             touch(rx);\n\
             touch(rx);\n\
             touch(ry);\n\
             drop rx;\n\
             let a: i64 = move x;\n\
             drop ry;\n\
             let b: i64 = move y;\n\
         }\n",
    );
}

#[test]
fn value_and_shared_reference_arguments_are_accepted_together() {
    accepts(
        "mixed.lang",
        "fn observe(x: i64, r: &i64) -> void { }\n\
         fn main() -> void {\n\
             let @a: i64 = 1;\n\
             let r = &a;\n\
             observe(a, r);\n\
             drop r;\n\
             let b: i64 = move a;\n\
         }\n",
    );
}

#[test]
fn exclusive_reference_move_then_target_move_is_accepted() {
    accepts(
        "set.lang",
        "fn set(p: &mut i64, v: i64) -> void { *p = v; }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             set(move r, 5);\n\
             let y: i64 = move x;\n\
         }\n",
    );
}

#[test]
fn surviving_external_shared_loan_still_blocks_the_move() {
    // Without the second loan the same body is accepted.
    accepts(
        "one_loan.lang",
        "fn touch(r: &i64) -> void { }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &x;\n\
             touch(r);\n\
             drop r;\n\
             let y: i64 = move x;\n\
         }\n",
    );

    let diagnostics = rejects(
        "external_loan.lang",
        "fn touch(r: &i64) -> void { }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &x;\n\
             let s = &x;\n\
             touch(r);\n\
             drop r;\n\
             let y: i64 = move x;\n\
             drop s;\n\
         }\n",
    );
    assert!(
        has_capability(&diagnostics, CapabilityCode::ConflictingBorrow),
        "expected a capability rejection, got {diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("move")),
        "the surviving external loan must block the move, got {diagnostics:?}"
    );
}

#[test]
fn exclusive_parameter_that_leaves_target_vacant_is_rejected() {
    let diagnostics = rejects(
        "vacating_callee.lang",
        "fn take(p: &mut i64) -> i64 {\n\
             let v: i64 = move *p;\n\
             v\n\
         }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             let v: i64 = take(move r);\n\
         }\n",
    );
    assert!(
        has_capability(&diagnostics, CapabilityCode::VacancyViolation),
        "expected a capability rejection, got {diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("borrowed target")),
        "expected the ordinary target-full contract to fail, got {diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| !diagnostic.primary.is_synthetic()),
        "the vacancy diagnostic should point to the failing call, got {diagnostics:?}"
    );
}

#[test]
fn analysis_dump_exposes_bad_point_evidence() {
    let program = compile(
        "dump.lang",
        "fn touch(r: &i64) -> void { }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &x;\n\
             touch(r);\n\
             drop r;\n\
         }\n",
    );
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let mut dump = String::new();
    dump_analysis(&report, &mut dump).expect("dump");
    assert!(dump.contains("bad-points:"));
}

#[test]
fn factorial_and_mutual_recursion_are_accepted() {
    accepts(
        "recursion.lang",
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
         }\n",
    );
}

#[test]
fn nonreturning_recursion_is_not_bad() {
    let program = compile(
        "spin.lang",
        "fn spin() -> void { spin(); }\n\
         fn main() -> void { spin(); }\n",
    );
    let report = analyze_main(&program, &AnalysisLimits::default()).expect("analysis");
    let root = report.analysis.roots[0];
    let data = report.analysis.contexts.get(root).expect("root context");
    assert!(!data.bad, "non-returning recursion must not be Bad");
    assert!(data.exits.is_empty());
}

#[test]
fn pick_with_value_and_reference_callers_is_accepted() {
    accepts(
        "pick.lang",
        "fn pick(x: i64) -> i64 { x }\n\
         fn c1() -> i64 { pick(1) }\n\
         fn c2() -> i64 { pick(2) }\n\
         fn c3(x: i64, r: &i64) -> i64 { pick(x) }\n\
         fn main() -> void {\n\
             let a: i64 = c1();\n\
             let b: i64 = c2();\n\
             let @x: i64 = 3;\n\
             let r = &x;\n\
             let c: i64 = c3(x, r);\n\
             drop r;\n\
         }\n",
    );
}

#[test]
fn pick_callers_share_one_context_and_a_borrowing_caller_is_separate() {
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
    let pick_body = pick_builder.finish();
    pb.add_body(pick_body);

    let void_ty = pb.void_type();
    let mut plain_callers = Vec::new();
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
        plain_callers.push(caller);
    }

    let reference_ty = pb.reference_type(RefMode::Shared, i64_ty);
    let signature = pb.register_signature(Vec::new(), i64_ty, BodyKind::Function);
    let mut builder = pb.body_builder(signature, BodyKind::Function);
    let borrowing_caller = builder.body_id();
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
    builder.set_current(entry);
    builder.emit_storage_live(ret);
    for (site, caller_id, continuation) in [
        (0_u32, plain_callers[0], first),
        (1, plain_callers[1], second),
        (2, borrowing_caller, third),
    ] {
        let destination = builder.binding(i64_ty, scope);
        let destination_place = builder.direct_place(destination);
        builder.emit_storage_live(destination);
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
    let pick_contexts: Vec<_> = analysis
        .contexts
        .iter()
        .filter(|(_, data)| data.key().body == pick_id)
        .map(|(context, _)| context)
        .collect();
    assert_eq!(
        pick_contexts.len(),
        2,
        "two plain callers share one context; the borrowing caller is separate"
    );
    let shared_context = pick_contexts
        .iter()
        .find(|context| {
            analysis
                .waiters
                .iter()
                .filter(|(_, waiter)| waiter.callee == **context)
                .count()
                == 2
        })
        .expect("plain callers share one callee context");
    assert!(pick_contexts
        .iter()
        .any(|context| context != shared_context));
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

#[test]
fn read_and_set_execute_with_the_expected_numeric_results() {
    let read = compile(
        "read_exec.lang",
        "fn read(r: &i64) -> i64 { *r }\n\
         fn read_demo() -> i64 {\n\
             let @x: i64 = 9;\n\
             let r = &x;\n\
             let a: i64 = read(r);\n\
             drop r;\n\
             let y: i64 = move x;\n\
             a\n\
         }\n\
         fn main() -> void { let v: i64 = read_demo(); }\n",
    );
    check_main(read, &AnalysisLimits::default()).expect("read demo analysis");
    let read = compile(
        "read_exec.lang",
        "fn read(r: &i64) -> i64 { *r }\n\
         fn read_demo() -> i64 {\n\
             let @x: i64 = 9;\n\
             let r = &x;\n\
             let a: i64 = read(r);\n\
             drop r;\n\
             let y: i64 = move x;\n\
             a\n\
         }\n\
         fn main() -> void { let v: i64 = read_demo(); }\n",
    );
    assert!(integer_i64(&execute_function(read, "read_demo"), 9));

    let set = compile(
        "set_exec.lang",
        "fn set(p: &mut i64, v: i64) -> void { *p = v; }\n\
         fn set_demo() -> i64 {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             set(move r, 5);\n\
             move x\n\
         }\n\
         fn main() -> void { let v: i64 = set_demo(); }\n",
    );
    check_main(set, &AnalysisLimits::default()).expect("set demo analysis");
    let set = compile(
        "set_exec.lang",
        "fn set(p: &mut i64, v: i64) -> void { *p = v; }\n\
         fn set_demo() -> i64 {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             set(move r, 5);\n\
             move x\n\
         }\n\
         fn main() -> void { let v: i64 = set_demo(); }\n",
    );
    assert!(integer_i64(&execute_function(set, "set_demo"), 5));
}

#[test]
fn simultaneous_accessor_results_keep_their_own_lenders() {
    let source = r#"
        import /fmt/raw as out;
        struct Owner { data: Array<u8>; }
        fn bytes(x: &Owner) -> &[u8] { &(*x).data[..] }
        fn main() -> void {
            let @a = Owner { data: [65] };
            let b = Owner { data: [66] };
            let first = bytes(&a);
            let second = bytes(&b);
            out::write_bytes(second);
            drop second;
            drop b;
            out::write_bytes(first);
        }"#;
    assert_eq!(program::run("two_views.lang", source), b"BA");
    for change in ["drop a;", "clear(&mut a.data);"] {
        program::capability_rejection(
            "live_view.lang",
            &source.replace(
                "out::write_bytes(first);",
                &format!("{change} out::write_bytes(first);"),
            ),
        );
    }
}

#[test]
fn a_selected_shared_argument_keeps_every_possible_owner_borrowed() {
    let source = r#"
        import /fmt/raw as out;
        struct Owner { data: Array<u8>; }
        fn bytes(x: &Owner) -> &[u8] { &(*x).data[..] }
        fn select(xs: &[&Owner], i: usize) -> &[u8] { bytes(xs[i]) }
        fn main() -> void {
            let @a = Owner { data: [65] };
            let @b = Owner { data: [66] };
            let view = select(&[&a, &b], 1);
            out::write_bytes(view);
        }"#;
    assert_eq!(program::run("select_view.lang", source), b"B");
    for change in [
        "drop a;",
        "drop b;",
        "clear(&mut a.data);",
        "clear(&mut b.data);",
    ] {
        program::capability_rejection(
            "selected_owner.lang",
            &source.replace(
                "out::write_bytes(view);",
                &format!("{change} out::write_bytes(view);"),
            ),
        );
    }
}
