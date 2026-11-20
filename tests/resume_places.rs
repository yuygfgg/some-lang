//! Resume receiver place lowering, typing, verification, and execution.
//!
//! These tests cover boxed, reborrowed, moved, and closure-parameter frame
//! receivers. They inspect the finalized MIR target place as well as the
//! analysis/runtime path where the capability checker supports it.

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{build_runtime_program, check_main, compile_source, CompiledProgram};
use some_lang::ids::BodyId;
use some_lang::mir::body::{BodyKind, CallTarget, OperationKind, TerminatorKind, TypedBody};
use some_lang::mir::Projection;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};
use some_lang::types::definitions::BuiltinType;
use some_lang::types::{RefMode, TypeKind};

const COUNTER: &str = "gen counter(start: i64, count: i64) -> i64 {\n\
    let @i: i64 = start;\n\
    while (i < count) {\n\
        yield i;\n\
        i += 1;\n\
    }\n\
}\n";

fn compile(text: &str) -> CompiledProgram {
    compile_source("resume_places.lang", text)
        .unwrap_or_else(|diagnostics| panic!("expected compiled source, got {diagnostics:?}"))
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

fn body<'a>(program: &'a CompiledProgram, name: &str) -> &'a TypedBody {
    let id = body_id(program, name);
    program
        .bodies
        .iter()
        .find(|body| body.id == id)
        .unwrap_or_else(|| panic!("missing typed body {id}"))
}

fn resume_calls(body: &TypedBody) -> Vec<(some_lang::ids::PlaceId, usize)> {
    body.iter_blocks()
        .filter_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Call {
                target: CallTarget::GeneratorResume { frame },
                arguments,
                ..
            } => Some((*frame, arguments.len())),
            _ => None,
        })
        .collect()
}

fn generator_body(program: &CompiledProgram) -> BodyId {
    body_id(program, "counter")
}

fn assert_borrow_source_is_boxed_frame(
    program: &CompiledProgram,
    body: &TypedBody,
    source: some_lang::ids::PlaceId,
) {
    let place = body.place(source).expect("borrow source place");
    assert_eq!(
        place.projections,
        vec![Projection::Dereference],
        "the resume borrow must target the box payload"
    );
    let base_ty = body.local_type(place.base).copied().expect("box base type");
    let Some(TypeKind::Nominal {
        definition,
        arguments,
    }) = program.types.get(base_ty)
    else {
        panic!(
            "boxed frame base is not nominal: {:?}",
            program.types.get(base_ty)
        );
    };
    assert_eq!(
        program
            .definitions
            .type_def(*definition)
            .and_then(|definition| definition.builtin()),
        Some(BuiltinType::Box)
    );
    let payload = arguments.first().copied().expect("box payload type");
    match program.types.get(payload) {
        Some(TypeKind::GeneratorFrame {
            body: generator, ..
        }) => {
            assert_eq!(*generator, generator_body(program));
        }
        other => panic!("box payload is not a generator frame: {other:?}"),
    }
}

fn resume_borrow_sources(body: &TypedBody) -> Vec<some_lang::ids::PlaceId> {
    body.iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter_map(|operation| match operation.kind {
            OperationKind::Borrow {
                source,
                mode: RefMode::Exclusive,
                ..
            } => Some(source),
            _ => None,
        })
        .collect()
}

fn assert_place_is_exclusive_frame_reference(
    program: &CompiledProgram,
    body: &TypedBody,
    frame: some_lang::ids::PlaceId,
) {
    let place = body.place(frame).expect("frame place");
    let ty = body
        .local_type(place.base)
        .copied()
        .expect("frame base type");
    match program.types.get(ty) {
        Some(TypeKind::Reference {
            mode: RefMode::Exclusive,
            target,
        }) => match program.types.get(*target) {
            Some(TypeKind::GeneratorFrame {
                body: generator, ..
            }) => {
                assert_eq!(*generator, generator_body(program));
            }
            other => panic!("exclusive reference target is not a generator frame: {other:?}"),
        },
        other => panic!("resume frame is not an exclusive frame reference: {other:?}"),
    }
}

fn assert_place_is_frame(
    program: &CompiledProgram,
    body: &TypedBody,
    frame: some_lang::ids::PlaceId,
) {
    let place = body.place(frame).expect("frame place");
    let ty = body
        .local_type(place.base)
        .copied()
        .expect("frame base type");
    match program.types.get(ty) {
        Some(TypeKind::GeneratorFrame {
            body: generator, ..
        }) => {
            assert_eq!(*generator, generator_body(program));
        }
        other => panic!("resume frame is not a generator frame: {other:?}"),
    }
}

fn checked_output(program: CompiledProgram) -> (ExecutionOutcome, Vec<u8>) {
    let main = body_id(&program, "main");
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected check success, got {diagnostics:?}"));
    assert!(!checked.report.analysis.bad, "analysis reported a bad root");
    let runtime = build_runtime_program(&checked.program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    (outcome, machine.output().to_vec())
}

#[test]
fn boxed_frame_resumes_through_dereferenced_box_place() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @source = boxed(counter(1, 2));\n\
             let a = resume(&mut *source);\n\
             drop a;\n\
         }}\n"
    );
    let program = compile(&text);
    let main = body(&program, "main");
    let calls = resume_calls(main);
    assert_eq!(calls.len(), 1);
    let (frame, arguments) = calls[0];
    assert_eq!(
        arguments, 1,
        "a boxed frame resume passes the exclusive borrow receiver"
    );
    assert_place_is_exclusive_frame_reference(&program, main, frame);
    let borrows = resume_borrow_sources(main);
    assert_eq!(borrows.len(), 1, "analysis must see one resume borrow");
    assert_borrow_source_is_boxed_frame(&program, main, borrows[0]);

    let (outcome, output) = checked_output(program);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
    assert_eq!(output, b"");
}

#[test]
fn boxed_counter_checks_and_runs_after_handle_move() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @source = boxed(counter(1, 3));\n\
             match (resume(&mut *source)) {{\n\
                 Option::Some(item) => {{ print_i64(item); }},\n\
                 Option::None => {{ print_i64(-1); }},\n\
             }}\n\
             let @relocated = move source;\n\
             while (true) {{\n\
                 match (resume(&mut *relocated)) {{\n\
                     Option::Some(item) => {{ print_i64(item); }},\n\
                     Option::None => {{ break; }},\n\
                 }}\n\
             }}\n\
         }}\n"
    );
    let program = compile(&text);
    let main = body(&program, "main");
    let calls = resume_calls(main);
    assert_eq!(calls.len(), 2);
    for (frame, arguments) in calls {
        assert_eq!(arguments, 1);
        assert_place_is_exclusive_frame_reference(&program, main, frame);
    }
    let borrows = resume_borrow_sources(main);
    assert_eq!(borrows.len(), 2, "each boxed resume creates a borrow");
    for source in borrows {
        assert_borrow_source_is_boxed_frame(&program, main, source);
    }
    assert!(main.iter_blocks().any(|(_, block)| block
        .operations
        .iter()
        .any(|operation| matches!(operation.kind, OperationKind::Move { .. }))));

    let (outcome, output) = checked_output(program);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
    assert_eq!(output, b"12");
}

#[test]
fn unboxed_frame_is_moved_into_resume() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let g = counter(1, 2);\n\
             let a = resume(move g);\n\
             drop a;\n\
         }}\n"
    );
    let program = compile(&text);
    let main = body(&program, "main");
    let calls = resume_calls(main);
    assert_eq!(calls.len(), 1);
    let (frame, arguments) = calls[0];
    assert_eq!(arguments, 1);
    assert_place_is_frame(&program, main, frame);
    assert!(main.iter_blocks().any(|(_, block)| block
        .operations
        .iter()
        .any(|operation| matches!(operation.kind, OperationKind::Move { .. }))));

    let (outcome, output) = checked_output(program);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
    assert_eq!(output, b"");
}

#[test]
fn owned_frame_resume_without_an_explicit_move_is_rejected() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let g = counter(1, 2);\n\
             let a = resume(g);\n\
             drop a;\n\
         }}\n"
    );
    let diagnostics = compile_source("resume_places.lang", &text)
        .expect_err("an owned frame resume requires an explicit `move`");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("move required")),
        "{diagnostics:?}"
    );
    assert!(
        !diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "{diagnostics:?}"
    );
}

#[test]
fn resume_through_a_mutable_frame_reference_reborrows_the_frame() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @g = counter(1, 2);\n\
             let frame_ref = &mut g;\n\
             let a = resume(&mut *frame_ref);\n\
             drop a;\n\
         }}\n"
    );
    let program = compile(&text);
    let main = body(&program, "main");
    let calls = resume_calls(main);
    assert_eq!(calls.len(), 1);
    let (frame, arguments) = calls[0];
    assert_eq!(arguments, 1);
    assert_place_is_exclusive_frame_reference(&program, main, frame);

    let (outcome, output) = checked_output(program);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
    assert_eq!(output, b"");
}

#[test]
fn closure_parameter_resume_move_frame_lowers_and_checks() {
    let text = format!(
        "{COUNTER}\
         fn apply<T>(frame: &mut T, @step: fn(&mut T) -> Option<i64>) -> Option<i64> {{\n\
             step(&mut *frame)\n\
         }}\n\
         fn main() -> void {{\n\
             let @g = counter(1, 2);\n\
             let a = apply(&mut g, |frame| resume(move frame));\n\
             match (move a) {{\n\
                 Option::Some(item) => {{ print_i64(item); }},\n\
                 Option::None => {{ print_i64(-1); }},\n\
             }}\n\
         }}\n"
    );
    let program = compile(&text);
    let closure = program
        .bodies
        .iter()
        .find(|body| body.kind == BodyKind::Closure)
        .expect("lowered closure body");
    let calls = resume_calls(closure);
    assert_eq!(calls.len(), 1);
    let (frame, arguments) = calls[0];
    assert_eq!(arguments, 1);
    assert_place_is_exclusive_frame_reference(&program, closure, frame);

    let (outcome, output) = checked_output(program);
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
    assert_eq!(output, b"1");
}

#[test]
fn shared_frame_reference_is_rejected_precisely() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let g = counter(1, 2);\n\
             let shared = &g;\n\
             let a = resume(shared);\n\
         }}\n"
    );
    let diagnostics = compile_source("resume_places.lang", &text)
        .expect_err("shared frame references cannot resume");
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("requires an exclusive reference to a generator frame")),
        "{diagnostics:?}"
    );
}

#[test]
fn non_generator_resume_argument_is_rejected_precisely() {
    let text = "fn main() -> void {\n\
        let @value: i64 = 1;\n\
        let result = resume(&mut value);\n\
    }\n";
    let diagnostics = compile_source("resume_places.lang", text)
        .expect_err("resume of a non-generator must be rejected");
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("`resume` requires a generator frame")),
        "{diagnostics:?}"
    );
    assert!(
        !diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "{diagnostics:?}"
    );
}

#[test]
fn resume_borrow_targets_the_box_payload_generator() {
    let text = format!(
        "{COUNTER}\
         fn main() -> void {{\n\
             let @source = boxed(counter(1, 2));\n\
             let a = resume(&mut *source);\n\
             drop a;\n\
         }}\n"
    );
    let program = compile(&text);
    let main = body(&program, "main");
    let (frame, _) = resume_calls(main)[0];
    assert_place_is_exclusive_frame_reference(&program, main, frame);
    let borrows = resume_borrow_sources(main);
    assert_eq!(borrows.len(), 1);
    assert_borrow_source_is_boxed_frame(&program, main, borrows[0]);
}
#[test]
fn resume_inside_a_generator_body_is_rejected() {
    let text = format!(
        "{COUNTER}\
         gen outer() -> i64 {{\n\
             let g = counter(1, 2);\n\
             let a = resume(&mut g);\n\
             yield 0;\n\
         }}\n\
         fn main() -> void {{}}\n"
    );
    let diagnostics = compile_source("resume_places.lang", &text)
        .expect_err("generator bodies cannot resume other frames");
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("`resume` can only be used in a function or closure body")),
        "{diagnostics:?}"
    );
}
