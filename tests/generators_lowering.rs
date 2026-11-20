//! Generator lowering, typing, and frame-layout tests for M6.
//!
//! These tests inspect finalized typed MIR and the prepared frame-layout table.
//! Generator analysis and runtime resume are deliberately out of scope; the
//! assertions cover the representation that those later phases consume.

use std::collections::BTreeMap;

use some_lang::diagnostic::{Diagnostic, DiagnosticCode, InternalCode};
use some_lang::driver::compile_source;
use some_lang::frontend::parse_source;
use some_lang::ids::{BodyId, DefId, FrameStateId, TypeId};
use some_lang::mir::body::{BodyKind, CallTarget, OperationKind, TerminatorKind, TypedBody};
use some_lang::mir::{
    finalize_program, lower_program, ConstantPool, FinalizeOutput, LowerOutput, SignatureTable,
};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::{IntType, TypeInterner, TypeKind};

struct Drafted {
    output: LowerOutput,
    definitions: Definitions,
    types: TypeInterner,
}

struct Finalized {
    output: FinalizeOutput,
    definitions: Definitions,
    types: TypeInterner,
    body_of: BTreeMap<DefId, BodyId>,
}

fn parse_and_collect(text: &str) -> (some_lang::frontend::ast::File, Definitions, TypeInterner) {
    let mut sources = SourceMap::new();
    let file = sources
        .add_file("generators.lang", text)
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
    (parsed.file, collected.definitions, collected.types)
}

fn draft(text: &str) -> Drafted {
    let (file, definitions, mut types) = parse_and_collect(text);
    let mut signatures = SignatureTable::new();
    let mut constants = ConstantPool::new();
    let output = lower_program(
        &file,
        &definitions,
        &mut types,
        &mut signatures,
        &mut constants,
    );
    Drafted {
        output,
        definitions,
        types,
    }
}

fn finalized(text: &str) -> Finalized {
    let drafted = draft(text);
    assert!(
        drafted.output.diagnostics.is_empty(),
        "unexpected lowering diagnostics: {:?}",
        drafted.output.diagnostics
    );
    let body_of = drafted.output.program.body_of.clone();
    let mut types = drafted.types;
    let output = finalize_program(drafted.output.program, &mut types, &drafted.definitions);
    assert!(
        output.diagnostics.is_empty(),
        "unexpected finalization diagnostics: {:?}",
        output.diagnostics
    );
    Finalized {
        output,
        definitions: drafted.definitions,
        types,
        body_of,
    }
}

fn compile(text: &str) -> Result<some_lang::driver::CompiledProgram, Vec<Diagnostic>> {
    compile_source("generators.lang", text)
}

#[test]
fn generator_iteration_cleans_each_body_local_once_on_the_backedge() {
    let program = finalized(
        "gen one() -> i64 { yield 1; }
        fn main() -> void { let @g = one(); for (item in &mut g) { print_i64(item); } }",
    );
    let body = program.body("main");
    let mut checked = false;
    for (_, block) in body.iter_blocks() {
        let drops: Vec<_> = block
            .operations
            .iter()
            .filter_map(|op| match op.kind {
                OperationKind::Drop {
                    target,
                    reason: some_lang::mir::body::CleanupReason::ScopeExit,
                } => Some(body.place(target).unwrap().base),
                _ => None,
            })
            .collect();
        if !drops.is_empty() && matches!(block.terminator.kind, TerminatorKind::Goto(_)) {
            checked = true;
            assert_eq!(
                drops
                    .iter()
                    .collect::<std::collections::BTreeSet<_>>()
                    .len(),
                drops.len()
            );
        }
    }
    assert!(checked, "expected scope cleanup before the resume edge");
}

impl Finalized {
    fn body(&self, name: &str) -> &TypedBody {
        let def = self
            .definitions
            .value(name)
            .unwrap_or_else(|| panic!("missing value {name}"))
            .def_id;
        let id = *self
            .body_of
            .get(&def)
            .unwrap_or_else(|| panic!("missing body for {name}"));
        self.output
            .bodies
            .iter()
            .find(|body| body.id == id)
            .unwrap_or_else(|| panic!("missing typed body {id}"))
    }

    fn suspends(&self, body: &TypedBody) -> Vec<(FrameStateId, some_lang::ids::BlockId)> {
        body.iter_blocks()
            .filter_map(|(_, block)| match &block.terminator.kind {
                TerminatorKind::Suspend {
                    state,
                    continuation,
                    ..
                } => Some((*state, *continuation)),
                _ => None,
            })
            .collect()
    }
}

fn type_diagnostics(diagnostics: &[Diagnostic]) -> Vec<&Diagnostic> {
    diagnostics
        .iter()
        .filter(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(_)))
        .collect()
}

fn assert_no_internal_defects(diagnostics: &[Diagnostic]) {
    assert!(
        !diagnostics.iter().any(|diagnostic| {
            matches!(
                diagnostic.code,
                DiagnosticCode::Internal(InternalCode::InvariantViolation)
            ) || diagnostic.message.contains("unresolved")
        }),
        "{diagnostics:?}"
    );
}

const COUNTER: &str = "gen counter(n: i64) -> i64 {\n\
    let @i: i64 = 0;\n\
    while (i < n) {\n\
        yield i;\n\
        i += 1;\n\
    }\n\
}\n\
fn main() -> void {}\n";

#[test]
fn generator_body_records_suspends_states_and_a_complete_layout() {
    let finalized = finalized(COUNTER);
    let body = finalized.body("counter");
    assert_eq!(body.kind, BodyKind::Generator);

    let signature = finalized
        .output
        .signatures
        .get(body.signature)
        .expect("generator signature");
    let yielded = signature.yielded.expect("declared yielded type");
    assert_eq!(
        finalized.types.get(yielded),
        Some(&TypeKind::Integer(IntType::I64))
    );

    let layout = finalized
        .output
        .frame_layouts
        .get(&body.id)
        .expect("counter frame layout");
    assert_eq!(layout.generator, body.id);
    assert_eq!(layout.constructor_entry, FrameStateId::from_u32(0));
    assert_eq!(layout.states.len(), 3);
    assert_eq!(layout.completed_state.index(), 2);

    // Every generator local, including parameters and temporaries, has a slot.
    assert_eq!(layout.slots.len(), body.iter_locals().count());
    for (local, declaration) in body.iter_locals() {
        let slot = layout.slot_for(local).expect("slot for every local");
        assert_eq!(slot.ty, declaration.ty);
    }

    let suspends = finalized.suspends(body);
    assert_eq!(suspends.len(), 1);
    let (state, continuation) = suspends[0];
    assert_eq!(state.index(), 1);
    assert_eq!(
        layout.states[state.index()].resume_block,
        Some(continuation)
    );
    assert!(!layout.states[state.index()].active_scopes.is_empty());
    assert_eq!(
        layout.states[layout.completed_state.index()].resume_block,
        None
    );

    assert!(body
        .iter_blocks()
        .any(|(_, block)| matches!(block.terminator.kind, TerminatorKind::CompleteGenerator)));
}

#[test]
fn constructor_and_resume_calls_have_frame_and_option_types() {
    let text = "gen counter(n: i64) -> i64 {\n\
        let @i: i64 = 0;\n\
        while (i < n) {\n\
            yield i;\n\
            i += 1;\n\
        }\n\
    }\n\
    fn main() -> void {\n\
        let @g = counter(3);\n\
        let a = resume(&mut g);\n\
    }\n";
    let finalized = finalized(text);
    let generator = finalized.body("counter");
    let main = finalized.body("main");

    let mut constructor: Option<BodyId> = None;
    let mut resume_destination: Option<TypeId> = None;
    let mut resume_frames = 0_usize;
    for (_, block) in main.iter_blocks() {
        let TerminatorKind::Call {
            target,
            destination,
            ..
        } = &block.terminator.kind
        else {
            continue;
        };
        match target {
            CallTarget::GeneratorConstructor(body) => constructor = Some(*body),
            CallTarget::GeneratorResume { .. } => {
                resume_frames += 1;
                resume_destination = main
                    .place(*destination)
                    .and_then(|place| main.local_type(place.base).copied());
            }
            _ => {}
        }
    }

    assert_eq!(constructor, Some(generator.id));
    assert_eq!(resume_frames, 1);
    let destination = resume_destination.expect("resume destination type");
    let option = finalized
        .definitions
        .prelude_type_ids()
        .expect("prelude")
        .option;
    match finalized.types.get(destination) {
        Some(TypeKind::Nominal {
            definition,
            arguments,
        }) => {
            assert_eq!(*definition, option);
            assert_eq!(arguments.len(), 1);
            assert_eq!(
                finalized.types.get(arguments[0]),
                Some(&TypeKind::Integer(IntType::I64))
            );
        }
        other => panic!("resume result is not Option<i64>: {other:?}"),
    }

    // The constructor call must not inline or execute any generator operation.
    assert!(!main
        .iter_blocks()
        .any(|(_, block)| matches!(block.terminator.kind, TerminatorKind::Suspend { .. })));
    assert!(finalized.suspends(generator).len() == 1);
}

#[test]
fn generic_generator_substitutes_its_yielded_type_at_resume() {
    let text = "gen identity<T>(value: T) -> T {\n\
        yield move value;\n\
    }\n\
    fn main() -> void {\n\
        let @g = identity(7);\n\
        let a = resume(&mut g);\n\
    }\n";
    let finalized = finalized(text);
    let main = finalized.body("main");
    let option = finalized
        .definitions
        .prelude_type_ids()
        .expect("prelude")
        .option;
    let destination = main
        .iter_blocks()
        .find_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Call {
                target: CallTarget::GeneratorResume { .. },
                destination,
                ..
            } => main
                .place(*destination)
                .and_then(|place| main.local_type(place.base).copied()),
            _ => None,
        })
        .expect("resume destination");
    match finalized.types.get(destination) {
        Some(TypeKind::Nominal {
            definition,
            arguments,
        }) => {
            assert_eq!(*definition, option);
            assert_eq!(
                finalized.types.get(arguments[0]),
                Some(&TypeKind::Integer(IntType::I64))
            );
        }
        other => panic!("generic resume result is not Option<i64>: {other:?}"),
    }
}

#[test]
fn resume_accepts_a_frame_value_moved_into_the_operation() {
    let text = "gen counter(n: i64) -> i64 {\n\
        yield n;\n\
    }\n\
    fn main() -> void {\n\
        let g = counter(3);\n\
        let a = resume(move g);\n\
    }\n";
    let finalized = finalized(text);
    let main = finalized.body("main");
    let resume = main
        .iter_blocks()
        .find_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Call {
                target: CallTarget::GeneratorResume { .. },
                ..
            } => Some(()),
            _ => None,
        });
    assert!(resume.is_some());
    assert!(!main
        .iter_blocks()
        .any(|(_, block)| matches!(block.terminator.kind, TerminatorKind::Suspend { .. })));
}

#[test]
fn multiple_yields_get_deterministic_distinct_states() {
    let text = "gen values() -> i64 {\n\
        yield 1;\n\
        yield 2;\n\
        return;\n\
    }\n\
    fn main() -> void {}\n";
    let first = finalized(text);
    let second = finalized(text);
    let body = first.body("values");
    let suspends = first.suspends(body);
    assert_eq!(suspends.len(), 2);
    assert_ne!(suspends[0].0, suspends[1].0);
    let layout = first.output.frame_layouts.get(&body.id).expect("layout");
    assert_eq!(layout.states.len(), 4);
    assert_eq!(layout.completed_state.index(), 3);
    for (state, continuation) in &suspends {
        assert_eq!(
            layout.states[state.index()].resume_block,
            Some(*continuation)
        );
    }

    let second_body = second.body("values");
    let second_suspends = second.suspends(second_body);
    let shape = |finalized: &Finalized, body: &TypedBody| {
        let layout = finalized
            .output
            .frame_layouts
            .get(&body.id)
            .expect("layout");
        finalized
            .suspends(body)
            .into_iter()
            .map(|(state, continuation)| {
                (
                    state.index(),
                    continuation.raw_u64(),
                    layout.states[state.index()]
                        .resume_block
                        .map(|block| block.raw_u64()),
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(shape(&first, body), shape(&second, second_body));
    assert_eq!(body.id, second_body.id);
    assert_eq!(
        suspends
            .iter()
            .map(|(state, _)| state.index())
            .collect::<Vec<_>>(),
        second_suspends
            .iter()
            .map(|(state, _)| state.index())
            .collect::<Vec<_>>()
    );
}

#[test]
fn yield_move_value_keeps_the_explicit_move_operation() {
    let text = "gen moved() -> [i64; 2] {\n\
        let a: [i64; 2] = [1, 2];\n\
        yield move a;\n\
    }\n\
    fn main() -> void {}\n";
    let finalized = finalized(text);
    let body = finalized.body("moved");
    assert!(body.iter_blocks().any(|(_, block)| {
        block
            .operations
            .iter()
            .any(|operation| matches!(operation.kind, OperationKind::Move { .. }))
    }));
    assert_eq!(finalized.suspends(body).len(), 1);
}

#[test]
fn generator_return_value_is_rejected() {
    let text = "gen bad() -> i64 {\n\
        return 1;\n\
    }\n\
    fn main() -> void {}\n";
    let diagnostics = compile(text).expect_err("generator return payload must be rejected");
    assert_no_internal_defects(&diagnostics);
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message == "generator return must be void"),
        "{diagnostics:?}"
    );
}

#[test]
fn yield_outside_a_generator_is_rejected() {
    let text = "fn f() -> void {\n\
        yield 1;\n\
    }\n\
    fn main() -> void {}\n";
    let diagnostics = compile(text).expect_err("yield outside gen must be rejected");
    assert_no_internal_defects(&diagnostics);
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message == "`yield` can only be used in a generator body"),
        "{diagnostics:?}"
    );
}

#[test]
fn question_mark_in_a_generator_is_a_clear_rejection() {
    let text = "gen values() -> i64 {\n\
        let value = Option::Some(1)?;\n\
        yield value;\n\
    }\n\
    fn main() -> void {}\n";
    let diagnostics = compile(text).expect_err("`?` in a generator must be rejected");
    assert_no_internal_defects(&diagnostics);
    let types = type_diagnostics(&diagnostics);
    assert!(
        types
            .iter()
            .any(|diagnostic| diagnostic.message == "`?` cannot be used in a generator body"),
        "{diagnostics:?}"
    );
}

#[test]
fn resume_of_a_non_generator_is_rejected() {
    let text = "fn main() -> void {\n\
        let @x: i64 = 1;\n\
        let y = resume(&mut x);\n\
    }\n";
    let diagnostics = compile(text).expect_err("resume of a non-generator must be rejected");
    assert_no_internal_defects(&diagnostics);
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("`resume` requires a generator frame")),
        "{diagnostics:?}"
    );
}

#[test]
fn yield_operand_must_match_the_declared_yielded_type() {
    let text = "gen bad() -> i64 {\n\
        yield true;\n\
    }\n\
    fn main() -> void {}\n";
    let diagnostics = compile(text).expect_err("mismatched yield must be rejected");
    assert_no_internal_defects(&diagnostics);
    assert!(
        type_diagnostics(&diagnostics)
            .iter()
            .any(|diagnostic| diagnostic.message.contains("type mismatch")),
        "{diagnostics:?}"
    );
}

#[test]
fn for_over_an_exclusive_generator_lowers_to_a_resume_loop() {
    let text = "gen values() -> i64 {\n\
        yield 1;\n\
    }\n\
    fn main() -> void {\n\
        let @g = values();\n\
        for (value in &mut g) {\n\
            let _ = value;\n\
        }\n    }\n";
    let finalized = finalized(text);
    let main = finalized.body("main");
    assert!(main.iter_blocks().any(|(_, block)| matches!(
        block.terminator.kind,
        TerminatorKind::Call {
            target: CallTarget::GeneratorResume { .. },
            ..
        }
    )));
    assert!(main
        .iter_blocks()
        .any(|(_, block)| matches!(block.terminator.kind, TerminatorKind::SwitchTag { .. })));
}
