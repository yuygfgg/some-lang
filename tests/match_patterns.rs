//! Records, enums, field access, match, and pattern lowering tests.

use std::collections::BTreeMap;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked, CompiledProgram};
use some_lang::frontend::parse_source;
use some_lang::ids::{BodyId, DefId};
use some_lang::mir::body::{
    AggregateKind, BindingMutability, LocalRole, OperationKind, TerminatorKind, TypedBody,
};
use some_lang::mir::draft::{DraftBody, DraftOpKind, UnresolvedOp};
use some_lang::mir::{
    finalize_program, lower_program, ConstantPool, FinalizeOutput, LowerOutput, Projection,
    SignatureTable,
};
use some_lang::runtime::{
    ExecutionLimits, ExecutionOutcome, FieldLayout, Machine, ObservedValue, RecordLayout,
    RuntimeLayouts, RuntimeProgram, VariantLayout,
};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::{IntType, TypeDefKind, TypeInterner, TypeKind};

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
    let file = sources.add_file("match.lang", text).expect("source file");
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
        drafted.output.is_ok(),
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

impl Drafted {
    fn body(&self, name: &str) -> &DraftBody {
        let def = self
            .definitions
            .value(name)
            .unwrap_or_else(|| panic!("missing value {name}"))
            .def_id;
        let body = *self
            .output
            .program
            .body_of
            .get(&def)
            .unwrap_or_else(|| panic!("missing body for {name}"));
        self.output.program.body(body).expect("draft body")
    }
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
}

fn diagnostics(text: &str) -> Vec<some_lang::diagnostic::Diagnostic> {
    match compile_mir_test_source("match.lang", text) {
        Ok(_) => Vec::new(),
        Err(diagnostics) => diagnostics,
    }
}

fn has_message(diagnostics: &[some_lang::diagnostic::Diagnostic], needle: &str) -> bool {
    diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains(needle))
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

fn compute_value(program: CompiledProgram, name: &str) -> ObservedValue {
    let def = program.definitions.value(name).expect("value").def_id;
    let body = *program.body_of.get(&def).expect("body id");
    let runtime = runtime_for(program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    match machine.execute(body) {
        ExecutionOutcome::Returned { value, .. } => value,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn integer(value: &ObservedValue, expected: u64) -> bool {
    matches!(
        value,
        ObservedValue::Integer {
            ty: IntType::I64,
            bits,
        } if *bits == expected
    )
}

#[test]
fn record_construction_field_read_and_assignment_run() {
    let program = compile_mir_test_source(
        "record.lang",
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let @p: Pair = Pair { left: 20, right: 22 };\n\
             let x: i64 = p.left;\n\
             p.left = 40;\n\
             let y: i64 = p.left + 2;\n\
             let z: i64 = x + y;\n\
             z\n\
         }\n",
    )
    .expect("record program compiles");
    let value = compute_value(program, "compute");
    assert!(integer(&value, 62), "unexpected value {value:?}");

    let finalized = finalized(
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {\n\
             let @p: Pair = Pair { left: 1, right: 2 };\n\
             let x: i64 = p.left;\n\
             p.left = 5;\n\
         }\n",
    );
    let body = finalized.body("main");
    let constructs: Vec<_> = body
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter_map(|operation| match &operation.kind {
            OperationKind::Construct { kind, .. } => Some(kind.clone()),
            _ => None,
        })
        .collect();
    assert!(matches!(constructs.as_slice(), [AggregateKind::Record(_)]));
    assert!(body
        .iter_places()
        .any(|(_, place)| { matches!(place.projections.as_slice(), [Projection::Field(_)]) }));
}

#[test]
fn record_field_errors_are_diagnosed() {
    let duplicate = diagnostics(
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void { let p: Pair = Pair { left: 1, left: 2 }; }\n",
    );
    assert!(
        has_message(&duplicate, "duplicate field `left`"),
        "{duplicate:?}"
    );

    let missing = diagnostics(
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void { let p: Pair = Pair { left: 1 }; }\n",
    );
    assert!(
        has_message(&missing, "missing field `right`"),
        "{missing:?}"
    );

    let unknown = diagnostics(
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void { let p: Pair = Pair { left: 1, right: 2, other: 3 }; }\n",
    );
    assert!(
        has_message(&unknown, "unknown field `other`"),
        "{unknown:?}"
    );
}

#[test]
fn record_fields_evaluate_in_written_order() {
    let finalized = finalized(
        "struct T { a: i64; b: i64; }\n\
         fn main() -> void {\n\
             let t: T = T { b: 2, a: 1 };\n\
         }\n",
    );
    let body = finalized.body("main");
    let constants: Vec<u64> = body
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter_map(|operation| match operation.kind {
            OperationKind::Constant { value, .. } => match finalized.output.constants.get(value) {
                Some(some_lang::mir::Constant::Int { bits, .. }) => Some(*bits as u64),
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(constants, vec![2, 1], "written order is b then a");
    let fields: Vec<_> = body
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter_map(|operation| match &operation.kind {
            OperationKind::Construct { fields, .. } => Some(fields.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(fields.len(), 1);
    assert_eq!(
        fields[0].len(),
        2,
        "construct carries declaration-ordered fields"
    );
}

#[test]
fn enum_unit_and_tuple_construction_and_match_run() {
    let program = compile_mir_test_source(
        "enum.lang",
        "enum Maybe { Some(i64), None }\n\
         fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let v = Maybe::Some(41);\n\
             match (move v) {\n\
                 Maybe::Some(n) => n + 1,\n\
                 Maybe::None => 0,\n\
             }\n\
         }\n",
    )
    .expect("enum program compiles");
    let value = compute_value(program, "compute");
    assert!(integer(&value, 42), "unexpected value {value:?}");

    let finalized = finalized(
        "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let v = Maybe::None;\n\
             let x: i64 = match (move v) {\n\
                 Maybe::Some(n) => n,\n\
                 Maybe::None => 0,\n\
             };\n\
         }\n",
    );
    let body = finalized.body("main");
    assert!(body
        .iter_blocks()
        .any(|(_, block)| matches!(block.terminator.kind, TerminatorKind::SwitchTag { .. })));
    assert!(body.iter_places().any(|(_, place)| {
        matches!(
            place.projections.as_slice(),
            [Projection::VariantPayload(_, 0)]
        )
    }));
}

#[test]
fn enum_match_wildcard_payload_is_moved_and_ignored_payload_dropped() {
    let finalized = finalized(
        "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let v = Maybe::Some(1);\n\
             let x: i64 = match (move v) {\n\
                 Maybe::Some(_) => 1,\n\
                 _ => 0,\n\
             };\n\
         }\n",
    );
    let body = finalized.body("main");
    assert!(body
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .any(|operation| matches!(
            operation.kind,
            OperationKind::Drop {
                reason: some_lang::mir::body::CleanupReason::ExplicitDrop,
                ..
            }
        )));
}

#[test]
fn enum_match_dispatches_once_and_preserves_payload_order() {
    let source = r#"
        enum E { A(i64), B, C }
        fn f(e: E) -> i64 {
            match (move e) {
                E::A(0) => 1,
                E::B => 2,
                E::A(n) => n,
                _ => 3,
            }
        }
        fn compute() -> i64 { f(E::A(0)) + f(E::A(7)) + f(E::B) + f(E::C) }
        fn main() -> void {}
    "#;
    let compiled = compile_mir_test_source("ordered_payloads.lang", source).unwrap();
    assert!(integer(&compute_value(compiled, "compute"), 13));
    let mir = finalized(source);
    let body = mir.body("f");
    let switches: Vec<_> = body
        .iter_blocks()
        .filter_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::SwitchTag { targets, .. } => Some(targets.len()),
            _ => None,
        })
        .collect();
    assert_eq!(switches, [3]);
}

#[test]
fn enum_match_requires_all_variants_and_reports_unreachable_arms() {
    let nonexhaustive = diagnostics(
        "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let v = Maybe::Some(1);\n\
             let x: i64 = match (move v) { Maybe::Some(n) => n };\n\
         }\n",
    );
    assert!(
        has_message(&nonexhaustive, "non-exhaustive match"),
        "{nonexhaustive:?}"
    );

    let unreachable = diagnostics(
        "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let v = Maybe::Some(1);\n\
             let x: i64 = match (move v) {\n\
                 Maybe::Some(_) => 1,\n\
                 Maybe::Some(_) => 2,\n\
                 Maybe::None => 0,\n\
             };\n\
         }\n",
    );
    assert!(
        has_message(&unreachable, "unreachable match arm"),
        "{unreachable:?}"
    );
}

#[test]
fn bool_match_variants_and_wildcards_are_exhaustive() {
    let both = diagnostics(
        "fn main() -> void {\n\
             let flag = true;\n\
             let x: i64 = match (flag) { true => 1, false => 0 };\n\
         }\n",
    );
    assert!(both.is_empty(), "{both:?}");

    let wildcard = diagnostics(
        "fn main() -> void {\n\
             let flag = true;\n\
             let x: i64 = match (flag) { true => 1, _ => 0 };\n\
         }\n",
    );
    assert!(wildcard.is_empty(), "{wildcard:?}");

    let incomplete = diagnostics(
        "fn main() -> void {\n\
             let flag = true;\n\
             let x: i64 = match (flag) { true => 1 };\n\
         }\n",
    );
    assert!(
        has_message(&incomplete, "non-exhaustive match"),
        "{incomplete:?}"
    );

    let duplicate = diagnostics(
        "fn main() -> void {\n\
             let flag = true;\n\
             let x: i64 = match (flag) { true => 1, true => 2, _ => 0 };\n\
         }\n",
    );
    assert!(
        has_message(&duplicate, "unreachable match arm"),
        "{duplicate:?}"
    );

    let program = compile_mir_test_source(
        "bool_match.lang",
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let flag = true;\n\
             match (flag) { true => 42, false => 0 }\n\
         }\n",
    )
    .expect("Boolean match compiles");
    let value = compute_value(program, "compute");
    assert!(integer(&value, 42), "unexpected value {value:?}");
}

#[test]
fn integer_match_requires_a_wildcard_and_detects_duplicates() {
    let with_wildcard = diagnostics(
        "fn main() -> void {\n\
             let n: i64 = 1;\n\
             let x: i64 = match (n) { 0 => 1, _ => 0 };\n\
         }\n",
    );
    assert!(with_wildcard.is_empty(), "{with_wildcard:?}");

    let without = diagnostics(
        "fn main() -> void {\n\
             let n: i64 = 1;\n\
             let x: i64 = match (n) { 0 => 1, 1 => 2 };\n\
         }\n",
    );
    assert!(has_message(&without, "non-exhaustive match"), "{without:?}");

    let duplicate = diagnostics(
        "fn main() -> void {\n\
             let n: i64 = 1;\n\
             let x: i64 = match (n) { 0 => 1, 0 => 2, _ => 0 };\n\
         }\n",
    );
    assert!(
        has_message(&duplicate, "unreachable match arm"),
        "{duplicate:?}"
    );

    let program = compile_mir_test_source(
        "int_match.lang",
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let n: i64 = 2;\n\
             match (n) { 0 => 10, 1 => 20, _ => 42 }\n\
         }\n",
    )
    .expect("integer match compiles");
    let value = compute_value(program, "compute");
    assert!(integer(&value, 42), "unexpected value {value:?}");
}

#[test]
fn tuple_patterns_destructure_in_let_and_match() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let pair: (i64, i64) = (1, 2);\n\
             let (a, b) = pair;\n\
             let sum: i64 = a + b;\n\
             let m: i64 = match ((3, 4)) { (x, y) => x + y };\n\
         }\n",
    );
    let body = finalized.body("main");
    assert!(body
        .iter_places()
        .any(|(_, place)| { matches!(place.projections.as_slice(), [Projection::TupleField(0)]) }));
}

#[test]
fn a_single_variant_with_irrefutable_payloads_can_bind_in_let_and_for() {
    let source = r#"
        enum Item { Number(i64), }
        fn main() -> void {
            let Item::Number(n) = Item::Number(2);
            print_i64(n);
            let values: [Item; 2] = [Item::Number(3), Item::Number(4)];
            for (Item::Number(i) in move values) { print_i64(i); }
        }
    "#;
    let program = compile_mir_test_source("single_variant_bindings.lang", source).expect("compile");
    let checked = check_main(program, &AnalysisLimits::default()).expect("check");
    assert!(matches!(
        execute_checked(&checked, ExecutionLimits::unlimited()),
        ExecutionOutcome::Returned { output, .. } if output == b"234"
    ));

    let diagnostics = diagnostics(
        "enum Item { Number(i64), } fn main() -> void { let Item::Number(0) = Item::Number(1); }",
    );
    assert!(has_message(&diagnostics, "irrefutable"));
}

#[test]
fn let_rejects_refutable_enum_and_literal_patterns() {
    let enum_pattern = diagnostics(
        "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let v = Maybe::Some(1);\n\
             let Maybe::Some(n) = move v;\n\
         }\n",
    );
    assert!(
        has_message(&enum_pattern, "irrefutable"),
        "{enum_pattern:?}"
    );

    let literal = diagnostics(
        "fn main() -> void {\n\
             let n: i64 = 1;\n\
             let 0 = n;\n\
         }\n",
    );
    assert!(has_message(&literal, "irrefutable"), "{literal:?}");
}

#[test]
fn struct_patterns_destructure_ignore_fields_and_reject_duplicates() {
    let finalized = finalized(
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {\n\
             let p = Pair { left: 1, right: 2 };\n\
             let Pair { left: a, right: _ } = move p;\n\
             let b: i64 = a;\n\
         }\n",
    );
    let body = finalized.body("main");
    assert!(body
        .iter_places()
        .any(|(_, place)| { matches!(place.projections.as_slice(), [Projection::Field(_)]) }));

    let duplicate = diagnostics(
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {\n\
             let p = Pair { left: 1, right: 2 };\n\
             let Pair { left: a, left: b, right: _ } = move p;\n\
         }\n",
    );
    assert!(
        has_message(&duplicate, "duplicate field `left`"),
        "{duplicate:?}"
    );
}

#[test]
fn nested_enum_patterns_match_payload_components() {
    let program = compile_mir_test_source(
        "nested.lang",
        "enum Bad { Bad }\n\
         fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let r: Result<Option<i64>, Bad> = Result::Ok(Option::Some(5));\n\
             match (move r) {\n\
                 Result::Ok(Option::Some(n)) => n,\n\
                 Result::Ok(Option::None) => 0,\n\
                 Result::Err(Bad::Bad) => -1,\n\
             }\n\
         }\n",
    )
    .expect("nested program compiles");
    let value = compute_value(program, "compute");
    assert!(integer(&value, 5), "unexpected value {value:?}");
}

#[test]
fn borrowed_match_binds_shared_references_and_reads_through_deref() {
    let program = compile_mir_test_source(
        "borrowed.lang",
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let p: Pair = Pair { left: 19, right: 23 };\n\
             match (&p) {\n\
                 Pair { left, right: _ } => *left\n\
             }\n\
         }\n",
    )
    .expect("borrowed match compiles");
    let value = compute_value(program, "compute");
    assert!(integer(&value, 19), "unexpected value {value:?}");

    let finalized = finalized(
        "fn main() -> void {\n\
             let @x: i64 = 7;\n\
             match (&mut x) { y => { *y = 9; } };\n\
         }\n",
    );
    let body = finalized.body("main");
    let modes: Vec<_> = body
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter_map(|operation| match operation.kind {
            OperationKind::Borrow { mode, .. } => Some(mode),
            _ => None,
        })
        .collect();
    assert!(modes.contains(&some_lang::types::RefMode::Exclusive));
    assert!(body
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .any(|operation| matches!(
            operation.kind,
            OperationKind::Move { .. } | OperationKind::Store { .. }
        )));
}

#[test]
fn nested_borrowed_pattern_binds_component_references() {
    let program = compile_mir_test_source(
        "borrowed_nested.lang",
        "enum Maybe { Some(i64), None }\n\
         fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let v = Maybe::Some(8);\n\
             match (&v) {\n\
                 Maybe::Some(n) => *n,\n\
                 Maybe::None => 0,\n\
             }\n\
         }\n",
    )
    .expect("borrowed nested match compiles");
    let value = compute_value(program, "compute");
    assert!(integer(&value, 8), "unexpected value {value:?}");
}

#[test]
fn match_evaluates_operand_once_and_effectful_arm_runs_once() {
    let program = compile_mir_test_source(
        "effects.lang",
        "fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let @count: i64 = 0;\n\
             let selected: i64 = match ({ count = count + 1; true }) {\n\
                 true => { count = count + 10; 1 },\n\
                 false => 0,\n\
             };\n\
             count + selected\n\
         }\n",
    )
    .expect("effectful match compiles");
    let value = compute_value(program, "compute");
    assert!(
        integer(&value, 12),
        "operand and arm each ran once: {value:?}"
    );

    let finalized = finalized(
        "fn main() -> void {\n\
             let @count: i64 = 0;\n\
             let flag = true;\n\
             let x: i64 = match (flag) {\n\
                 true => { count = count + 1; 10 },\n\
                 false => 0,\n\
             };\n\
             let @y: i64 = x + count;\n\
         }\n",
    );
    let body = finalized.body("main");
    assert!(body
        .iter_blocks()
        .any(|(_, block)| matches!(block.terminator.kind, TerminatorKind::Branch { .. })));
}

#[test]
fn analysis_supports_tag_switches_for_source_matches() {
    let program = compile_mir_test_source(
        "checked.lang",
        "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let v = Maybe::Some(42);\n\
             let x: i64 = match (move v) {\n\
                 Maybe::Some(n) => n,\n\
                 Maybe::None => 0,\n\
             };\n\
             let @y: i64 = x;\n\
         }\n",
    )
    .expect("program compiles");
    let checked = check_main(program, &AnalysisLimits::default()).expect("analysis accepts switch");
    assert!(!checked.report.analysis.bad);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(matches!(outcome, ExecutionOutcome::Returned { .. }));
}

#[test]
fn generic_record_and_enum_arguments_are_inferred() {
    let program = compile_mir_test_source(
        "generic.lang",
        "struct Pair<A, B> { left: A; right: B; }\n\
         enum Choice<T> { Yes(T), No }\n\
         fn main() -> void {}\n\
         fn compute() -> i64 {\n\
             let p = Pair::<i64, bool> { left: 40, right: true };\n\
             let x: i64 = p.left;\n\
             let c = Choice::Yes(x);\n\
             let n: Choice<i64> = Choice::No;\n\
             match (move c) {\n\
                 Choice::Yes(value) => value + 2,\n\
                 Choice::No => 0,\n\
             }\n\
         }\n",
    )
    .expect("generic record and enum program compiles");
    let value = compute_value(program, "compute");
    assert!(integer(&value, 42), "unexpected value {value:?}");
}

#[test]
fn string_literal_patterns_require_a_supported_comparison() {
    let errors = diagnostics(
        "fn classify(s: String) -> void {\n\
             match (move s) {\n\
                 \"alpha\" => {},\n\
                 _ => {},\n\
             }\n\
         }\n\
         fn main() -> void {}\n",
    );
    assert!(has_message(
        &errors,
        "string and byte literal patterns are not supported"
    ));
}

#[test]
fn match_and_pattern_lowering_are_deterministic() {
    let text = "enum Maybe { Some(i64), None }\n\
                struct Pair { left: i64; right: i64; }\n\
                fn main() -> void {\n\
                    let p = Pair { left: 1, right: 2 };\n\
                    let Pair { left: a, right: _ } = move p;\n\
                    let v = Maybe::Some(a);\n\
                    let x: i64 = match (move v) {\n\
                        Maybe::Some(n) => n,\n\
                        Maybe::None => 0,\n\
                    };\n\
                }\n";
    let first = finalized(text);
    let second = finalized(text);
    assert_eq!(
        format!("{:?}", first.output.bodies),
        format!("{:?}", second.output.bodies)
    );
    let draft_first = draft(text);
    let draft_second = draft(text);
    assert_eq!(
        format!("{:?}", draft_first.output.program.bodies),
        format!("{:?}", draft_second.output.program.bodies)
    );
}

#[test]
fn unresolved_named_field_projection_is_finalized() {
    let drafted = draft(
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {\n\
             let p = Pair { left: 1, right: 2 };\n\
             let x: i64 = p.left;\n\
         }\n",
    );
    assert!(drafted.output.is_ok(), "{:?}", drafted.output.diagnostics);
    let body = drafted.body("main");
    assert!(body.iter_blocks().any(|(_, block)| {
        block.operations.iter().any(|operation| {
            matches!(
                operation.kind,
                DraftOpKind::Unresolved(UnresolvedOp::PlaceProjection { .. })
            ) || operation.as_unresolved().is_some()
        })
    }));

    let finalized = finalized(
        "struct Pair { left: i64; right: i64; }\n\
         fn main() -> void {\n\
             let p = Pair { left: 1, right: 2 };\n\
             let x: i64 = p.left;\n\
         }\n",
    );
    let body = finalized.body("main");
    assert!(body
        .iter_places()
        .any(|(_, place)| { matches!(place.projections.as_slice(), [Projection::Field(_)]) }));
}

#[test]
fn tuple_field_access_and_literal_kinds_are_typed() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let value: f64 = 1.5;\n\
             let flag: bool = true;\n\
             let x = match (flag) { true => 1.5, false => 2.5 };\n\
         }\n",
    );
    let body = finalized.body("main");
    let binding_ty = body
        .locals
        .iter()
        .find(|(_, declaration)| declaration.role == LocalRole::Binding)
        .map(|(_, declaration)| declaration.ty)
        .expect("binding local");
    assert!(matches!(
        finalized.types.get(binding_ty),
        Some(TypeKind::Float(_))
    ));
}

#[test]
fn unused_binding_mutability_is_recorded_for_at_patterns() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let v: i64 = 1;\n\
             let y: i64 = match (v) { @x => x };\n\
         }\n",
    );
    let body = finalized.body("main");
    assert!(body.locals.iter().any(|(_, declaration)| {
        matches!(declaration.binding_mutability, BindingMutability::Mutable)
    }));
}
