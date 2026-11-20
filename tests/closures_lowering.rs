//! Closure capture resolution, environment construction, and callable-call
//! lowering tests for M4.
//!
//! The tests inspect the finalized typed MIR. Analysis dispatch and runtime
//! execution of callable values are deliberately out of scope; these tests
//! assert the executable shape that a later milestone consumes.

use std::collections::BTreeMap;

use some_lang::diagnostic::Diagnostic;
use some_lang::driver::compile_source;
use some_lang::frontend::parse_source;
use some_lang::ids::{BodyId, DefId, TypeId};
use some_lang::mir::body::{
    AggregateKind, ArgumentConvention, BodyKind, CallTarget, LocalRole, OperationKind,
    TerminatorKind, TypedBody,
};
use some_lang::mir::place::Projection;
use some_lang::mir::{
    finalize_program, lower_program, ConstantPool, FinalizeOutput, LowerOutput, SignatureTable,
};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::{IntType, InternalType, TypeInterner, TypeKind};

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
        .add_file("closures.lang", text)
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
        self.body_by_id(id)
    }

    fn body_by_id(&self, id: BodyId) -> &TypedBody {
        self.output
            .bodies
            .iter()
            .find(|body| body.id == id)
            .unwrap_or_else(|| panic!("missing typed body {id}"))
    }

    fn closures(&self) -> Vec<&TypedBody> {
        self.output
            .bodies
            .iter()
            .filter(|body| body.kind == BodyKind::Closure)
            .collect()
    }
}

fn diagnostics(text: &str) -> Vec<Diagnostic> {
    match compile_source("closures.lang", text) {
        Ok(_) => Vec::new(),
        Err(diagnostics) => diagnostics,
    }
}

fn has_message(diagnostics: &[Diagnostic], needle: &str) -> bool {
    diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains(needle))
}

fn operations(body: &TypedBody) -> Vec<&OperationKind> {
    body.iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .map(|operation| &operation.kind)
        .collect()
}

fn constructs(body: &TypedBody) -> Vec<&AggregateKind> {
    operations(body)
        .into_iter()
        .filter_map(|kind| match kind {
            OperationKind::Construct { kind, .. } => Some(kind),
            _ => None,
        })
        .collect()
}

fn is_i64(types: &TypeInterner, id: TypeId) -> bool {
    matches!(types.get(id), Some(TypeKind::Integer(IntType::I64)))
}

#[test]
fn implicit_capture_builds_environment_and_callable_call() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let offset: i64 = 10;\n\
             let add = |v: i64| v + offset;\n\
             let y: i64 = add(2);\n\
         }\n",
    );
    let main = finalized.body("main");
    let closures = finalized.closures();
    assert_eq!(closures.len(), 1);
    let closure = closures[0];

    let environment = constructs(main)
        .into_iter()
        .find(|kind| matches!(kind, AggregateKind::ClosureEnvironment { .. }))
        .expect("closure environment construction");
    let AggregateKind::ClosureEnvironment { body } = environment else {
        unreachable!();
    };
    assert_eq!(*body, closure.id);

    let fields = operations(main)
        .into_iter()
        .find_map(|kind| match kind {
            OperationKind::Construct {
                kind: AggregateKind::ClosureEnvironment { .. },
                fields,
                ..
            } => Some(fields),
            _ => None,
        })
        .expect("environment fields");
    assert_eq!(fields.len(), 1, "the `offset` implicit capture");

    let call = main
        .iter_blocks()
        .find_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Call {
                target,
                arguments,
                destination,
                ..
            } => Some((target, arguments, *destination)),
            _ => None,
        })
        .expect("callable call");
    assert!(matches!(call.0, CallTarget::Callable(_)));
    assert_eq!(call.1.len(), 2);
    assert_eq!(
        call.1[0].convention,
        ArgumentConvention::CallableEnvironment
    );
    assert_eq!(call.1[1].convention, ArgumentConvention::Value);
    let destination_ty = main
        .local_type(main.place(call.2).unwrap().base)
        .copied()
        .expect("destination type");
    assert!(is_i64(&finalized.types, destination_ty));

    let capture_place = closure
        .iter_places()
        .find(|(_, place)| {
            place.projections.first() == Some(&Projection::Dereference)
                && place.projections.get(1) == Some(&Projection::TupleField(0))
        })
        .map(|(_, place)| place)
        .expect("capture field place env.*.0");
    assert!(capture_place.projections.len() >= 2);

    let environment_ty = closure
        .iter_locals()
        .find(|(_, declaration)| declaration.role == LocalRole::Environment)
        .map(|(_, declaration)| declaration.ty)
        .expect("environment local");
    assert!(matches!(
        finalized.types.get(environment_ty),
        Some(TypeKind::Internal(InternalType::CallableEnvironment))
    ));
}

fn environment_fields(body: &TypedBody) -> Vec<&[some_lang::mir::Operand]> {
    operations(body)
        .into_iter()
        .filter_map(|kind| match kind {
            OperationKind::Construct {
                kind: AggregateKind::ClosureEnvironment { .. },
                fields,
                ..
            } => Some(fields.as_slice()),
            _ => None,
        })
        .collect()
}

fn environment_bodies(body: &TypedBody) -> Vec<BodyId> {
    operations(body)
        .into_iter()
        .filter_map(|kind| match kind {
            OperationKind::Construct {
                kind: AggregateKind::ClosureEnvironment { body },
                ..
            } => Some(*body),
            _ => None,
        })
        .collect()
}

#[test]
fn explicit_captures_keep_written_order_and_retain_unused_fields() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let n: i64 = 5;\n\
             let flag: bool = true;\n\
             let f = |x: i64| with (flag = flag, unused = n, n = n) {\n\
                 if (flag) { x + n } else { x }\n\
             };\n\
             let y: i64 = f(2);\n\
         }\n",
    );
    let main = finalized.body("main");
    let fields = environment_fields(main);
    assert_eq!(fields.len(), 1);
    let fields = fields[0];
    assert_eq!(fields.len(), 3, "two used captures plus one unused field");

    let field_types: Vec<Option<TypeId>> = fields
        .iter()
        .map(|operand| match operand {
            some_lang::mir::Operand::Local(local) => main.local_type(*local).copied(),
            some_lang::mir::Operand::Constant(_) => None,
        })
        .collect();
    assert!(matches!(
        field_types[0].map(|ty| finalized.types.get(ty)),
        Some(Some(TypeKind::Bool))
    ));
    assert!(field_types[1].is_some_and(|ty| is_i64(&finalized.types, ty)));
    assert!(field_types[2].is_some_and(|ty| is_i64(&finalized.types, ty)));
}

#[test]
fn explicit_capture_overrides_implicit_capture() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let offset: i64 = 4;\n\
             let f = |v: i64| with (offset = move offset) v + offset;\n\
             let y: i64 = f(1);\n\
         }\n",
    );
    let fields = environment_fields(finalized.body("main"));
    assert_eq!(fields.len(), 1);
    assert_eq!(fields[0].len(), 1, "explicit capture replaces implicit one");
}

#[test]
fn duplicate_and_colliding_capture_names_are_diagnostics() {
    let duplicate = diagnostics(
        "fn main() -> void {\n\
             let f = || with (a = 1, a = 2) a;\n\
         }\n",
    );
    assert!(
        has_message(&duplicate, "duplicate capture name `a`"),
        "{duplicate:?}"
    );

    let collision = diagnostics(
        "fn main() -> void {\n\
             let f = |x: i64| with (x = 1) x;\n\
         }\n",
    );
    assert!(
        has_message(&collision, "conflicts with a capture name"),
        "{collision:?}"
    );
}

#[test]
fn zero_parameter_closures_lower_with_and_without_captures() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let f = || 7;\n\
             let g = || with (x = 1) x + 1;\n\
             let a: i64 = f();\n\
             let b: i64 = g();\n\
         }\n",
    );
    let main = finalized.body("main");
    assert_eq!(finalized.closures().len(), 2);
    let fields = environment_fields(main);
    assert_eq!(fields.len(), 2);
    assert!(fields.iter().any(|fields| fields.is_empty()));
    assert!(fields.iter().any(|fields| fields.len() == 1));

    let callable_conventions: Vec<ArgumentConvention> = main
        .iter_blocks()
        .filter_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Call {
                target: CallTarget::Callable(_),
                arguments,
                ..
            } => arguments.first().map(|argument| argument.convention),
            _ => None,
        })
        .collect();
    assert_eq!(
        callable_conventions,
        vec![
            ArgumentConvention::CallableEnvironment,
            ArgumentConvention::CallableEnvironment
        ]
    );
}

#[test]
fn expected_function_parameters_and_results_flow_into_closure_bodies() {
    let finalized = finalized(
        "fn apply(@f: fn(i64) -> i64, x: i64) -> i64 { f(x) }\n\
         fn main() -> void {\n\
             let base: i64 = 3;\n\
             let y: i64 = apply(|v| v + base, 2);\n\
         }\n",
    );
    let closures = finalized.closures();
    assert_eq!(closures.len(), 1);
    let closure = closures[0];
    let parameter_types: Vec<TypeId> = closure
        .iter_locals()
        .filter(|(_, declaration)| declaration.role == LocalRole::Parameter)
        .map(|(_, declaration)| declaration.ty)
        .collect();
    assert_eq!(parameter_types.len(), 1);
    assert!(is_i64(&finalized.types, parameter_types[0]));
    let return_ty = closure.local_type(closure.return_local).copied().unwrap();
    assert!(is_i64(&finalized.types, return_ty));

    let signature = finalized
        .output
        .signatures
        .get(closure.signature)
        .expect("closure signature");
    assert_eq!(signature.kind, BodyKind::Closure);
    assert_eq!(
        signature.parameters.len(),
        2,
        "environment plus one parameter"
    );
    assert!(matches!(
        finalized.types.get(signature.parameters[0].passing_type),
        Some(TypeKind::Internal(InternalType::CallableEnvironment))
    ));
    assert!(is_i64(&finalized.types, signature.result));
}

#[test]
fn nested_closures_capture_through_the_enclosing_environment() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let offset: i64 = 10;\n\
             let outer = || with (step: i64 = 1) {\n\
                 let inner = || step + offset;\n\
                 inner()\n\
             };\n\
             let x: i64 = outer();\n\
         }\n",
    );
    let closures = finalized.closures();
    assert_eq!(closures.len(), 2, "outer and inner closure bodies");
    let main = finalized.body("main");
    let outer_fields = environment_fields(main);
    assert_eq!(outer_fields.len(), 1);
    assert_eq!(outer_fields[0].len(), 2, "outer step plus outer offset");

    let outer_body = closures
        .iter()
        .find(|body| environment_bodies(body).len() == 1)
        .expect("body containing the inner environment construction");
    let inner_fields = environment_fields(outer_body);
    assert_eq!(inner_fields.len(), 1);
    assert_eq!(inner_fields[0].len(), 2, "inner step plus inner offset");

    let inner = closures
        .iter()
        .find(|body| body.id == environment_bodies(outer_body)[0])
        .expect("inner closure body");
    let capture_fields: Vec<&some_lang::mir::Place> = inner
        .iter_places()
        .filter(|(_, place)| {
            place.projections.first() == Some(&Projection::Dereference)
                && matches!(place.projections.get(1), Some(Projection::TupleField(_)))
        })
        .map(|(_, place)| place)
        .collect();
    assert_eq!(capture_fields.len(), 2);
}

#[test]
fn capture_mutation_writes_through_the_environment() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let @next = || with (count = 0) {\n\
                 count += 1;\n\
                 count\n\
             };\n\
             let y: i64 = next();\n\
         }\n",
    );
    let closure = finalized.closures()[0];
    let writes: Vec<&some_lang::mir::Place> = operations(closure)
        .into_iter()
        .filter_map(|kind| match kind {
            OperationKind::Move { destination, .. } => closure.place(*destination),
            _ => None,
        })
        .filter(|place| {
            place.projections.first() == Some(&Projection::Dereference)
                && place.projections.get(1) == Some(&Projection::TupleField(0))
        })
        .collect();
    assert!(!writes.is_empty(), "compound assignment writes the field");
    assert!(operations(closure)
        .iter()
        .any(|kind| matches!(kind, OperationKind::Binary { .. })));
    assert!(is_i64(
        &finalized.types,
        closure.local_type(closure.return_local).copied().unwrap()
    ));
}

#[test]
fn explicit_capture_move_and_implicit_noncopyable_capture_differ() {
    let moved = finalized(
        "struct Holder { value: &mut i64; }\n\
         fn consume(@h: Holder) -> void {}\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r: Holder = Holder { value: &mut x };\n\
             let f = || with (r = move r) { consume(move r) };\n\
         }\n",
    );
    let fields = environment_fields(moved.body("main"));
    assert_eq!(fields.len(), 1);
    assert_eq!(fields[0].len(), 1);
    assert_eq!(moved.closures().len(), 1);

    let implicit = diagnostics(
        "struct Holder { value: &mut i64; }\n\
         fn consume(@h: Holder) -> void {}\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r: Holder = Holder { value: &mut x };\n\
             let f = || { consume(move r) };\n\
         }\n",
    );
    assert!(
        has_message(&implicit, "move required for noncopyable place"),
        "{implicit:?}"
    );
}

#[test]
fn callable_values_move_into_functions_and_call_through_parameters() {
    let finalized = finalized(
        "fn apply(@f: fn(i64) -> i64, x: i64) -> i64 { f(x) }\n\
         fn main() -> void {\n\
             let offset: i64 = 1;\n\
             let f = |v: i64| v + offset;\n\
             let y: i64 = apply(move f, 2);\n\
         }\n",
    );
    let apply = finalized.body("apply");
    let call = apply
        .iter_blocks()
        .find_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Call {
                target, arguments, ..
            } => Some((target, arguments)),
            _ => None,
        })
        .expect("call through the callable parameter");
    assert!(matches!(call.0, CallTarget::Callable(_)));
    assert_eq!(
        call.1[0].convention,
        ArgumentConvention::CallableEnvironment
    );

    let main = finalized.body("main");
    let moved = operations(main)
        .iter()
        .any(|kind| matches!(kind, OperationKind::Move { .. }));
    assert!(moved, "the closure value is moved into the call argument");
    assert_eq!(finalized.closures().len(), 1);
}

#[test]
fn try_in_initializer_targets_the_enclosing_computation() {
    let finalized = finalized(
        "fn get(@b: bool) -> Result<i64, i64> {\n\
             if (b) { Result::Ok(7) } else { Result::Err(1) }\n\
         }\n\
         fn make(@b: bool) -> Result<i64, i64> {\n\
             let f = || with (value = get(b)?) value;\n\
             Result::Ok(f())\n\
         }\n",
    );
    assert_eq!(finalized.closures().len(), 1);
    let make = finalized.body("make");
    assert!(make
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .any(|operation| matches!(
            operation.kind,
            OperationKind::Construct {
                kind: AggregateKind::Variant(_, 1),
                ..
            }
        )));
}

#[test]
fn try_in_closure_body_targets_the_closure_result() {
    let finalized = finalized(
        "fn get(@b: bool) -> Result<i64, i64> {\n\
             if (b) { Result::Ok(7) } else { Result::Err(1) }\n\
         }\n\
         fn make(@b: bool) -> Result<i64, i64> {\n\
             let f = || {\n\
                 let value = get(b)?;\n\
                 Result::Ok(value + 1)\n\
             };\n\
             f()\n\
         }\n",
    );
    let closure = finalized.closures()[0];
    let return_ty = closure.local_type(closure.return_local).copied().unwrap();
    assert!(matches!(
        finalized.types.get(return_ty),
        Some(TypeKind::Nominal { .. })
    ));
}

#[test]
fn mismatched_expected_closure_parameter_types_are_diagnostics() {
    let diagnostics = diagnostics(
        "fn apply(@f: fn(i64) -> i64, x: i64) -> i64 { f(x) }\n\
         fn main() -> void {\n\
             let y: i64 = apply(|v: bool| 1, 2);\n\
         }\n",
    );
    assert!(!diagnostics.is_empty());
    assert!(
        has_message(&diagnostics, "type mismatch"),
        "{diagnostics:?}"
    );
}

#[test]
fn closure_body_ids_and_blocks_are_deterministic_and_spanned() {
    let text = "fn main() -> void {\n\
         let offset: i64 = 10;\n\
         let f = |v: i64| v + offset;\n\
         let y: i64 = f(2);\n\
     }\n";
    let first = draft(text);
    let second = draft(text);
    assert!(first.output.is_ok(), "{:?}", first.output.diagnostics);
    assert!(second.output.is_ok(), "{:?}", second.output.diagnostics);
    let first_ids: Vec<BodyId> = first
        .output
        .program
        .bodies
        .iter()
        .map(|body| body.id)
        .collect();
    let second_ids: Vec<BodyId> = second
        .output
        .program
        .bodies
        .iter()
        .map(|body| body.id)
        .collect();
    assert_eq!(first_ids, second_ids);
    assert!(first
        .output
        .program
        .bodies
        .iter()
        .any(|body| matches!(body.kind, BodyKind::Closure)));

    for body in &first.output.program.bodies {
        for (_, block) in body.iter_blocks() {
            for operation in &block.operations {
                assert!(
                    !operation.source.primary.is_synthetic(),
                    "every operation has a source span"
                );
            }
            assert!(
                !block.terminator.source.primary.is_synthetic(),
                "every terminator has a source span"
            );
        }
    }
    let first_shapes: Vec<(BodyId, usize, usize)> = first
        .output
        .program
        .bodies
        .iter()
        .map(|body| {
            (
                body.id,
                body.iter_blocks().count(),
                body.iter_blocks()
                    .map(|(_, block)| block.operations.len())
                    .sum(),
            )
        })
        .collect();
    let second_shapes: Vec<(BodyId, usize, usize)> = second
        .output
        .program
        .bodies
        .iter()
        .map(|body| {
            (
                body.id,
                body.iter_blocks().count(),
                body.iter_blocks()
                    .map(|(_, block)| block.operations.len())
                    .sum(),
            )
        })
        .collect();
    assert_eq!(first_shapes, second_shapes);
    let debug = format!("{:?}", first.output.program.bodies);
    assert!(!debug.contains("ExprKind"));
    assert!(!debug.contains("ast::"));
}
