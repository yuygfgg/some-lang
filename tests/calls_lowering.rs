//! Direct-call lowering, finalization, and verification tests.

use std::collections::BTreeMap;

use some_lang::diagnostic::Diagnostic;
use some_lang::driver::compile_source;
use some_lang::frontend::parse_source;
use some_lang::ids::{BlockId, BodyId, CallSiteId, DefId, TypeId};
use some_lang::mir::body::{
    ArgumentConvention, CallTarget, LocalRole, OperationKind, TerminatorKind, TypedBody,
};
use some_lang::mir::{
    finalize_program, lower_program, verify_program, ConstantPool, FinalizeOutput, LowerOutput,
    SignatureTable,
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
    let file = sources.add_file("calls.lang", text).expect("source file");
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

    fn body_id(&self, name: &str) -> BodyId {
        let def = self
            .definitions
            .value(name)
            .unwrap_or_else(|| panic!("missing value {name}"))
            .def_id;
        *self
            .body_of
            .get(&def)
            .unwrap_or_else(|| panic!("missing body for {name}"))
    }
}

fn diagnostics(text: &str) -> Vec<Diagnostic> {
    match compile_source("calls.lang", text) {
        Ok(_) => Vec::new(),
        Err(diagnostics) => diagnostics,
    }
}

fn has_message(diagnostics: &[Diagnostic], needle: &str) -> bool {
    diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains(needle))
}

fn calls(body: &TypedBody) -> Vec<(BlockId, CallSiteId, CallTarget)> {
    body.iter_blocks()
        .filter_map(|(block, data)| match &data.terminator.kind {
            TerminatorKind::Call { site, target, .. } => Some((block, *site, target.clone())),
            _ => None,
        })
        .collect()
}

fn is_i64(types: &TypeInterner, id: TypeId) -> bool {
    matches!(types.get(id), Some(TypeKind::Integer(IntType::I64)))
}

#[test]
fn byte_slice_functions_require_the_same_borrow_for_direct_and_indirect_calls() {
    for callee in ["take_bytes", "indirect"] {
        let source = |argument: &str| {
            format!(
                "fn take_bytes(value: &[u8]) -> void {{}}\n\
                 fn main() -> void {{\n\
                     let a: [u8; 1] = [65];\n\
                     let indirect: fn(&[u8]) -> void = take_bytes;\n\
                     {callee}({argument});\n\
                 }}"
            )
        };
        let errors = diagnostics(&source("a"));
        assert!(has_message(&errors, "mismatch"), "{callee}: {errors:?}");
        let errors = diagnostics(&source("&a[..]"));
        assert!(errors.is_empty(), "{callee}: {errors:?}");
    }
}

#[test]
fn production_print_accepts_an_owned_byte_sequence() {
    let errors = diagnostics("fn main() -> void { let a: [u8; 1] = [65]; print(a); }");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn direct_non_generic_call_has_body_target_ordered_arguments_and_continuation() {
    let finalized = finalized(
        "fn foo(x: i64) -> i64 { x }\n\
         fn main() -> void {\n\
             let x: i64 = 7;\n\
             let y: i64 = foo(x);\n\
         }\n",
    );
    let main = finalized.body("main");
    let foo = finalized.body_id("foo");
    let call = calls(main);
    assert_eq!(call.len(), 1, "{call:?}");
    let (block, site, target) = &call[0];
    assert_eq!(*target, CallTarget::Direct(foo));
    assert_eq!(*site, CallSiteId::from_u32(0));

    let TerminatorKind::Call {
        arguments,
        destination,
        continuation,
        type_arguments,
        ..
    } = &main.block(*block).expect("block").terminator.kind
    else {
        panic!("expected a call terminator");
    };
    assert!(type_arguments.is_empty());
    assert_eq!(arguments.len(), 1);
    assert_eq!(arguments[0].convention, ArgumentConvention::Value);
    assert!(main.place(*destination).is_some());
    assert!(main.block(*continuation).is_some());

    let x = main
        .iter_locals()
        .find(|(_, declaration)| declaration.role == LocalRole::Binding)
        .map(|(id, _)| id)
        .expect("binding local");
    let reads = main
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter(|operation| match operation.kind {
            OperationKind::Copy { source, .. } | OperationKind::Move { source, .. } => main
                .place(source)
                .is_some_and(|place| place.base == x && place.is_direct()),
            _ => false,
        })
        .count();
    assert_eq!(reads, 1, "the argument place is evaluated exactly once");
}

#[test]
fn explicit_generic_call_records_the_instantiated_type_argument() {
    let finalized = finalized(
        "fn identity<T>(value: T) -> T { move value }\n\
         fn main() -> void {\n\
             let x: i64 = 9;\n\
             let y: i64 = identity::<i64>(x);\n\
         }\n",
    );
    let main = finalized.body("main");
    let identity = finalized.body_id("identity");
    let call = calls(main);
    assert_eq!(call.len(), 1);
    let (block, _, target) = &call[0];
    assert_eq!(*target, CallTarget::Direct(identity));
    let TerminatorKind::Call { type_arguments, .. } =
        &main.block(*block).expect("block").terminator.kind
    else {
        panic!("expected call");
    };
    assert_eq!(type_arguments.len(), 1);
    assert!(
        is_i64(&finalized.types, type_arguments[0]),
        "type argument should be i64, found {:?}",
        finalized.types.get(type_arguments[0])
    );
    assert_ne!(
        type_arguments[0],
        TypeId::from_u32(0),
        "placeholder must be gone"
    );
}

#[test]
fn inferred_generic_call_solves_the_type_argument_at_finalize() {
    let finalized = finalized(
        "fn identity<T>(value: T) -> T { move value }\n\
         fn main() -> void {\n\
             let x: i64 = 3;\n\
             let y: i64 = identity(x);\n\
         }\n",
    );
    let main = finalized.body("main");
    let (block, _, _) = &calls(main)[0];
    let TerminatorKind::Call { type_arguments, .. } =
        &main.block(*block).expect("block").terminator.kind
    else {
        panic!("expected call");
    };
    assert_eq!(type_arguments.len(), 1);
    assert!(is_i64(&finalized.types, type_arguments[0]));
}

#[test]
fn nested_call_arguments_are_lowered_left_to_right_in_block_order() {
    let finalized = finalized(
        "fn g(x: i64) -> i64 { x }\n\
         fn h(x: i64) -> i64 { x }\n\
         fn f(a: i64, b: i64) -> i64 { a + b }\n\
         fn main() -> void {\n\
             let r: i64 = f(g(1), h(2));\n\
         }\n",
    );
    let main = finalized.body("main");
    let g = finalized.body_id("g");
    let h = finalized.body_id("h");
    let f = finalized.body_id("f");
    let calls = calls(main);
    assert_eq!(calls.len(), 3);
    assert_eq!(calls[0].2, CallTarget::Direct(g));
    assert_eq!(calls[1].2, CallTarget::Direct(h));
    assert_eq!(calls[2].2, CallTarget::Direct(f));
    assert!(calls[0].0 < calls[1].0, "g must precede h");
    assert!(calls[1].0 < calls[2].0, "h must precede f");
    assert_eq!(calls[0].1, CallSiteId::from_u32(0));
    assert_eq!(calls[1].1, CallSiteId::from_u32(1));
    assert_eq!(calls[2].1, CallSiteId::from_u32(2));
}

#[test]
fn noncopyable_argument_requires_move_and_shared_references_copy() {
    let rejected = diagnostics(
        "fn take(r: &mut i64) -> void {}\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r: &mut i64 = &mut x;\n\
             take(r);\n\
         }\n",
    );
    assert!(
        has_message(&rejected, "cannot be copied implicitly")
            || has_message(&rejected, "move required"),
        "{rejected:?}"
    );

    let accepted = diagnostics(
        "fn take(r: &mut i64) -> void {}\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r: &mut i64 = &mut x;\n\
             take(move r);\n\
         }\n",
    );
    assert!(accepted.is_empty(), "{accepted:?}");

    let shared = diagnostics(
        "fn look(r: &i64) -> void {}\n\
         fn main() -> void {\n\
             let x: i64 = 1;\n\
             let r: &i64 = &x;\n\
             look(r);\n\
         }\n",
    );
    assert!(shared.is_empty(), "{shared:?}");
}

#[test]
fn call_diagnostics_identify_wrong_arity_unknown_names_and_non_callable_values() {
    let arity = diagnostics(
        "fn foo(a: i64, b: i64) -> void {}\n\
         fn main() -> void { foo(1); }\n",
    );
    let arity_diagnostic = arity
        .iter()
        .find(|diagnostic| diagnostic.message.contains("expects 2 argument(s)"))
        .unwrap_or_else(|| panic!("missing arity diagnostic: {arity:?}"));
    assert!(arity_diagnostic.primary.end > arity_diagnostic.primary.start);

    let unknown = diagnostics("fn main() -> void { missing(1); }\n");
    assert!(
        has_message(&unknown, "unknown function `missing`"),
        "{unknown:?}"
    );

    let local = diagnostics(
        "fn main() -> void {\n\
             let f: i64 = 1;\n\
             f();\n\
         }\n",
    );
    assert!(has_message(&local, "non-callable type"), "{local:?}");
}

#[test]
fn verification_accepts_and_rejects_call_arity_after_finalize() {
    let finalized = finalized(
        "fn foo(a: i64, b: i64) -> i64 { a + b }\n\
         fn main() -> void {\n\
             let x: i64 = foo(1, 2);\n\
         }\n",
    );
    let mut bodies = finalized.output.bodies.clone();
    let signatures = finalized.output.signatures.clone();
    let types = &finalized.types;
    let constants = finalized.output.constants.clone();

    let references: Vec<&TypedBody> = bodies.iter().collect();
    let accepted = verify_program(&references, &signatures, types, &constants);
    assert!(accepted.is_empty(), "{accepted:?}");

    let main_id = finalized.body_id("main");
    let main = bodies
        .iter_mut()
        .find(|body| body.id == main_id)
        .expect("main body");
    for (_, block) in main.blocks.iter_mut() {
        if let TerminatorKind::Call { arguments, .. } = &mut block.terminator.kind {
            arguments.pop();
        }
    }
    let references: Vec<&TypedBody> = bodies.iter().collect();
    let rejected = verify_program(&references, &signatures, types, &constants);
    assert!(
        rejected
            .iter()
            .any(|diagnostic| diagnostic.message.contains("argument")),
        "{rejected:?}"
    );
}

#[test]
fn call_results_flow_through_if_and_return_context() {
    let finalized = finalized(
        "fn identity<T>(value: T) -> T { move value }\n\
         fn main() -> i64 {\n\
             if (true) { identity(1) } else { identity(2) }\n\
         }\n",
    );
    let main = finalized.body("main");
    let calls = calls(main);
    assert_eq!(calls.len(), 2);
    for (block, _, _) in calls {
        let TerminatorKind::Call {
            type_arguments,
            destination,
            ..
        } = &main.block(block).expect("block").terminator.kind
        else {
            panic!("expected call");
        };
        assert_eq!(type_arguments.len(), 1);
        assert!(is_i64(&finalized.types, type_arguments[0]));
        assert!(main.place(*destination).is_some());
    }
}

#[test]
fn call_sites_and_block_order_are_deterministic() {
    let text = "fn g(x: i64) -> i64 { x }\n\
                fn h(x: i64) -> i64 { x }\n\
                fn f(a: i64, b: i64) -> i64 { a + b }\n\
                fn main() -> void { let r: i64 = f(g(1), h(2)); }\n";
    let first = finalized(text);
    let second = finalized(text);
    assert_eq!(calls(first.body("main")), calls(second.body("main")));
}

#[test]
fn unreachable_top_level_functions_and_their_calls_are_still_lowered() {
    let finalized = finalized(
        "fn main() -> void {}\n\
         fn helper(x: i64) -> i64 { x }\n\
         fn caller() -> i64 { helper(1) }\n",
    );
    let caller = finalized.body("caller");
    let helper = finalized.body_id("helper");
    let calls = calls(caller);
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].2, CallTarget::Direct(helper));
}

#[test]
fn reserved_intrinsic_calls_lower_with_prelude_targets_and_type_arguments() {
    let finalized = finalized(
        "fn main() -> void {\n\
             cancel_requested();\n\
             let values: Array<i64> = array::<i64>();\n\
         }\n",
    );
    let main = finalized.body("main");
    let calls = calls(main);
    assert_eq!(calls.len(), 2);
    assert!(matches!(calls[0].2, CallTarget::Intrinsic(_)));
    assert!(matches!(calls[1].2, CallTarget::Intrinsic(_)));

    let array_block = calls[1].0;
    let TerminatorKind::Call { type_arguments, .. } =
        &main.block(array_block).expect("block").terminator.kind
    else {
        panic!("expected call");
    };
    assert_eq!(type_arguments.len(), 1);
    assert!(is_i64(&finalized.types, type_arguments[0]));
}

#[test]
fn never_returning_intrinsic_still_has_a_continuation() {
    let finalized = finalized("fn main() -> void { abort(); }\n");
    let main = finalized.body("main");
    let calls = calls(main);
    assert_eq!(calls.len(), 1);
    let (block, _, target) = &calls[0];
    assert!(matches!(target, CallTarget::Intrinsic(_)));
    let TerminatorKind::Call { continuation, .. } =
        &main.block(*block).expect("block").terminator.kind
    else {
        panic!("expected call");
    };
    assert!(main.block(*continuation).is_some());
}

#[test]
fn verification_rejects_generic_type_argument_arity_mismatch() {
    let finalized = finalized(
        "fn identity<T>(value: T) -> T { move value }\n\
         fn main() -> void {\n\
             let x: i64 = identity::<i64>(1);\n\
         }\n",
    );
    let mut bodies = finalized.output.bodies.clone();
    let signatures = finalized.output.signatures.clone();
    let constants = finalized.output.constants.clone();
    let main_id = finalized.body_id("main");
    let main = bodies
        .iter_mut()
        .find(|body| body.id == main_id)
        .expect("main body");
    for (_, block) in main.blocks.iter_mut() {
        if let TerminatorKind::Call { type_arguments, .. } = &mut block.terminator.kind {
            type_arguments.clear();
        }
    }

    let references: Vec<&TypedBody> = bodies.iter().collect();
    let rejected = verify_program(&references, &signatures, &finalized.types, &constants);
    assert!(
        rejected
            .iter()
            .any(|diagnostic| diagnostic.message.contains("type argument")),
        "{rejected:?}"
    );
}
