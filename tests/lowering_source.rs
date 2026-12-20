//! Source-to-draft-MIR lowering tests.

use some_lang::diagnostic::Diagnostic;
use some_lang::frontend::parse_source;
use some_lang::ids::{DefId, LocalId, TypeId};
use some_lang::mir::body::{CleanupReason, LocalRole, OperationKind, TerminatorKind};
use some_lang::mir::draft::{DraftBody, DraftOpKind, UnresolvedOp};
use some_lang::mir::{
    lower_program, Constant, ConstantPool, LowerOutput, Projection, SignatureTable,
};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::{IntType, TypeInterner, TypeKind, TypeTerm};

struct Lowered {
    output: LowerOutput,
    definitions: Definitions,
    types: TypeInterner,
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

    fn def_id(&self, name: &str) -> DefId {
        self.definitions
            .value(name)
            .unwrap_or_else(|| panic!("missing value {name}"))
            .def_id
    }

    fn body_requests(&self, name: &str) -> &some_lang::mir::BodyRequests {
        let def = self.def_id(name);
        let body = *self.output.program.body_of.get(&def).expect("body id");
        self.output
            .program
            .body_requests(body)
            .expect("body requests")
    }
}

fn lower(text: &str) -> Lowered {
    let mut sources = SourceMap::new();
    let file = sources
        .add_file("lowering.lang", text)
        .expect("source file");
    let parsed = parse_source(file, text);
    assert!(
        parsed.diagnostics.is_empty(),
        "unexpected parse diagnostics: {:?}",
        parsed.diagnostics
    );
    let mut collected = Definitions::collect(&parsed.file);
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
        &mut collected.definitions,
        &mut types,
        &mut signatures,
        &mut constants,
    );
    Lowered {
        output,
        definitions: collected.definitions,
        types,
    }
}

fn concrete(body: &DraftBody) -> Vec<&OperationKind> {
    body.blocks
        .iter()
        .flat_map(|(_, block)| block.operations.iter())
        .filter_map(|operation| operation.as_concrete())
        .collect()
}

fn unresolved(body: &DraftBody) -> Vec<&UnresolvedOp> {
    body.blocks
        .iter()
        .flat_map(|(_, block)| block.operations.iter())
        .filter_map(|operation| operation.as_unresolved())
        .collect()
}

fn block_operations(
    body: &DraftBody,
    block: some_lang::ids::BlockId,
) -> &[some_lang::mir::DraftOperation] {
    &body.block(block).expect("block").operations
}

fn binding_locals(body: &DraftBody) -> Vec<LocalId> {
    body.iter_locals()
        .filter(|(_, declaration)| declaration.role == LocalRole::Binding)
        .map(|(id, _)| id)
        .collect()
}

fn is_integer(types: &TypeInterner, term: &TypeTerm, expected: IntType) -> bool {
    match term {
        TypeTerm::Resolved(id) => {
            matches!(types.get(*id), Some(TypeKind::Integer(kind)) if *kind == expected)
        }
        _ => false,
    }
}

fn has_type_id(types: &TypeInterner, id: TypeId, expected: IntType) -> bool {
    matches!(types.get(id), Some(TypeKind::Integer(kind)) if *kind == expected)
}

#[test]
fn straight_line_let_assignment_order_and_local_shape() {
    let lowered = lower(
        "fn main() -> void {\n\
             let @x: i64 = 5;\n\
             let y: i64 = move x;\n\
             x = 7;\n\
         }\n\
         fn inferred() -> void {\n\
             let z = 3;\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);

    let body = lowered.body("main");
    let operations = concrete(body);
    let kinds: Vec<&'static str> = operations
        .iter()
        .map(|kind| match kind {
            OperationKind::Constant { .. } => "Constant",
            OperationKind::Store { .. } => "Store",
            OperationKind::Move { .. } => "Move",
            OperationKind::Copy { .. } => "Copy",
            OperationKind::Borrow { .. } => "Borrow",
            OperationKind::Binary { .. } => "Binary",
            OperationKind::Unary { .. } => "Unary",
            OperationKind::Convert { .. } => "Convert",
            OperationKind::Drop { .. } => "Drop",
            OperationKind::Construct { .. } => "Construct",
            OperationKind::StorageLive(_) => "StorageLive",
            OperationKind::StorageDead(_) => "StorageDead",
            OperationKind::CheckPlace(_) => "CheckPlace",
            OperationKind::ProofStart { .. } => "ProofStart",
            OperationKind::ProofAssert { .. } => "ProofAssert",
            OperationKind::Cleanup { .. } => "Cleanup",
        })
        .collect();
    assert_eq!(
        kinds,
        vec!["Constant", "Store", "Move", "Store", "Constant", "Store", "Drop", "Drop"],
        "{kinds:?}"
    );

    let bindings = binding_locals(body);
    assert_eq!(bindings.len(), 2);
    let x = &body.locals[bindings[0]];
    let y = &body.locals[bindings[1]];
    assert!(is_integer(&lowered.types, &x.ty, IntType::I64));
    assert!(is_integer(&lowered.types, &y.ty, IntType::I64));
    assert!(x.binding_mutability.is_mutable());
    assert!(!y.binding_mutability.is_mutable());

    let inferred = lowered.body("inferred");
    let z = &inferred.locals[binding_locals(inferred)[0]];
    assert!(
        matches!(z.ty, TypeTerm::Var(_)),
        "unannotated let should stay a variable, found {:?}",
        z.ty
    );
}

#[test]
fn binary_lowers_left_to_right_and_compound_resolves_target_once() {
    let lowered = lower(
        "fn main() -> void {\n\
             let x: i64 = 1 + 2 * 3;\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let kinds: Vec<&'static str> = concrete(body)
        .iter()
        .map(|kind| match kind {
            OperationKind::Constant { .. } => "Constant",
            OperationKind::Binary { .. } => "Binary",
            OperationKind::Store { .. } => "Store",
            OperationKind::Drop { .. } => "Drop",
            _ => "Other",
        })
        .collect();
    assert_eq!(
        kinds,
        vec!["Constant", "Constant", "Constant", "Binary", "Binary", "Store", "Drop"],
        "left-to-right operand evaluation and inner product first"
    );
    let binaries: Vec<_> = concrete(body)
        .into_iter()
        .filter_map(|kind| match kind {
            OperationKind::Binary { op, .. } => Some(*op),
            _ => None,
        })
        .collect();
    assert_eq!(
        binaries,
        vec![some_lang::mir::BinaryOp::Mul, some_lang::mir::BinaryOp::Add]
    );

    let compound = lower(
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             x += 5;\n\
         }\n",
    );
    assert!(compound.output.is_ok(), "{:?}", compound.output.diagnostics);
    let body = compound.body("main");
    let reads = unresolved(body)
        .into_iter()
        .filter(|request| matches!(request, UnresolvedOp::ReadPlace { .. }))
        .count();
    assert_eq!(reads, 1, "compound assignment reads the destination once");
    let stores = concrete(body)
        .iter()
        .filter(|kind| matches!(kind, OperationKind::Store { .. }))
        .count();
    assert_eq!(stores, 2, "one let store and one compound store");
    let kinds: Vec<&'static str> = body
        .blocks
        .iter()
        .flat_map(|(_, block)| block.operations.iter())
        .map(|operation| match &operation.kind {
            DraftOpKind::Concrete(OperationKind::Constant { .. }) => "Constant",
            DraftOpKind::Concrete(OperationKind::Store { .. }) => "Store",
            DraftOpKind::Concrete(OperationKind::Binary { .. }) => "Binary",
            DraftOpKind::Concrete(OperationKind::Drop { .. }) => "Drop",
            DraftOpKind::Unresolved(UnresolvedOp::ReadPlace { .. }) => "ReadPlace",
            DraftOpKind::Concrete(_) => "Other",
            DraftOpKind::Unresolved(_) => "Unresolved",
        })
        .collect();
    assert_eq!(
        kinds,
        vec![
            "Constant",
            "Store",
            "ReadPlace",
            "Constant",
            "Binary",
            "Store",
            "Drop"
        ]
    );
}

#[test]
fn if_else_builds_branch_join_and_result_destination() {
    let lowered = lower(
        "fn main() -> void {\n\
             let c = true;\n\
             let v: i64 = if (c) { 1 } else { 2 };\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let branches: Vec<_> = body
        .blocks
        .iter()
        .filter_map(|(id, block)| match block.terminator.kind {
            TerminatorKind::Branch {
                then_block,
                else_block,
                ..
            } => Some((id, then_block, else_block)),
            _ => None,
        })
        .collect();
    assert_eq!(branches.len(), 1);
    let (_, then_block, else_block) = branches[0];
    assert_ne!(then_block, else_block);

    let then_goto = body
        .block(then_block)
        .expect("then block")
        .terminator
        .kind
        .clone();
    let else_goto = body
        .block(else_block)
        .expect("else block")
        .terminator
        .kind
        .clone();
    let TerminatorKind::Goto(then_join) = then_goto else {
        panic!("then branch does not join");
    };
    let TerminatorKind::Goto(else_join) = else_goto else {
        panic!("else branch does not join");
    };
    assert_eq!(then_join, else_join);

    let then_moves: Vec<_> = block_operations(body, then_block)
        .iter()
        .filter_map(|operation| match &operation.kind {
            DraftOpKind::Concrete(OperationKind::Move { destination, .. }) => Some(*destination),
            _ => None,
        })
        .collect();
    let else_moves: Vec<_> = block_operations(body, else_block)
        .iter()
        .filter_map(|operation| match &operation.kind {
            DraftOpKind::Concrete(OperationKind::Move { destination, .. }) => Some(*destination),
            _ => None,
        })
        .collect();
    assert_eq!(then_moves, else_moves);
    assert_eq!(then_moves.len(), 1);

    let join_ops = block_operations(body, then_join);
    assert!(join_ops.iter().any(|operation| matches!(
        &operation.kind,
        DraftOpKind::Concrete(OperationKind::Store { .. })
    )));
}

#[test]
fn while_builds_condition_body_and_backedge() {
    let lowered = lower(
        "fn main() -> void {\n\
             let @i: i64 = 0;\n\
             while (i < 3) { i += 1; }\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let entry = body.entry;
    let TerminatorKind::Goto(condition_block) = body.block(entry).expect("entry").terminator.kind
    else {
        panic!("entry does not jump to the condition");
    };
    let TerminatorKind::Branch {
        then_block,
        else_block,
        ..
    } = body
        .block(condition_block)
        .expect("condition")
        .terminator
        .kind
    else {
        panic!("condition does not branch");
    };
    assert_ne!(then_block, condition_block);
    assert_ne!(else_block, condition_block);
    let TerminatorKind::Goto(back_edge) = body.block(then_block).expect("body").terminator.kind
    else {
        panic!("body does not continue the loop");
    };
    assert_eq!(back_edge, condition_block);
    assert!(
        block_operations(body, condition_block)
            .iter()
            .any(|operation| matches!(operation.kind, DraftOpKind::Unresolved(_))),
        "condition evaluates before the branch"
    );
}

#[test]
fn short_circuit_puts_rhs_in_a_separate_block() {
    let lowered = lower(
        "fn main() -> void {\n\
             let a = true;\n\
             let b = false;\n\
             let c = a && b;\n\
         }\n\
         fn either() -> void {\n\
             let a = true;\n\
             let b = false;\n\
             let c = a || b;\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);

    for (name, rhs_is_then) in [("main", true), ("either", false)] {
        let body = lowered.body(name);
        let (branch_id, then_block, else_block) = body
            .blocks
            .iter()
            .find_map(|(id, block)| match block.terminator.kind {
                TerminatorKind::Branch {
                    then_block,
                    else_block,
                    ..
                } => Some((id, then_block, else_block)),
                _ => None,
            })
            .expect("short-circuit branch");

        let lhs_read = block_operations(body, branch_id)
            .iter()
            .any(|operation| matches!(operation.kind, DraftOpKind::Unresolved(_)));
        assert!(lhs_read, "lhs is evaluated in the branch block");
        let rhs_block = if rhs_is_then { then_block } else { else_block };
        let other_block = if rhs_is_then { else_block } else { then_block };
        assert_ne!(rhs_block, branch_id);
        assert_ne!(other_block, branch_id);
        assert!(
            block_operations(body, rhs_block)
                .iter()
                .any(|operation| matches!(operation.kind, DraftOpKind::Unresolved(_))),
            "rhs is evaluated in its own block"
        );
        let rhs_reads = block_operations(body, rhs_block)
            .iter()
            .filter(|operation| matches!(operation.kind, DraftOpKind::Unresolved(_)))
            .count();
        assert_eq!(rhs_reads, 1, "rhs is evaluated exactly once");
    }
}

#[test]
fn early_return_moves_result_then_drops_in_reverse_declaration_order() {
    let lowered = lower(
        "fn main() -> i64 {\n\
             let @a: i64 = 1;\n\
             let @b: i64 = 2;\n\
             let @c: i64 = 3;\n\
             return a;\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let (return_block, _) = body
        .blocks
        .iter()
        .find(|(_, block)| matches!(block.terminator.kind, TerminatorKind::Return))
        .expect("return block");
    let operations: Vec<_> = block_operations(body, return_block)
        .iter()
        .filter_map(|operation| operation.as_concrete())
        .collect();

    let move_index = operations
        .iter()
        .position(|kind| matches!(kind, OperationKind::Move { .. }))
        .expect("return value is moved");
    let drops: Vec<_> = operations
        .iter()
        .filter_map(|kind| match kind {
            OperationKind::Drop {
                target,
                reason: CleanupReason::Return,
            } => Some(*target),
            _ => None,
        })
        .collect();
    assert_eq!(drops.len(), 3);
    assert!(
        move_index
            < operations
                .iter()
                .position(|kind| matches!(kind, OperationKind::Drop { .. }))
                .expect("cleanup"),
        "return value moves before cleanup"
    );

    let bindings = binding_locals(body);
    let dropped_locals: Vec<LocalId> = drops
        .iter()
        .map(|place| body.place(*place).expect("drop place").base)
        .collect();
    let expected: Vec<LocalId> = bindings.iter().rev().copied().collect();
    assert_eq!(dropped_locals, expected);
}

#[test]
fn move_read_and_borrow_have_distinct_operations() {
    let lowered = lower(
        "fn main() -> void {\n\
             let x: i64 = 1;\n\
             let y: i64 = x;\n\
             let z: i64 = move x;\n\
             let r = &x;\n\
         }\n\
         fn mutable_borrow() -> void {\n\
             let @value: i64 = 0;\n\
             let r = &mut value;\n\
         }\n\
         fn dereference() -> void {\n\
             let value: i64 = 1;\n\
             let r = &value;\n\
             let read: i64 = *r;\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let reads = unresolved(body)
        .iter()
        .filter(|request| matches!(request, UnresolvedOp::ReadPlace { .. }))
        .count();
    assert_eq!(reads, 1, "plain read is an unresolved ReadPlace");
    let moves = concrete(body)
        .iter()
        .filter(|kind| matches!(kind, OperationKind::Move { .. }))
        .count();
    assert_eq!(moves, 1, "move is a concrete Move");
    let borrows: Vec<_> = concrete(body)
        .iter()
        .filter_map(|kind| match kind {
            OperationKind::Borrow { mode, .. } => Some(*mode),
            _ => None,
        })
        .collect();
    assert_eq!(borrows, vec![some_lang::types::RefMode::Shared]);

    let exclusive: Vec<_> = concrete(lowered.body("mutable_borrow"))
        .iter()
        .filter_map(|kind| match kind {
            OperationKind::Borrow { mode, .. } => Some(*mode),
            _ => None,
        })
        .collect();
    assert_eq!(exclusive, vec![some_lang::types::RefMode::Exclusive]);
    assert!(
        lowered.output.is_ok(),
        "dereference read must lower: {:?}",
        lowered.output.diagnostics
    );
}

#[test]
fn signed_literal_fits_i8_and_positive_overflow_is_reported() {
    let fits = lower("fn main() -> void { let x: i8 = -128; }\n");
    assert!(fits.output.is_ok(), "{:?}", fits.output.diagnostics);
    let body = fits.body("main");
    let constants: Vec<&Constant> = concrete(body)
        .iter()
        .filter_map(|kind| match kind {
            OperationKind::Constant { value, .. } => fits.output.program.constants.get(*value),
            _ => None,
        })
        .collect();
    assert_eq!(constants.len(), 1);
    match constants[0] {
        Constant::Int { ty, bits } => {
            assert!(has_type_id(&fits.types, *ty, IntType::I8));
            assert_eq!(*bits, 0x80);
        }
        other => panic!("unexpected literal constant {other:?}"),
    }

    let overflow = lower("fn main() -> void { let x: i8 = 128; }\n");
    assert!(
        overflow
            .output
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("does not fit")),
        "{:?}",
        overflow.output.diagnostics
    );
    assert!(!overflow.output.is_ok());
    assert!(!overflow.body_requests("main").is_ok());
}

#[test]
fn type_constraints_cover_if_arms_cast_operand_and_no_else() {
    let mismatched = lower(
        "fn main() -> void {\n\
             let c = true;\n\
             let x = if (c) { 1 } else { false };\n\
         }\n",
    );
    assert!(
        !mismatched.output.is_ok(),
        "mismatched arms must be rejected"
    );
    assert!(!mismatched.output.diagnostics.is_empty());

    let conversion = lower(
        "fn main() -> void {\n\
             let rows: usize = 12;\n\
             let signed = rows as i64;\n\
             let ratio = signed as f64 / 5.0;\n\
         }\n",
    );
    assert!(
        conversion.output.is_ok(),
        "conversion operand type is independent: {:?}",
        conversion.output.diagnostics
    );

    let no_else = lower(
        "fn main() -> void {\n\
             let c = true;\n\
             if (c) { let x = 1; }\n\
         }\n",
    );
    assert!(
        no_else.output.is_ok(),
        "if without else is void: {:?}",
        no_else.output.diagnostics
    );

    let no_else_value = lower(
        "fn main() -> void {\n\
             let c = true;\n\
             let x = if (c) { 1 };\n\
         }\n",
    );
    assert!(
        !no_else_value.output.is_ok(),
        "if without else cannot produce a non-void value"
    );
}

#[test]
fn unreachable_and_non_main_bodies_are_lowered() {
    let lowered = lower(
        "fn main() -> void {}\n\
         fn unused() -> i64 {\n\
             let x: i64 = 1;\n\
             x\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    assert_eq!(lowered.output.program.bodies.len(), 2);
    assert!(lowered
        .output
        .program
        .body_of
        .contains_key(&lowered.def_id("main")));
    assert!(lowered
        .output
        .program
        .body_of
        .contains_key(&lowered.def_id("unused")));
    assert!(!concrete(lowered.body("unused")).is_empty());
}

#[test]
fn every_point_has_a_source_span_and_lowering_is_deterministic() {
    let text = "fn main() -> i64 {\n\
                    let @x: i64 = 1;\n\
                    while (x < 3) { x += 1; }\n\
                    if (x == 3) { x } else { 0 }\n\
                }\n\
                fn other() -> void { let y = true; }\n";
    let first = lower(text);
    let second = lower(text);
    assert_eq!(
        format!("{:?}", first.output.program.bodies),
        format!("{:?}", second.output.program.bodies),
        "repeated lowering must be deterministic"
    );
    assert_eq!(first.output.program.bodies.len(), 2);

    for body in first.output.program.bodies.iter() {
        for (_, block) in body.blocks.iter() {
            assert!(!block.terminator.source.primary.is_synthetic());
            for operation in &block.operations {
                assert!(!operation.source.primary.is_synthetic());
            }
        }
    }
    let debug = format!("{:?}", first.body("main"));
    assert!(!debug.contains("ExprKind"));
    assert!(!debug.contains("ast::"));
}

#[test]
fn calling_a_non_callable_reports_a_type_error_and_emits_no_call() {
    let lowered = lower(
        "fn main() -> void {\n\
             let x: i64 = 1;\n\
             x();\n\
             let @y: i64 = 2;\n\
         }\n",
    );
    assert!(
        lowered
            .output
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("non-callable type")),
        "{:?}",
        lowered.output.diagnostics
    );
    assert!(!lowered.output.is_ok());
    let body = lowered.body("main");
    assert!(!body
        .blocks
        .iter()
        .any(|(_, block)| matches!(block.terminator.kind, TerminatorKind::Call { .. })));
    assert!(concrete(body).iter().any(|kind| matches!(
        kind,
        OperationKind::Constant { .. } | OperationKind::Store { .. }
    )));
}

#[test]
fn tuple_construction_is_supported_and_projects_tuple_fields() {
    let lowered = lower(
        "fn main() -> void {\n\
             let pair: (i64, i64) = (1, 2);\n\
             let first: i64 = pair.0;\n\
             let y: (i64, i64) = (3, 4);\n\
         }\n",
    );
    assert!(lowered.output.is_ok(), "{:?}", lowered.output.diagnostics);
    let body = lowered.body("main");
    let constructs = concrete(body)
        .iter()
        .filter(|kind| matches!(kind, OperationKind::Construct { .. }))
        .count();
    assert_eq!(constructs, 2, "annotated tuples construct concretely");
    let tuple_projection = body.blocks.iter().any(|(_, block)| {
        block.operations.iter().any(|operation| {
            operation
                .as_unresolved()
                .is_some_and(|request| match request {
                    UnresolvedOp::ReadPlace { place, .. } => {
                        body.place(*place).is_some_and(|place| {
                            matches!(place.projections.as_slice(), [Projection::TupleField(0)])
                        })
                    }
                    _ => false,
                })
        })
    });
    assert!(tuple_projection, "tuple field read projects .0");
}

#[test]
fn diagnostics_are_structured_values() {
    let lowered = lower("fn main() -> void { let x: i8 = 128; }\n");
    let diagnostics: &[Diagnostic] = &lowered.output.diagnostics;
    assert!(!diagnostics.is_empty());
    assert!(diagnostics
        .iter()
        .all(|diagnostic| !diagnostic.message.is_empty()));
}
