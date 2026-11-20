//! Array literal, index place, and slice place lowering/typing tests.
//!
//! These tests inspect lowered draft MIR and finalized typed MIR. Array
//! iteration, intrinsics, and runtime execution of owned arrays are deferred to
//! later milestones.

use std::collections::BTreeMap;

use some_lang::frontend::parse_source;
use some_lang::ids::{BodyId, DefId, LocalId, TypeId};
use some_lang::mir::body::{AggregateKind, LocalRole, OperationKind, TypedBody};
use some_lang::mir::place::Projection;
use some_lang::mir::{
    finalize_program, lower_program, ConstantPool, FinalizeOutput, LowerOutput, SignatureTable,
};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::{IntType, RefMode, TypeInterner, TypeKind};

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
    let file = sources.add_file("arrays.lang", text).expect("source file");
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
        self.output
            .bodies
            .iter()
            .find(|body| body.id == id)
            .unwrap_or_else(|| panic!("missing typed body {id}"))
    }

    fn array_definition(&self) -> some_lang::ids::TypeDefId {
        self.definitions
            .prelude_type_ids()
            .expect("prelude type ids")
            .array
    }
}

fn binding_locals(body: &TypedBody) -> Vec<LocalId> {
    body.iter_locals()
        .filter(|(_, declaration)| declaration.role == LocalRole::Binding)
        .map(|(id, _)| id)
        .collect()
}

fn constructs(body: &TypedBody) -> Vec<&AggregateKind> {
    body.iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter_map(|operation| match &operation.kind {
            OperationKind::Construct { kind, .. } => Some(kind),
            _ => None,
        })
        .collect()
}

fn operations(body: &TypedBody) -> Vec<&OperationKind> {
    body.iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .map(|operation| &operation.kind)
        .collect()
}

fn places_with(body: &TypedBody, predicate: impl Fn(&Projection) -> bool) -> Vec<Vec<Projection>> {
    let mut result = Vec::new();
    for (_, place) in body.iter_places() {
        if place.projections.iter().any(&predicate) {
            result.push(place.projections.clone());
        }
    }
    result
}

fn is_i64(types: &TypeInterner, ty: TypeId) -> bool {
    matches!(types.get(ty), Some(TypeKind::Integer(IntType::I64)))
}

fn is_slice_reference(types: &TypeInterner, ty: TypeId, mode: RefMode) -> bool {
    match types.get(ty) {
        Some(TypeKind::Reference {
            mode: actual,
            target,
        }) => *actual == mode && matches!(types.get(*target), Some(TypeKind::Slice { .. })),
        _ => false,
    }
}

fn assert_lowering_error(text: &str, needle: &str) {
    let lowered = draft(text);
    assert!(
        !lowered.output.is_ok(),
        "expected a rejection containing {needle:?}"
    );
    assert!(
        lowered
            .output
            .diagnostics
            .iter()
            .chain(
                lowered
                    .output
                    .program
                    .requests
                    .iter()
                    .flat_map(|requests| { requests.inference.diagnostics.iter() })
            )
            .any(|diagnostic| diagnostic.message.contains(needle)),
        "expected a diagnostic containing {needle:?}, got {:?}",
        lowered.output.diagnostics
    );
}

#[test]
fn array_literal_defaults_to_owned_array_of_i64() {
    let finalized = finalized("fn main() -> void { let a = [1, 2, 3]; }\n");
    let body = finalized.body("main");
    let array = &body.locals[binding_locals(body)[0]];

    let TypeKind::Nominal {
        definition,
        arguments,
    } = finalized.types.get(array.ty).expect("array local type")
    else {
        panic!(
            "default array literal is not an owned array: {:?}",
            array.ty
        );
    };
    assert_eq!(*definition, finalized.array_definition());
    assert!(is_i64(&finalized.types, arguments[0]));

    let constructs = constructs(body);
    assert_eq!(constructs.len(), 1);
    let AggregateKind::Array { element } = constructs[0] else {
        panic!("expected owned Array construct, got {:?}", constructs[0]);
    };
    assert!(is_i64(&finalized.types, *element));
    let field_count = body
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .find_map(|operation| match &operation.kind {
            OperationKind::Construct { fields, .. } => Some(fields.len()),
            _ => None,
        })
        .expect("construct fields");
    assert_eq!(field_count, 3);
}

#[test]
fn contextual_inline_array_selects_inline_aggregate() {
    let finalized = finalized("fn main() -> void { let a: [i64; 3] = [1, 2, 3]; }\n");
    let body = finalized.body("main");
    let array = &body.locals[binding_locals(body)[0]];

    let TypeKind::InlineArray { element, length } =
        finalized.types.get(array.ty).expect("array local type")
    else {
        panic!("contextual literal is not an inline array: {:?}", array.ty);
    };
    assert!(is_i64(&finalized.types, *element));
    assert_eq!(*length, 3);

    let constructs = constructs(body);
    assert_eq!(constructs.len(), 1);
    let AggregateKind::InlineArray {
        element: construct_element,
        length: construct_length,
    } = constructs[0]
    else {
        panic!("expected inline array construct, got {:?}", constructs[0]);
    };
    assert_eq!(*construct_element, *element);
    assert_eq!(*construct_length, 3);
}

#[test]
fn empty_literals_take_the_contextual_element_type() {
    let owned = finalized("fn main() -> void { let a: Array<i64> = []; }\n");
    let body = owned.body("main");
    let array = &body.locals[binding_locals(body)[0]];
    let TypeKind::Nominal {
        definition,
        arguments,
    } = owned.types.get(array.ty).expect("array local type")
    else {
        panic!("empty literal is not an owned array");
    };
    assert_eq!(*definition, owned.array_definition());
    assert!(is_i64(&owned.types, arguments[0]));
    assert!(matches!(
        constructs(body).as_slice(),
        [AggregateKind::Array { .. }]
    ));

    let inline = finalized("fn main() -> void { let a: [i64; 0] = []; }\n");
    let body = inline.body("main");
    assert!(matches!(
        constructs(body).as_slice(),
        [AggregateKind::InlineArray { length: 0, .. }]
    ));
}

#[test]
fn array_length_and_element_type_errors_are_reported() {
    assert_lowering_error(
        "fn main() -> void { let a: [i64; 3] = [1, 2]; }\n",
        "expected inline array length",
    );
    assert_lowering_error(
        "fn main() -> void { let a: Array<i64> = [1, true]; }\n",
        "mismatch",
    );
    assert_lowering_error("fn main() -> void { let a = []; }\n", "type information");
}

#[test]
fn index_place_reads_writes_and_compound_updates_once() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let x: i64 = a[0];\n\
             a[1] = 5;\n\
             a[2] += 2;\n\
         }\n",
    );
    let body = finalized.body("main");

    let index_places = places_with(body, |projection| {
        matches!(projection, Projection::Index(_))
    });
    assert_eq!(index_places.len(), 3, "{index_places:?}");
    for place in &index_places {
        for projection in place {
            if let Projection::Index(local) = projection {
                let ty = body.local_type(*local).expect("index local");
                assert!(
                    matches!(finalized.types.get(*ty), Some(TypeKind::Integer(_))),
                    "index local is not an integer"
                );
            }
        }
    }

    let ops = operations(body);
    assert_eq!(
        ops.iter()
            .filter(|kind| matches!(kind, OperationKind::Copy { .. }))
            .count(),
        2,
        "one plain index read and one compound read"
    );
    assert_eq!(
        ops.iter()
            .filter(|kind| matches!(
                kind,
                OperationKind::Binary {
                    op: some_lang::mir::BinaryOp::Add,
                    ..
                }
            ))
            .count(),
        1
    );

    let copy_source = ops
        .iter()
        .find_map(|kind| match kind {
            OperationKind::Copy { source, .. } => Some(*source),
            _ => None,
        })
        .expect("plain read copy");
    let copy_place = body.place(copy_source).expect("copy place");
    assert!(matches!(
        copy_place.projections.as_slice(),
        [Projection::Index(_)]
    ));

    let binary_index = ops
        .iter()
        .position(|kind| {
            matches!(
                kind,
                OperationKind::Binary {
                    op: some_lang::mir::BinaryOp::Add,
                    ..
                }
            )
        })
        .expect("compound add");
    let compound_copy = ops[..binary_index]
        .iter()
        .rposition(|kind| matches!(kind, OperationKind::Copy { .. }))
        .expect("compound read");
    let compound_move = ops[binary_index..]
        .iter()
        .position(|kind| matches!(kind, OperationKind::Move { .. }))
        .map(|offset| binary_index + offset)
        .expect("compound write");
    assert!(compound_copy < binary_index);
    assert!(binary_index < compound_move);

    let compound_source = match ops[compound_copy] {
        OperationKind::Copy { source, .. } => *source,
        other => panic!("compound read is not a copy: {other:?}"),
    };
    let compound_destination = match ops[compound_move] {
        OperationKind::Move { destination, .. } => *destination,
        other => panic!("compound write is not a move: {other:?}"),
    };
    assert_eq!(
        body.place(compound_source),
        body.place(compound_destination),
        "compound assignment resolves and reads its destination place once"
    );
}

#[test]
fn index_places_work_on_inline_arrays() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let x: i64 = a[1];\n\
             a[2] = 4;\n\
         }\n",
    );
    let body = finalized.body("main");
    let index_places = places_with(body, |projection| {
        matches!(projection, Projection::Index(_))
    });
    assert_eq!(index_places.len(), 2, "{index_places:?}");
    for place in &index_places {
        if let [Projection::Index(local)] = place.as_slice() {
            let ty = body.local_type(*local).expect("index local");
            assert!(matches!(
                finalized.types.get(*ty),
                Some(TypeKind::Integer(_))
            ));
        } else {
            panic!("unexpected inline index place: {place:?}");
        }
    }
}

#[test]
fn slice_places_record_optional_bounds_and_borrow_types() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let a: [i64; 4] = [1, 2, 3, 4];\n\
             let s = &a[1..3];\n\
             let t = &a[..];\n\
             let u = &a[1..];\n\
             let v = &a[..2];\n\
         }\n",
    );
    let body = finalized.body("main");
    let bindings = binding_locals(body);
    assert_eq!(bindings.len(), 5);
    for local in bindings.iter().skip(1) {
        let ty = body.local_type(*local).expect("slice binding");
        assert!(
            is_slice_reference(&finalized.types, *ty, RefMode::Shared),
            "slice borrow is not `&[i64]`: {:?}",
            finalized.types.get(*ty)
        );
    }

    let mut shapes = Vec::new();
    for place in places_with(body, |projection| {
        matches!(projection, Projection::Subslice { .. })
    }) {
        for projection in place {
            if let Projection::Subslice { start, end } = projection {
                for bound in [start, end].into_iter().flatten() {
                    let ty = body.local_type(bound).expect("bound local");
                    assert!(matches!(
                        finalized.types.get(*ty),
                        Some(TypeKind::Integer(_))
                    ));
                }
                shapes.push((start.is_some(), end.is_some()));
            }
        }
    }
    assert_eq!(
        shapes,
        vec![(true, true), (false, false), (true, false), (false, true)]
    );

    assert_eq!(
        operations(body)
            .iter()
            .filter(|kind| matches!(kind, OperationKind::Borrow { .. }))
            .count(),
        4
    );
}

#[test]
fn mutable_slice_borrow_has_exclusive_slice_type() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let @a: [i64; 4] = [1, 2, 3, 4];\n\
             let m = &mut a[1..3];\n\
         }\n",
    );
    let body = finalized.body("main");
    let mutable = &body.locals[binding_locals(body)[1]];
    assert!(
        is_slice_reference(&finalized.types, mutable.ty, RefMode::Exclusive),
        "mutable slice borrow is not `&mut [i64]`: {:?}",
        finalized.types.get(mutable.ty)
    );
    let borrow_modes: Vec<_> = operations(body)
        .into_iter()
        .filter_map(|kind| match kind {
            OperationKind::Borrow { mode, .. } => Some(*mode),
            _ => None,
        })
        .collect();
    assert_eq!(borrow_modes, vec![RefMode::Exclusive]);
}

#[test]
fn slice_references_are_dereferenced_for_index_and_range_places() {
    let finalized = finalized(
        "fn main() -> void {\n\
             let data: [i64; 4] = [1, 2, 3, 4];\n\
             let view: &[i64] = &data[..];\n\
             let x: i64 = view[1];\n\
             let s = &view[1..3];\n\
         }\n",
    );
    let body = finalized.body("main");
    let bindings = binding_locals(body);
    let x_ty = body.local_type(bindings[2]).expect("x type");
    assert!(is_i64(&finalized.types, *x_ty));
    let slice_ty = body.local_type(bindings[3]).expect("s type");
    assert!(
        is_slice_reference(&finalized.types, *slice_ty, RefMode::Shared),
        "slice-of-slice is not `&[i64]`: {:?}",
        finalized.types.get(*slice_ty)
    );

    let indexed = places_with(body, |projection| {
        matches!(projection, Projection::Index(_))
    });
    assert!(
        indexed.iter().all(|place| matches!(
            place.as_slice(),
            [Projection::Dereference, Projection::Index(_)]
        )),
        "index through a slice reference must dereference first: {indexed:?}"
    );
    let sliced = places_with(body, |projection| {
        matches!(projection, Projection::Subslice { .. })
    });
    assert!(
        sliced.iter().all(|place| {
            matches!(
                place.as_slice(),
                [Projection::Dereference, Projection::Subslice { .. }]
            ) || matches!(place.as_slice(), [Projection::Subslice { .. }])
        }),
        "unexpected slice reference place: {sliced:?}"
    );
}

#[test]
fn index_and_slice_type_errors_are_structured() {
    assert_lowering_error(
        "fn main() -> void { let a: [i64; 3] = [1, 2, 3]; let x = a[true]; }\n",
        "not numeric",
    );
    assert_lowering_error(
        "fn main() -> void { let a: i64 = 1; let s = &a[0..1]; }\n",
        "cannot be sliced",
    );
    assert_lowering_error(
        "fn main() -> void { let a: [i64; 3] = [1, 2, 3]; let s = a[..]; }\n",
        "standalone slice value",
    );
    assert_lowering_error(
        "fn main() -> void { let a: [i64; 3] = [1, 2, 3]; let @i: bool = true; let s = &a[i..]; }\n",
        "not numeric",
    );
    assert_lowering_error("fn main() -> void { let r = 0..3; }\n", "range expression");
}

#[test]
fn array_lowering_and_spans_are_deterministic() {
    let text = "fn main() -> void {\n\
                    let @a: Array<i64> = [1, 2, 3];\n\
                    let x = a[0];\n\
                    let s = &a[1..3];\n\
                }\n";
    let first = finalized(text);
    let second = finalized(text);
    assert_eq!(
        format!("{:?}", first.output.bodies),
        format!("{:?}", second.output.bodies),
        "repeated array lowering must be deterministic"
    );

    for body in &first.output.bodies {
        for (_, block) in body.iter_blocks() {
            assert!(!block.terminator.source.primary.is_synthetic());
            for operation in &block.operations {
                assert!(!operation.source.primary.is_synthetic());
            }
        }
    }
}
