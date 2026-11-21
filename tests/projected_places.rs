//! Projected-place value types and copyability in the prepared shape.
//!
//! The abstract transfer schema is intentionally coarse: a place maps to one
//! base slot. That slot cannot decide whether `*r` is copyable, because the
//! reference itself is never copyable even when its pointee is. These tests
//! pin the per-place metadata that lets copy decisions use the projected value
//! type while access and presence checks continue to use the concrete slot.

use std::collections::BTreeMap;

use some_lang::analysis::{
    prepare_body_shape, AnalysisLimits, PreparedBodyShapeTable, RoleAllocator,
};
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked, CompiledProgram};
use some_lang::ids::{BodyId, PlaceId};
use some_lang::mir::{Place, Projection, TypedBody};
use some_lang::runtime::ExecutionOutcome;
use some_lang::types::{IntType, TypeKind};

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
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
    program
        .bodies
        .iter()
        .find(|body| body.id == body_id(program, name))
        .unwrap_or_else(|| panic!("missing typed body for {name}"))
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
                .expect("prepare body"),
        );
    }
    prepared
}

fn find_place<F>(body: &TypedBody, predicate: F) -> (PlaceId, &Place)
where
    F: Fn(&Place) -> bool,
{
    body.iter_places()
        .find(|(_, place)| predicate(place))
        .unwrap_or_else(|| panic!("no matching place in body {}", body.id))
}

fn run_output(program: CompiledProgram) -> Vec<u8> {
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected check success, got {diagnostics:?}"));
    match execute_checked(&checked, some_lang::runtime::ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn assert_i64(program: &CompiledProgram, ty: some_lang::ids::TypeId) {
    assert!(
        matches!(program.types.get(ty), Some(TypeKind::Integer(IntType::I64))),
        "expected i64, found {:?}",
        program.types.get(ty)
    );
}

#[test]
fn dereferenced_exclusive_i64_place_is_copyable() {
    let text = "fn read(r: &mut i64) -> i64 {\n\
                    *r\n\
                }\n\
                fn main() -> void {\n\
                    let @x: i64 = 7;\n\
                    print_i64(read(&mut x));\n\
                }\n";
    let program = compile("projected_deref_i64.lang", text);
    let prepared = prepare_all(&program);
    let read = body(&program, "read");
    let (place, _) = find_place(read, |place| place.projections == [Projection::Dereference]);
    let shape = &prepared.get(read.id).expect("read shape").shape;
    let ty = shape.place_value_type(place).expect("deref value type");
    assert_i64(&program, ty);
    assert_eq!(shape.place_copyable(place), Some(true));

    assert_eq!(run_output(program), b"7");
}

#[test]
fn exclusive_box_and_array_pointees_are_not_copyable() {
    let text = "fn take_box(r: &mut Box<i64>) -> Box<i64> {\n\
                    move *r\n\
                }\n\
                fn take_array(r: &mut Array<i64>) -> Array<i64> {\n\
                    move *r\n\
                }\n\
                fn main() -> void {}\n";
    let program = compile("projected_noncopy_pointees.lang", text);
    let prepared = prepare_all(&program);
    for name in ["take_box", "take_array"] {
        let body = body(&program, name);
        let (place, _) = find_place(body, |place| place.projections == [Projection::Dereference]);
        let shape = &prepared.get(body.id).expect("prepared body").shape;
        assert!(
            shape.place_value_type(place).is_some(),
            "{name} dereference should resolve"
        );
        assert_eq!(
            shape.place_copyable(place),
            Some(false),
            "{name} dereference must not be copyable"
        );
    }

    let bad = "fn bad(r: &mut Box<i64>) -> Box<i64> {\n\
                   let x = *r;\n\
                   move x\n\
               }\n\
               fn main() -> void {}\n";
    let diagnostics = compile_mir_test_source("projected_bad_copy.lang", bad)
        .expect_err("implicit copy of a Box pointee must be rejected");
    assert!(
        diagnostics.iter().any(
            |diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(_))
                && diagnostic
                    .message
                    .contains("move required for noncopyable place")
        ),
        "{diagnostics:?}"
    );
}

#[test]
fn tuple_and_variant_payload_fields_use_their_field_types() {
    let text = "fn tuple_head(pair: (i64, Box<i64>)) -> i64 {\n\
                    pair.0\n\
                }\n\
                fn tuple_tail(pair: (i64, Box<i64>)) -> Box<i64> {\n\
                    move pair.1\n\
                }\n\
                enum E { Pair(i64, Box<i64>) }\n\
                fn variant_head(e: E) -> i64 {\n\
                    match (move e) {\n\
                        E::Pair(head, tail) => { drop tail; head },\n\
                    }\n\
                }\n\
                fn main() -> void {}\n";
    let program = compile("projected_fields.lang", text);
    let prepared = prepare_all(&program);

    let tuple_head = body(&program, "tuple_head");
    let (head_place, _) = find_place(tuple_head, |place| {
        place.projections == [Projection::TupleField(0)]
    });
    let head_shape = &prepared.get(tuple_head.id).expect("tuple head shape").shape;
    assert_i64(
        &program,
        head_shape
            .place_value_type(head_place)
            .expect("tuple head type"),
    );
    assert_eq!(head_shape.place_copyable(head_place), Some(true));

    let tuple_tail = body(&program, "tuple_tail");
    let (tail_place, _) = find_place(tuple_tail, |place| {
        place.projections == [Projection::TupleField(1)]
    });
    let tail_shape = &prepared.get(tuple_tail.id).expect("tuple tail shape").shape;
    assert_eq!(
        tail_shape.place_copyable(tail_place),
        Some(false),
        "a Box tuple field must remain non-copyable"
    );

    let variant_head = body(&program, "variant_head");
    let (variant_head_place, _) = find_place(variant_head, |place| {
        matches!(
            place.projections.as_slice(),
            [Projection::VariantPayload(_, 0)]
        )
    });
    let variant_shape = &prepared
        .get(variant_head.id)
        .expect("variant head shape")
        .shape;
    assert_i64(
        &program,
        variant_shape
            .place_value_type(variant_head_place)
            .expect("variant head type"),
    );
    assert_eq!(variant_shape.place_copyable(variant_head_place), Some(true));

    let (variant_tail_place, _) = find_place(variant_head, |place| {
        matches!(
            place.projections.as_slice(),
            [Projection::VariantPayload(_, 1)]
        )
    });
    assert_eq!(
        variant_shape.place_copyable(variant_tail_place),
        Some(false),
        "a Box variant payload must remain non-copyable"
    );
}

#[test]
fn indexed_i64_element_is_copyable() {
    let text = "fn index_head(xs: &[i64]) -> i64 {\n\
                    xs[0]\n\
                }\n\
                fn main() -> void {}\n";
    let program = compile("projected_index.lang", text);
    let prepared = prepare_all(&program);
    let index_head = body(&program, "index_head");
    let (place, _) = find_place(index_head, |place| {
        place
            .iter_projections()
            .any(|projection| matches!(projection, Projection::Index(_)))
    });
    let shape = &prepared.get(index_head.id).expect("index shape").shape;
    let ty = shape.place_value_type(place).expect("index element type");
    assert_i64(&program, ty);
    assert_eq!(shape.place_copyable(place), Some(true));
}

#[test]
fn generic_parameter_pointee_is_not_implicitly_copyable() {
    let text = "fn take<T>(r: &mut T) -> T {\n\
                    move *r\n\
                }\n\
                fn main() -> void {}\n";
    let mut program = compile("projected_generic_pointee.lang", text);
    let mut prepared = prepare_all(&program);
    let take_id = body_id(&program, "take");
    let take = body(&program, "take");
    let (place, _) = find_place(take, |place| place.projections == [Projection::Dereference]);
    let shape = &prepared.get(take_id).expect("generic shape").shape;
    let ty = shape
        .place_value_type(place)
        .expect("parameter pointee type");
    assert!(
        matches!(program.types.get(ty), Some(TypeKind::Parameter(_))),
        "the generic pointee must remain a parameter, found {:?}",
        program.types.get(ty)
    );
    assert_eq!(shape.place_copyable(place), Some(false));

    let i64_ty = program.types.i64();
    let instantiated = prepared
        .instantiate(take_id, &[i64_ty], &mut program.types, &program.definitions)
        .expect("instantiate generic pointee");
    let instantiated_ty = instantiated
        .place_value_type(place)
        .expect("instantiated pointee type");
    assert_i64(&program, instantiated_ty);
    assert_eq!(
        instantiated.place_copyable(place),
        Some(true),
        "instantiation must recompute projected copyability"
    );

    let bad = "fn copy<T>(r: &mut T) -> T {\n\
                   *r\n\
               }\n\
               fn main() -> void {}\n";
    let diagnostics = compile_mir_test_source("projected_bad_generic_copy.lang", bad)
        .expect_err("implicit copy of a generic parameter pointee must be rejected");
    assert!(
        diagnostics.iter().any(
            |diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(_))
                && (diagnostic.message.contains("cannot be copied implicitly")
                    || diagnostic
                        .message
                        .contains("move required for noncopyable place"))
        ),
        "{diagnostics:?}"
    );
}

#[test]
fn nested_dereference_and_tuple_fields_resolve_from_the_target_type() {
    let text = "fn nested(pair: &mut (i64, &mut i64)) -> i64 {\n\
                    *(*pair).1\n\
                }\n\
                fn main() -> void {}\n";
    let program = compile("projected_nested.lang", text);
    let prepared = prepare_all(&program);
    let nested = body(&program, "nested");
    let (place, _) = find_place(nested, |place| {
        matches!(
            place.projections.as_slice(),
            [
                Projection::Dereference,
                Projection::TupleField(1),
                Projection::Dereference
            ]
        )
    });
    let shape = &prepared.get(nested.id).expect("nested shape").shape;
    let ty = shape.place_value_type(place).expect("nested pointee type");
    assert_i64(&program, ty);
    assert_eq!(shape.place_copyable(place), Some(true));
}

#[test]
fn boxed_resume_loop_copies_or_moves_yielded_i64() {
    let text = "gen counter(n: i64) -> i64 {\n\
                    let @i: i64 = 0;\n\
                    while (i < n) {\n\
                        yield i;\n\
                        i += 1;\n\
                    }\n\
                }\n\
                fn main() -> void {\n\
                    let @g = boxed(counter(3));\n\
                    let @sum: i64 = 0;\n\
                    while (true) {\n\
                        match (next(&mut *g)) {\n\
                            Option::Some(v) => { let x = v; sum += x; },\n\
                            Option::None => { break; },\n\
                        }\n\
                    }\n\
                    let done = unbox(move g);\n\
                    drop done;\n\
                    print_i64(sum);\n\
                }\n";
    let program = compile("projected_resume_value_loop.lang", text);
    assert_eq!(run_output(program), b"3");
}

#[test]
fn boxed_resume_loop_reads_yielded_exclusive_i64_pointee() {
    let text = "gen scratch(start: i64, count: usize) -> &mut i64 {\n\
                    let @scratch: [i64; 1] = [start];\n\
                    let saved = &mut scratch;\n\
                    let @index: usize = 0;\n\
                    while (index < count) {\n\
                        yield &mut (*saved)[0];\n\
                        index += 1;\n\
                        if (index < count) {\n\
                            (*saved)[0] += 1;\n\
                        }\n\
                    }\n\
                }\n\
                fn main() -> void {\n\
                    let @source = boxed(scratch(1, 3));\n\
                    while (true) {\n\
                        match (next(&mut *source)) {\n\
                            Option::Some(item) => { print_i64(*item); },\n\
                            Option::None => { break; },\n\
                        }\n\
                    }\n\
                    let completed = unbox(move source);\n\
                    drop completed;\n\
                }\n";
    let program = compile("projected_resume_deref_loop.lang", text);
    assert_eq!(run_output(program), b"123");
}
