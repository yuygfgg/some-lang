//! Declaration collection, declaration-type resolution, and type properties.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use some_lang::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use some_lang::frontend::ast::File;
use some_lang::frontend::parse_source;
use some_lang::ids::{BodyId, FieldId, GenericParamId, TypeId};
use some_lang::source::SourceMap;
use some_lang::types::definitions::{
    resolve_ast_type, CollectResult, Definitions, GenericScope, TypeDefKind, ValueKind,
};
use some_lang::types::interner::{TypeInterner, TypeSubstitution};
use some_lang::types::prelude::Prelude;
use some_lang::types::properties::{
    as_callable, as_generator_frame, as_numeric, as_reference, as_slice, field_by_name, field_type,
    is_copyable_shape, is_standalone_slice, iterator_source_item, nominal_info,
    type_requires_cleanup, variant_by_name, variant_payload, well_formed, IteratorKind,
    NumericCategory, PropertyError,
};
use some_lang::types::{IntType, RefMode, TypeKind};

fn parse(name: &str, text: &str) -> (SourceMap, File) {
    let mut sources = SourceMap::new();
    let file = sources.add_file(name, text).unwrap();
    let output = parse_source(file, text);
    assert!(
        output.diagnostics.is_empty(),
        "unexpected parse diagnostics: {:?}",
        output.diagnostics
    );
    (sources, output.file)
}

fn collect_text(name: &str, text: &str) -> CollectResult {
    let (_sources, file) = parse(name, text);
    Definitions::collect(&file)
}

fn assert_clean(name: &str, text: &str) -> CollectResult {
    let result = collect_text(name, text);
    assert!(
        result.diagnostics.is_empty(),
        "unexpected collection diagnostics: {:?}",
        result.diagnostics
    );
    result
}

fn diagnostics_contain(diagnostics: &[Diagnostic], code: TypeCode, needle: &str) -> bool {
    diagnostics.iter().any(|diagnostic| {
        diagnostic.code == DiagnosticCode::Type(code) && diagnostic.message.contains(needle)
    })
}

fn workspace_path(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)
}

// ---------------------------------------------------------------------------
// Collection and resolution
// ---------------------------------------------------------------------------

#[test]
fn forward_references_do_not_depend_on_declaration_order() {
    let result = assert_clean(
        "forward.lang",
        "struct A { b: B; n: i64; }\nstruct B { value: A; flag: bool; }\n",
    );
    let a = result.definitions.type_by_name("A").expect("A");
    let b = result.definitions.type_by_name("B").expect("B");
    let b_field = result.definitions.field_by_name(a.id, "b").expect("A::b");
    let a_field = result
        .definitions
        .field_by_name(b.id, "value")
        .expect("B::value");
    assert_eq!(
        result.types.resolve(b_field.ty),
        &TypeKind::Nominal {
            definition: b.id,
            arguments: Vec::new(),
        }
    );
    assert_eq!(
        result.types.resolve(a_field.ty),
        &TypeKind::Nominal {
            definition: a.id,
            arguments: Vec::new(),
        }
    );
}

#[test]
fn repeated_collection_assigns_identical_ids() {
    let text = "struct Pair<A, B> { left: A; right: B; }\nenum Choice<T> { None, One(T) }\nfn id<T>(value: T) -> T {}\n";
    let first = assert_clean("deterministic.lang", text);
    let second = assert_clean("deterministic.lang", text);

    assert_eq!(
        first.definitions.type_names().collect::<Vec<_>>(),
        second.definitions.type_names().collect::<Vec<_>>()
    );
    for (symbol, id) in first.definitions.type_names() {
        let left = first.definitions.type_def(id).expect("left type");
        let right = second.definitions.type_def(id).expect("right type");
        assert_eq!(left.name, right.name);
        assert_eq!(
            left.generics.iter().map(|g| g.id).collect::<Vec<_>>(),
            right.generics.iter().map(|g| g.id).collect::<Vec<_>>()
        );
        match (&left.kind, &right.kind) {
            (
                TypeDefKind::Struct {
                    fields: left_fields,
                },
                TypeDefKind::Struct {
                    fields: right_fields,
                },
            ) => {
                assert_eq!(
                    left_fields.iter().map(|f| f.id).collect::<Vec<_>>(),
                    right_fields.iter().map(|f| f.id).collect::<Vec<_>>()
                );
            }
            (
                TypeDefKind::Enum {
                    variants: left_variants,
                },
                TypeDefKind::Enum {
                    variants: right_variants,
                },
            ) => {
                assert_eq!(
                    left_variants.iter().map(|v| v.id).collect::<Vec<_>>(),
                    right_variants.iter().map(|v| v.id).collect::<Vec<_>>()
                );
            }
            (TypeDefKind::Builtin(left_builtin), TypeDefKind::Builtin(right_builtin)) => {
                assert_eq!(left_builtin, right_builtin);
            }
            _ => panic!("definition shape changed between collections"),
        }
        let left_values = first
            .definitions
            .values()
            .map(|value| (value.name, value.def_id, value.signature_id))
            .collect::<Vec<_>>();
        let right_values = second
            .definitions
            .values()
            .map(|value| (value.name, value.def_id, value.signature_id))
            .collect::<Vec<_>>();
        assert_eq!(left_values, right_values);
        let _ = symbol;
    }
}

#[test]
fn duplicate_type_and_value_names_are_reported_per_namespace() {
    let result = collect_text(
        "duplicates.lang",
        "struct A { x: i64; }\nstruct A { y: i64; }\nfn f() -> void {}\nfn f() -> void {}\nstruct f { z: i64; }\n",
    );
    assert!(diagnostics_contain(
        &result.diagnostics,
        TypeCode::Mismatch,
        "duplicate type name `A`"
    ));
    assert!(diagnostics_contain(
        &result.diagnostics,
        TypeCode::Mismatch,
        "duplicate value name `f`"
    ));
    // A type and a value may share a spelling in different namespaces.
    assert!(result.definitions.type_by_name("f").is_some());
    assert!(result.definitions.value("f").is_some());
}

#[test]
fn duplicate_fields_and_variants_are_reported() {
    let result = collect_text(
        "duplicate_members.lang",
        "struct S { x: i64; x: bool; }\nenum E { A, A, B(i64, i64) }\n",
    );
    assert!(diagnostics_contain(
        &result.diagnostics,
        TypeCode::Mismatch,
        "duplicate field `x`"
    ));
    assert!(diagnostics_contain(
        &result.diagnostics,
        TypeCode::Mismatch,
        "duplicate variant `A`"
    ));
}

#[test]
fn unknown_types_and_generic_arity_are_structured_errors() {
    let result = collect_text(
        "errors.lang",
        "struct Pair<T, U> { first: T; second: U; }\nstruct Bad { a: Missing; b: Pair<i64>; c: Pair<i64, bool, u8>; }\n",
    );
    assert!(diagnostics_contain(
        &result.diagnostics,
        TypeCode::UnknownName,
        "unknown type `Missing`"
    ));
    assert!(diagnostics_contain(
        &result.diagnostics,
        TypeCode::ArityMismatch,
        "expects 2 generic argument(s), found 1"
    ));
    assert!(diagnostics_contain(
        &result.diagnostics,
        TypeCode::ArityMismatch,
        "expects 2 generic argument(s), found 3"
    ));
}

#[test]
fn a_standalone_slice_annotation_is_reported() {
    let result = collect_text("slice.lang", "struct S { bytes: [u8]; refs: &[u8]; }\n");
    assert!(diagnostics_contain(
        &result.diagnostics,
        TypeCode::Mismatch,
        "slice type must appear behind a reference"
    ));
    assert_eq!(result.diagnostics.len(), 1);
}

#[test]
fn resolves_structs_enums_generics_tuples_arrays_slices_refs_and_functions() {
    let result = assert_clean(
        "shapes.lang",
        concat!(
            "struct Types<T> {\n",
            "  tuple: (i64, bool);\n",
            "  inline: [u8; 4];\n",
            "  exclusive: &mut [i64];\n",
            "  callable: fn(i64, bool) -> i64;\n",
            "  nested: Option<Result<Array<T>, ParseError>>;\n",
            "  empty: ();\n",
            "}\n",
        ),
    );
    let definition = result.definitions.type_by_name("Types").expect("Types");
    let fields = definition.fields().expect("struct");
    assert_eq!(fields.len(), 6);
    assert!(matches!(
        result.types.resolve(fields[0].ty),
        TypeKind::Tuple(elements) if elements.len() == 2
    ));
    assert!(matches!(
        result.types.resolve(fields[1].ty),
        TypeKind::InlineArray { length: 4, .. }
    ));
    assert!(matches!(
        result.types.resolve(fields[2].ty),
        TypeKind::Reference {
            mode: RefMode::Exclusive,
            ..
        }
    ));
    let callable = as_callable(&result.types, fields[3].ty).expect("callable shape");
    assert_eq!(callable.parameter_count(), 2);
    assert!(matches!(
        result.types.resolve(callable.result),
        TypeKind::Integer(IntType::I64)
    ));
    assert_eq!(result.types.resolve(fields[5].ty), &TypeKind::Void);
    assert!(matches!(
        result.types.resolve(fields[4].ty),
        TypeKind::Nominal { .. }
    ));
}

#[test]
fn field_and_variant_lookup_apply_generic_substitution() {
    let result = assert_clean(
        "substitution.lang",
        "struct Pair<A, B> { left: A; right: B; }\nenum Choice<T> { None, One(T), Two(T, i64) }\n",
    );
    let pair = result.definitions.type_by_name("Pair").expect("Pair");
    let choice = result.definitions.type_by_name("Choice").expect("Choice");

    let mut types = result.types;
    let i64_ty = types.i64();
    let bool_ty = types.bool();
    let pair_ty = types.nominal(pair.id, vec![i64_ty, bool_ty]);
    let substitution = TypeSubstitution::from_pairs(
        pair.generics
            .iter()
            .zip([i64_ty, bool_ty])
            .map(|(generic, argument)| (generic.id, argument)),
    );

    let left = field_by_name(&result.definitions, &types, pair_ty, "left").expect("left");
    let right = field_by_name(&result.definitions, &types, pair_ty, "right").expect("right");
    assert_eq!(
        field_type(
            &result.definitions,
            &mut types,
            pair_ty,
            left.id,
            &substitution
        )
        .unwrap(),
        i64_ty
    );
    assert_eq!(
        field_type(
            &result.definitions,
            &mut types,
            pair_ty,
            right.id,
            &substitution
        )
        .unwrap(),
        bool_ty
    );

    let choice_ty = types.nominal(choice.id, vec![i64_ty]);
    let choice_substitution = TypeSubstitution::from_pairs(
        choice
            .generics
            .iter()
            .zip([i64_ty])
            .map(|(generic, argument)| (generic.id, argument)),
    );
    let one = variant_by_name(&result.definitions, &types, choice_ty, "One").expect("One");
    let two = variant_by_name(&result.definitions, &types, choice_ty, "Two").expect("Two");
    assert_eq!(
        variant_payload(
            &result.definitions,
            &mut types,
            choice_ty,
            one.id,
            &choice_substitution
        )
        .unwrap(),
        vec![i64_ty]
    );
    assert_eq!(
        variant_payload(
            &result.definitions,
            &mut types,
            choice_ty,
            two.id,
            &choice_substitution
        )
        .unwrap(),
        vec![i64_ty, i64_ty]
    );

    let info = nominal_info(&result.definitions, &types, pair_ty).expect("nominal info");
    assert_eq!(info.definition.id, pair.id);
    assert_eq!(info.arguments, &[i64_ty, bool_ty]);
}

#[test]
fn option_and_result_are_prelude_enums() {
    let result = assert_clean("prelude_generics.lang", "fn id<T>(value: T) -> T {}\n");
    let option = result.definitions.type_by_name("Option").expect("Option");
    let result_type = result.definitions.type_by_name("Result").expect("Result");
    assert_eq!(option.generics.len(), 1);
    assert_eq!(result_type.generics.len(), 2);
    let variants = option.variants().expect("Option enum");
    let names = variants
        .iter()
        .map(|variant| result.definitions.symbol_name(variant.name).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(names, vec!["Some", "None"]);
    let result_variants = result_type.variants().expect("Result enum");
    let names = result_variants
        .iter()
        .map(|variant| result.definitions.symbol_name(variant.name).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(names, vec!["Ok", "Err"]);
}

// ---------------------------------------------------------------------------
// Properties
// ---------------------------------------------------------------------------

#[test]
fn copyability_matrix_matches_the_language_rules() {
    let result = assert_clean(
        "copy.lang",
        "struct Owned { values: Array<i64>; }\nstruct Plain { n: i64; flag: bool; }\n",
    );
    let definitions = result.definitions;
    let mut types = result.types;
    let prelude = definitions.prelude_type_ids().expect("prelude");
    let i64_ty = types.i64();
    let bool_ty = types.bool();
    let shared = types.reference(RefMode::Shared, i64_ty);
    let exclusive = types.reference(RefMode::Exclusive, i64_ty);
    let copyable_tuple = types.tuple(vec![i64_ty, bool_ty]);
    let array_i64 = types.nominal(prelude.array, vec![i64_ty]);
    let owned_tuple = types.tuple(vec![i64_ty, array_i64]);
    let owned = definitions.type_by_name("Owned").expect("Owned");
    let owned_ty = types.nominal(owned.id, Vec::new());
    let box_i64 = types.nominal(prelude.boxed, vec![i64_ty]);
    let matrix_i64 = types.nominal(prelude.matrix, vec![i64_ty]);
    let row_view_i64 = types.nominal(prelude.row_view, vec![i64_ty]);
    let frame = types.generator_frame(BodyId::from_u32(0), Vec::new());
    let parameter = types.parameter(GenericParamId::from_u32(1000));
    let option_i64 = types.nominal(prelude.option, vec![i64_ty]);
    let option_box = types.nominal(prelude.option, vec![box_i64]);

    let cases = [
        (i64_ty, true),
        (shared, true),
        (exclusive, false),
        (copyable_tuple, true),
        (owned_tuple, false),
        (owned_ty, false),
        (array_i64, false),
        (box_i64, false),
        (matrix_i64, false),
        (row_view_i64, false),
        (frame, false),
        (parameter, false),
        (option_i64, true),
        (option_box, false),
    ];
    for (ty, expected) in cases {
        assert_eq!(
            is_copyable_shape(&definitions, &types, ty),
            expected,
            "copyability for {:?}",
            types.resolve(ty)
        );
    }
    assert!(type_requires_cleanup(&definitions, &types, array_i64));
    assert!(!type_requires_cleanup(&definitions, &types, i64_ty));
    assert!(!type_requires_cleanup(&definitions, &types, shared));
}

#[test]
fn inline_properties_follow_declarations_and_only_stored_generic_arguments() {
    let mut source = String::from("struct Leaf<T> { value: T; }\n");
    let mut child = String::from("Leaf");
    for index in 0..64 {
        source.push_str(&format!("struct Node{index}<T> {{ next: {child}<T>; }}\n"));
        child = format!("Node{index}");
    }
    source.push_str(&format!(
        "struct Root<A,B> {{ item: {child}<A>; unused: [B; 0]; }}\n"
    ));
    source.push_str(
        "fn keep_root(value: Root<i64,i64>) -> Root<i64,i64> { value } fn main() -> void {}",
    );
    some_lang::driver::compile_source("inline_parameter.lang", &source)
        .expect("nested value parameter and implicit copy");
    let result = assert_clean("inline_properties.lang", &source);
    let definitions = result.definitions;
    let mut types = result.types;
    let root = definitions.type_by_name("Root").unwrap().id;
    let i64_ty = types.i64();
    let boxed = types.nominal(definitions.prelude_type_ids().unwrap().boxed, vec![i64_ty]);
    for (stored, unused, trivial) in [(i64_ty, boxed, true), (boxed, i64_ty, false)] {
        let ty = types.nominal(root, vec![stored, unused]);
        assert_eq!(is_copyable_shape(&definitions, &types, ty), trivial);
        assert_eq!(type_requires_cleanup(&definitions, &types, ty), !trivial);
    }
}

#[test]
fn property_queries_return_structured_errors() {
    let result = assert_clean("property_errors.lang", "struct S { x: i64; }\n");
    let definitions = result.definitions;
    let mut types = result.types;
    let i64_ty = types.i64();
    let struct_ty = types.nominal(definitions.type_by_name("S").unwrap().id, Vec::new());
    let foreign_field = FieldId::from_u32(9999);

    assert!(matches!(
        nominal_info(&definitions, &types, i64_ty),
        Err(PropertyError::NotNominal { .. })
    ));
    assert!(matches!(
        field_by_name(&definitions, &types, struct_ty, "missing"),
        Err(PropertyError::UnknownFieldName { .. })
    ));
    assert!(matches!(
        field_type(
            &definitions,
            &mut types,
            struct_ty,
            foreign_field,
            &TypeSubstitution::new()
        ),
        Err(PropertyError::UnknownField { .. })
    ));
    assert!(matches!(
        field_type(
            &definitions,
            &mut types,
            i64_ty,
            foreign_field,
            &TypeSubstitution::new()
        ),
        Err(PropertyError::NotNominal { .. })
    ));
    assert!(matches!(
        variant_by_name(&definitions, &types, struct_ty, "Nope"),
        Err(PropertyError::NotEnum { .. })
    ));
}

#[test]
fn numeric_reference_slice_callable_and_iterator_queries_are_deterministic() {
    let result = assert_clean("queries.lang", "struct S { x: i64; }\n");
    let definitions = result.definitions;
    let mut types = result.types;
    let i64_ty = types.i64();
    let slice_ty = types.slice(i64_ty);
    let shared_slice = types.reference(RefMode::Shared, slice_ty);
    let exclusive_slice = types.reference(RefMode::Exclusive, slice_ty);
    let function = {
        let result_ty = types.i64();
        types.intern_function_shape(Vec::new(), result_ty)
    };
    let prelude = definitions.prelude_type_ids().expect("prelude");
    let array_i64 = types.nominal(prelude.array, vec![i64_ty]);
    let range_i64 = types.nominal(prelude.range, vec![i64_ty]);

    assert_eq!(
        as_numeric(&types, i64_ty),
        Some(NumericCategory::Integer {
            kind: IntType::I64,
            width: 64,
            signed: true,
        })
    );
    assert_eq!(
        as_reference(&types, shared_slice),
        Some((RefMode::Shared, slice_ty))
    );
    assert_eq!(as_slice(&types, exclusive_slice), Some(i64_ty));
    assert!(as_callable(&types, function).is_some());
    assert!(as_generator_frame(&types, function).is_none());
    assert!(is_standalone_slice(&types, slice_ty));
    assert!(matches!(
        well_formed(&definitions, &types, slice_ty),
        Err(PropertyError::StandaloneSlice { .. })
    ));
    assert!(well_formed(&definitions, &types, shared_slice).is_ok());
    assert_eq!(
        iterator_source_item(&definitions, &mut types, array_i64),
        Some((i64_ty, IteratorKind::Owned))
    );
    assert_eq!(
        iterator_source_item(&definitions, &mut types, range_i64),
        Some((i64_ty, IteratorKind::Range))
    );
    let (item, kind) = iterator_source_item(&definitions, &mut types, shared_slice).expect("item");
    assert_eq!(kind, IteratorKind::Shared);
    assert!(matches!(
        types.resolve(item),
        TypeKind::Reference {
            mode: RefMode::Shared,
            ..
        }
    ));
}

// ---------------------------------------------------------------------------
// Prelude
// ---------------------------------------------------------------------------

#[test]
fn prelude_reserved_names_cannot_be_redefined() {
    let result = collect_text(
        "reserved.lang",
        "struct Array<T> { value: T; }\nfn push<T>(array: Array<T>) -> void {}\n",
    );
    assert!(diagnostics_contain(
        &result.diagnostics,
        TypeCode::Mismatch,
        "type name `Array` is reserved by the prelude"
    ));
    assert!(diagnostics_contain(
        &result.diagnostics,
        TypeCode::Mismatch,
        "value name `push` is reserved by the prelude"
    ));
}

#[test]
fn intrinsic_signature_count_and_names_are_frozen() {
    let mut types = TypeInterner::new();
    let prelude = Prelude::new(&mut types);
    let names = prelude
        .intrinsics
        .iter()
        .map(|intrinsic| intrinsic.name)
        .collect::<BTreeSet<_>>();
    let expected = BTreeSet::from([
        "__append_bytes",
        "__mem_replace",
        "__meta_exchange",
        "__strided",
        "__strided_mut",
        "__strided_len",
        "__strided_stride",
        "__strided_select",
        "__strided_select_mut",
        "__strided_slice",
        "__strided_slice_mut",
        "__split_strided",
        "__lanes_mut",
        "__lane_count",
        "__split_lane",
        "abort",
        "append_rows",
        "array",
        "bit_cast",
        "boxed",
        "clear",
        "column_count",
        "element_mut",
        "ffi_is_null",
        "len",
        "matrix_from_values",
        "matrix_rows",
        "model_unknown",
        "parse_i64",
        "push",
        "recombine_rows",
        "recombine_slices",
        "atomic",
        "atomic_load",
        "atomic_store",
        "atomic_exchange",
        "atomic_compare_exchange",
        "atomic_fetch_add",
        "atomic_fetch_sub",
        "spawn",
        "task_group",
        "spawn_in",
        "join_group",
        "join",
        "request_cancel",
        "cancel_requested",
        "shared",
        "retain",
        "try_claim",
        "claim_mut",
        "publish",
        "release",
        "remove",
        "row_count",
        "split_at",
        "split_rows",
        "take_row",
        "try_row_layout",
        "unbox",
    ]);
    assert_eq!(names, expected);
    assert_eq!(prelude.intrinsics.len(), expected.len());

    let remove = prelude.intrinsic_by_name("remove").expect("remove");
    assert_eq!(remove.params.len(), 2);
    assert_eq!(remove.result, types.parameter(remove.generics[0].id));
    let clear = prelude.intrinsic_by_name("clear").expect("clear");
    assert_eq!(clear.result, types.void());
    let append = prelude.intrinsic_by_name("__append_bytes").unwrap();
    let byte = types.u8();
    let array = types.nominal(prelude.type_ids.array, vec![byte]);
    let slice = types.slice(byte);
    assert_eq!(append.params.len(), 2);
    assert_eq!(
        append.params[0].ty,
        types.reference(RefMode::Exclusive, array)
    );
    assert_eq!(append.params[1].ty, types.reference(RefMode::Shared, slice));
    assert_eq!(append.result, types.void());
    let parse = prelude.intrinsic_by_name("parse_i64").expect("parse_i64");
    assert_eq!(parse.params.len(), 1);
    assert!(matches!(
        types.resolve(parse.result),
        TypeKind::Nominal { .. }
    ));
    let split_at = prelude.intrinsic_by_name("split_at").expect("split_at");
    assert_eq!(split_at.params.len(), 2);
    assert!(matches!(
        types.resolve(split_at.result),
        TypeKind::Tuple(elements) if elements.len() == 2
    ));
    let recombine = prelude
        .intrinsic_by_name("recombine_slices")
        .expect("recombine_slices");
    assert_eq!(recombine.params.len(), 2);
    assert_eq!(recombine.generics.len(), 1);
    assert!(matches!(
        types.resolve(recombine.result),
        TypeKind::Nominal { arguments, .. }
            if arguments.len() == 2
                && matches!(types.resolve(arguments[1]), TypeKind::Tuple(elements) if elements.len() == 2)
    ));

    let collected = assert_clean("intrinsics.lang", "fn main() -> void {}\n");
    assert_eq!(collected.definitions.intrinsics().len(), expected.len());
}

// ---------------------------------------------------------------------------
// Row pipeline example
// ---------------------------------------------------------------------------

#[test]
fn row_pipeline_declarations_collect_and_resolve_cleanly() {
    let path = workspace_path("examples/row_pipeline.lang");
    let text = fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
    let result = collect_text("row_pipeline.lang", &text);
    assert!(
        result.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        result.diagnostics
    );

    for name in [
        "RowGroup",
        "ConfigError",
        "Plan",
        "Settings",
        "GroupStats",
        "Audit",
        "Report",
    ] {
        assert!(
            result.definitions.type_by_name(name).is_some(),
            "missing type {name}"
        );
    }
    for name in [
        "expect",
        "counter",
        "make_input",
        "try_update",
        "set_bias",
        "configure",
        "partition_rows",
        "prefer_stride",
        "swap_values",
        "cells_mut",
        "zip",
        "transform_rows",
        "transform_groups",
        "sum_rows",
        "expect_contents",
        "run_pipeline",
        "main",
    ] {
        assert!(
            result.definitions.value(name).is_some(),
            "missing value {name}"
        );
    }

    let plan = result.definitions.type_by_name("Plan").expect("Plan");
    let gains = result
        .definitions
        .field_by_name(plan.id, "gains")
        .expect("Plan::gains");
    assert!(matches!(
        result.types.resolve(gains.ty),
        TypeKind::Nominal { .. }
    ));

    let counter = result.definitions.value("counter").expect("counter");
    assert_eq!(counter.kind, ValueKind::Generator);
    let yielded = counter.yielded.expect("counter yielded");
    assert!(matches!(
        result.types.resolve(yielded),
        TypeKind::Reference {
            mode: RefMode::Exclusive,
            ..
        }
    ));

    let cells_mut = result.definitions.value("cells_mut").expect("cells_mut");
    assert_eq!(cells_mut.generics.len(), 1);
    assert_eq!(cells_mut.kind, ValueKind::Generator);
    assert!(matches!(
        result
            .types
            .resolve(cells_mut.yielded.expect("cells_mut yielded")),
        TypeKind::Reference {
            mode: RefMode::Exclusive,
            ..
        }
    ));

    let zip = result.definitions.value("zip").expect("zip");
    assert_eq!(zip.generics.len(), 4);
    assert_eq!(zip.kind, ValueKind::Generator);
    assert!(matches!(
        result.types.resolve(zip.yielded.expect("zip yielded")),
        TypeKind::Tuple(elements) if elements.len() == 2
    ));

    let partition = result
        .definitions
        .value("partition_rows")
        .expect("partition_rows");
    assert_eq!(partition.generics.len(), 1);
    assert_eq!(partition.params.len(), 2);
    assert!(matches!(
        result.types.resolve(partition.result),
        TypeKind::Tuple(elements) if elements.len() == 2
    ));

    let run_pipeline = result
        .definitions
        .value("run_pipeline")
        .expect("run_pipeline");
    assert_eq!(run_pipeline.kind, ValueKind::Function);
    let info = nominal_info(&result.definitions, &result.types, run_pipeline.result)
        .expect("Result nominal");
    assert_eq!(
        result.definitions.symbol_name(info.definition.name),
        Some("Result")
    );
    assert_eq!(info.arguments.len(), 2);
}

#[test]
fn row_pipeline_generic_arity_is_recorded() {
    let path = workspace_path("examples/row_pipeline.lang");
    let text = fs::read_to_string(&path).expect("row_pipeline.lang");
    let result = assert_clean("row_pipeline.lang", &text);
    let expected = [
        ("try_update", 2),
        ("partition_rows", 1),
        ("prefer_stride", 1),
        ("swap_values", 1),
        ("cells_mut", 1),
        ("zip", 4),
        ("transform_rows", 0),
        ("transform_groups", 0),
        ("sum_rows", 0),
        ("expect_contents", 0),
    ];
    for (name, arity) in expected {
        let value = result
            .definitions
            .value(name)
            .unwrap_or_else(|| panic!("{name}"));
        assert_eq!(value.generics.len(), arity, "generic arity for {name}");
    }
    let _ = resolve_ast_type
        as fn(
            &mut TypeInterner,
            &Definitions,
            &GenericScope,
            &some_lang::frontend::ast::Type,
        ) -> Result<TypeId, Vec<Diagnostic>>;
}
