use some_lang::frontend::parse_source;
use some_lang::ids::{BodyId, FileId, GenericParamId, Span};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::infer::{
    ArgumentConvention, ExpectedSource, IncompleteReason, InferenceError, InferenceLimits,
    InferenceResult, IteratorKind, LiteralInfo, RequestKey, ResolvedRequest, TypeInference,
    TypeTerm,
};
use some_lang::types::{RefMode, TypeInterner, TypeKind};

struct Fixture {
    definitions: Definitions,
    types: TypeInterner,
}

fn source() -> &'static str {
    "struct Pair<A, B> { left: A; right: B; }\n\
     struct Other { other: i64; }\n\
     struct Holder { values: Array<i64>; }\n"
}

fn fixture(text: &str) -> Fixture {
    let mut sources = SourceMap::new();
    let file = sources.add_file("test.lang", text).unwrap();
    let output = parse_source(file, text);
    assert!(
        output.diagnostics.is_empty(),
        "unexpected parse diagnostics: {:?}",
        output.diagnostics
    );
    let collected = Definitions::collect(&output.file);
    assert!(
        collected.diagnostics.is_empty(),
        "unexpected collection diagnostics: {:?}",
        collected.diagnostics
    );
    Fixture {
        definitions: collected.definitions,
        types: collected.types,
    }
}

fn span() -> Span {
    Span::new(FileId::from_u32(0), 0, 1)
}

#[test]
fn field_projection_substitutes_generic_arguments() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let pair = definitions.type_by_name("Pair").expect("Pair").id;
    let i64_id = types.i64();
    let bool_id = types.bool();
    let left = definitions.field_by_name(pair, "left").expect("left").id;
    let right = definitions.field_by_name(pair, "right").expect("right").id;

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let a = infer.fresh_var(span(), "A");
    let b = infer.fresh_var(span(), "B");
    let left_result = infer.fresh_var(span(), "left result");
    let right_result = infer.fresh_var(span(), "right result");
    let base = TypeTerm::Nominal {
        definition: pair,
        arguments: vec![TypeTerm::Var(a), TypeTerm::Var(b)],
    };
    infer.field_projection(base.clone(), left, TypeTerm::Var(left_result), span());
    infer.field_projection(base, right, TypeTerm::Var(right_result), span());
    infer.equalize(
        TypeTerm::Var(a),
        TypeTerm::Resolved(i64_id),
        span(),
        ExpectedSource::Annotation,
    );
    infer.equalize(
        TypeTerm::Var(b),
        TypeTerm::Resolved(bool_id),
        span(),
        ExpectedSource::Annotation,
    );
    let result = infer.solve(&mut types);
    assert!(result.is_ok(), "{:?}", result.errors);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(left_result), &mut types)
            .unwrap(),
        i64_id
    );
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(right_result), &mut types)
            .unwrap(),
        bool_id
    );
}

#[test]
fn field_by_name_uses_hint_and_tuple_fields_use_their_index() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let other = definitions.type_by_name("Other").expect("Other").id;
    let other_name = definitions.symbol_id("other").expect("other symbol");
    let i64_id = types.i64();
    let bool_id = types.bool();

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let base = infer.fresh_var(span(), "base");
    let result = infer.fresh_var(span(), "field result");
    infer.field_by_name(
        TypeTerm::Var(base),
        Some(other),
        other_name,
        TypeTerm::Var(result),
        span(),
    );
    let tuple_result = infer.fresh_var(span(), "tuple result");
    infer.tuple_field(
        TypeTerm::Tuple(vec![
            TypeTerm::Resolved(i64_id),
            TypeTerm::Resolved(bool_id),
        ]),
        1,
        TypeTerm::Var(tuple_result),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    let base_ty = infer.materialize(&TypeTerm::Var(base), &mut types).unwrap();
    assert!(matches!(
        types.get(base_ty),
        Some(TypeKind::Nominal { definition, .. }) if *definition == other
    ));
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(result), &mut types)
            .unwrap(),
        i64_id
    );
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(tuple_result), &mut types)
            .unwrap(),
        bool_id
    );
}

#[test]
fn wrong_field_and_non_nominal_projection_are_errors() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let pair = definitions.type_by_name("Pair").expect("Pair").id;
    let other = definitions.type_by_name("Other").expect("Other").id;
    let other_field = definitions.field_by_name(other, "other").expect("other").id;
    let i64_id = types.i64();
    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let result = infer.fresh_var(span(), "result");
    infer.field_projection(
        TypeTerm::Nominal {
            definition: pair,
            arguments: vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(i64_id)],
        },
        other_field,
        TypeTerm::Var(result),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::UnknownField { .. }]
    ));

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let result = infer.fresh_var(span(), "result");
    let left = definitions.field_by_name(pair, "left").expect("left").id;
    infer.field_projection(
        TypeTerm::Resolved(i64_id),
        left,
        TypeTerm::Var(result),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::NotProjectable { .. }]
    ));
}

#[test]
fn variant_payloads_are_substituted_through_nested_generics() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let ids = definitions.prelude_type_ids().expect("prelude ids").clone();
    let i64_id = types.i64();
    let bool_id = types.bool();
    let result_ty = types.nominal(ids.result, vec![i64_id, bool_id]);
    let option_ty = types.nominal(ids.option, vec![result_ty]);

    let some = definitions
        .variant_by_name(ids.option, "Some")
        .expect("Some")
        .id;
    let ok = definitions
        .variant_by_name(ids.result, "Ok")
        .expect("Ok")
        .id;
    let err = definitions
        .variant_by_name(ids.result, "Err")
        .expect("Err")
        .id;

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let some_result = infer.fresh_var(span(), "Some payload");
    infer.variant_field(
        TypeTerm::from_type(option_ty, &types),
        some,
        0,
        TypeTerm::Var(some_result),
        span(),
    );
    let ok_result = infer.fresh_var(span(), "Ok payload");
    infer.variant_field(
        TypeTerm::Resolved(result_ty),
        ok,
        0,
        TypeTerm::Var(ok_result),
        span(),
    );
    let err_result = infer.fresh_var(span(), "Err payload");
    infer.variant_field(
        TypeTerm::Resolved(result_ty),
        err,
        0,
        TypeTerm::Var(err_result),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(some_result), &mut types)
            .unwrap(),
        result_ty
    );
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(ok_result), &mut types)
            .unwrap(),
        i64_id
    );
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(err_result), &mut types)
            .unwrap(),
        bool_id
    );
}

#[test]
fn array_literals_default_to_owned_arrays_and_respect_inline_context() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let array_def = definitions.prelude_type_ids().expect("prelude").array;
    let i64_id = types.i64();

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let element = infer.fresh_var(span(), "element");
    infer.literal(
        LiteralInfo::integer(1, false, 10, span()),
        TypeTerm::Var(element),
        span(),
    );
    let array = infer.array_literal(TypeTerm::Var(element), 3, span());
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    let expected = types.nominal(array_def, vec![i64_id]);
    assert_eq!(infer.materialize(&array, &mut types).unwrap(), expected);

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let element = infer.fresh_var(span(), "element");
    infer.literal(
        LiteralInfo::integer(2, false, 10, span()),
        TypeTerm::Var(element),
        span(),
    );
    let array = infer.array_literal(TypeTerm::Var(element), 3, span());
    infer.equalize(
        array.clone(),
        TypeTerm::InlineArray {
            element: Box::new(TypeTerm::Resolved(i64_id)),
            length: 3,
        },
        span(),
        ExpectedSource::Annotation,
    );
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    let inline = types.inline_array(i64_id, 3);
    assert_eq!(infer.materialize(&array, &mut types).unwrap(), inline);
}

#[test]
fn array_literal_length_and_missing_context_are_errors() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let i64_id = types.i64();

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let element = infer.fresh_var(span(), "element");
    infer.literal(
        LiteralInfo::integer(1, false, 10, span()),
        TypeTerm::Var(element),
        span(),
    );
    let array = infer.array_literal(TypeTerm::Var(element), 2, span());
    infer.equalize(
        array,
        TypeTerm::InlineArray {
            element: Box::new(TypeTerm::Resolved(i64_id)),
            length: 3,
        },
        span(),
        ExpectedSource::Annotation,
    );
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::ArrayLengthMismatch { .. }]
    ));

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let element = infer.fresh_var(span(), "element");
    let array = infer.array_literal(TypeTerm::Var(element), 0, span());
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::MissingTypeInfo { span: error_span, .. }] if *error_span == span()
    ));
    assert!(infer.materialize(&array, &mut types).is_err());
}

#[test]
fn index_places_cover_arrays_inline_arrays_and_slices_and_reject_boxes() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let ids = definitions.prelude_type_ids().expect("prelude").clone();
    let i64_id = types.i64();
    let index_id = types.i64();
    let array_i64 = types.nominal(ids.array, vec![i64_id]);
    let box_i64 = types.nominal(ids.boxed, vec![i64_id]);
    let inline = types.inline_array(i64_id, 3);
    let slice = types.slice(i64_id);
    let shared_slice = types.reference(RefMode::Shared, slice);

    let containers = vec![
        TypeTerm::from_type(array_i64, &types),
        TypeTerm::from_type(inline, &types),
        TypeTerm::from_type(shared_slice, &types),
    ];
    for container in containers {
        let mut infer = TypeInference::new(&definitions, &types, &[]);
        let result = infer.index_place(container, TypeTerm::Resolved(index_id), span());
        let solved = infer.solve(&mut types);
        assert!(solved.is_ok(), "{:?}", solved.errors);
        assert_eq!(infer.materialize(&result, &mut types).unwrap(), i64_id);
    }

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let boxed = infer.index_place(
        TypeTerm::from_type(box_i64, &types),
        TypeTerm::Resolved(index_id),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(!solved.is_ok());
    assert!(infer.materialize(&boxed, &mut types).is_err());

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let result = infer.index_place(
        TypeTerm::from_type(array_i64, &types),
        TypeTerm::Resolved(types.bool()),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(!solved.is_ok());
    assert!(infer.materialize(&result, &mut types).is_err());
}

#[test]
fn calls_unify_function_parameters_and_results() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let i64_id = types.i64();
    let bool_id = types.bool();
    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let argument = infer.fresh_var(span(), "argument");
    let result = infer.fresh_var(span(), "result");
    infer.call(
        TypeTerm::Function {
            parameters: vec![TypeTerm::Resolved(i64_id)],
            vacancies: vec![false],
            result: Box::new(TypeTerm::Resolved(bool_id)),
        },
        vec![TypeTerm::Var(argument)],
        TypeTerm::Var(result),
        vec![ArgumentConvention::Value],
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(argument), &mut types)
            .unwrap(),
        i64_id
    );
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(result), &mut types)
            .unwrap(),
        bool_id
    );

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    infer.call(
        TypeTerm::Function {
            parameters: vec![TypeTerm::Resolved(i64_id)],
            vacancies: vec![false],
            result: Box::new(TypeTerm::Resolved(bool_id)),
        },
        vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(i64_id)],
        TypeTerm::Resolved(bool_id),
        vec![ArgumentConvention::Value, ArgumentConvention::Value],
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::CallArityMismatch { .. }]
    ));
}

#[test]
fn expected_callable_types_flow_into_closure_parameters() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let i64_id = types.i64();
    let bool_id = types.bool();
    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let first_body = BodyId::from_u32(10);
    let second_body = BodyId::from_u32(11);
    let first_parameter = infer.fresh_var(span(), "first frame");
    let second_parameter = infer.fresh_var(span(), "second frame");
    let expected = TypeTerm::Function {
        parameters: vec![TypeTerm::Resolved(i64_id)],
        vacancies: vec![false],
        result: Box::new(TypeTerm::Resolved(bool_id)),
    };
    infer.closure_expected(
        TypeTerm::Closure {
            body: first_body,
            arguments: vec![TypeTerm::Var(first_parameter)],
            vacancies: vec![false],
        },
        expected.clone(),
    );
    infer.closure_expected(
        TypeTerm::Closure {
            body: second_body,
            arguments: vec![TypeTerm::Var(second_parameter)],
            vacancies: vec![false],
        },
        expected,
    );
    let call_result = infer.fresh_var(span(), "call result");
    infer.call(
        TypeTerm::Closure {
            body: first_body,
            arguments: vec![TypeTerm::Var(first_parameter)],
            vacancies: vec![false],
        },
        vec![TypeTerm::Resolved(i64_id)],
        TypeTerm::Var(call_result),
        vec![ArgumentConvention::Value],
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(first_parameter), &mut types)
            .unwrap(),
        i64_id
    );
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(second_parameter), &mut types)
            .unwrap(),
        i64_id
    );
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(call_result), &mut types)
            .unwrap(),
        bool_id
    );
}

#[test]
fn closure_parameter_without_annotation_or_expected_type_is_missing_info() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let parameter = infer.fresh_var(span(), "unannotated parameter");
    let expected = infer.fresh_var(span(), "unknown expected");
    infer.closure_expected(
        TypeTerm::Closure {
            body: BodyId::from_u32(12),
            arguments: vec![TypeTerm::Var(parameter)],
            vacancies: vec![false],
        },
        TypeTerm::Var(expected),
    );
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::MissingTypeInfo { span: error_span, .. }] if *error_span == span()
    ));
}

#[test]
fn generator_constructors_record_the_frame_and_yielded_type() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let i64_id = types.i64();
    let body = BodyId::from_u32(42);
    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let frame = infer.fresh_var(span(), "generator frame");
    infer.generator_constructor(
        body,
        Vec::new(),
        TypeTerm::Resolved(i64_id),
        TypeTerm::Var(frame),
    );
    let item = infer.fresh_var(span(), "yielded item");
    let kind = infer.iterator(TypeTerm::Var(frame), TypeTerm::Var(item), span());
    assert_eq!(kind, IteratorKind::Exclusive);
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    let expected_frame = types.generator_frame(body, Vec::new());
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(frame), &mut types)
            .unwrap(),
        expected_frame
    );
    assert_eq!(
        infer.materialize(&TypeTerm::Var(item), &mut types).unwrap(),
        i64_id
    );
}

#[test]
fn iterator_classifies_ranges_slices_arrays_and_generators() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let ids = definitions.prelude_type_ids().expect("prelude").clone();
    let i64_id = types.i64();
    let array_i64 = types.nominal(ids.array, vec![i64_id]);

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let range_item = infer.fresh_var(span(), "range item");
    let kind = infer.iterator(
        TypeTerm::Nominal {
            definition: ids.range,
            arguments: vec![TypeTerm::Resolved(i64_id)],
        },
        TypeTerm::Var(range_item),
        span(),
    );
    assert_eq!(kind, IteratorKind::Range);
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(range_item), &mut types)
            .unwrap(),
        i64_id
    );

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let shared_item = infer.fresh_var(span(), "shared item");
    let kind = infer.iterator(
        TypeTerm::Reference {
            mode: RefMode::Shared,
            target: Box::new(TypeTerm::Slice {
                element: Box::new(TypeTerm::Resolved(i64_id)),
            }),
        },
        TypeTerm::Var(shared_item),
        span(),
    );
    assert_eq!(kind, IteratorKind::Shared);
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    let expected_shared = types.reference(RefMode::Shared, i64_id);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(shared_item), &mut types)
            .unwrap(),
        expected_shared
    );

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let exclusive_item = infer.fresh_var(span(), "exclusive item");
    let kind = infer.iterator(
        TypeTerm::Reference {
            mode: RefMode::Exclusive,
            target: Box::new(TypeTerm::Slice {
                element: Box::new(TypeTerm::Resolved(i64_id)),
            }),
        },
        TypeTerm::Var(exclusive_item),
        span(),
    );
    assert_eq!(kind, IteratorKind::Exclusive);
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    let expected_exclusive = types.reference(RefMode::Exclusive, i64_id);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(exclusive_item), &mut types)
            .unwrap(),
        expected_exclusive
    );

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let owned_item = infer.fresh_var(span(), "owned item");
    let kind = infer.iterator(
        TypeTerm::from_type(array_i64, &types),
        TypeTerm::Var(owned_item),
        span(),
    );
    assert_eq!(kind, IteratorKind::Owned);
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(owned_item), &mut types)
            .unwrap(),
        i64_id
    );

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let item = infer.fresh_var(span(), "invalid item");
    infer.iterator(
        TypeTerm::Resolved(types.bool()),
        TypeTerm::Var(item),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::IteratorSourceInvalid { .. }]
    ));
}

#[test]
fn branch_results_ignore_never_and_join_common_types() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let i64_id = types.i64();
    let bool_id = types.bool();
    let never_id = types.never();

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let expected = infer.fresh_var(span(), "branch result");
    infer.branch_result(
        vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(never_id)],
        TypeTerm::Var(expected),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(expected), &mut types)
            .unwrap(),
        i64_id
    );
    assert!(solved.branch_types.values().any(|ty| *ty == i64_id));

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let branch_result = infer.fresh_var(span(), "branch result");
    infer.branch_result(
        vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(bool_id)],
        TypeTerm::Var(branch_result),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::Mismatch { .. }]
    ));
}

#[test]
fn if_without_else_requires_void_and_returns_are_checked() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let ids = definitions.prelude_type_ids().expect("prelude").clone();
    let i64_id = types.i64();
    let bool_id = types.bool();
    let void_id = types.void();
    let result_ty = types.nominal(ids.result, vec![i64_id, bool_id]);

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let expected = infer.fresh_var(span(), "if result");
    infer.if_without_else(TypeTerm::Resolved(void_id), TypeTerm::Var(expected), span());
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(expected), &mut types)
            .unwrap(),
        void_id
    );

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let if_result = infer.fresh_var(span(), "if result");
    infer.if_without_else(TypeTerm::Resolved(i64_id), TypeTerm::Var(if_result), span());
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::Mismatch { .. }]
    ));

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    infer.return_value(
        TypeTerm::Resolved(result_ty),
        TypeTerm::Resolved(result_ty),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    infer.return_value(
        TypeTerm::Resolved(i64_id),
        TypeTerm::Resolved(result_ty),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::Mismatch { .. }]
    ));

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    infer.return_bare(TypeTerm::Resolved(i64_id), span());
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::Mismatch { .. }]
    ));
}

#[test]
fn deferred_copy_decisions_follow_properties_is_copyable_shape() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let array_def = definitions.prelude_type_ids().expect("prelude").array;
    let holder = definitions.type_by_name("Holder").expect("Holder").id;
    let i64_id = types.i64();
    let bool_id = types.bool();
    let array_i64 = types.nominal(array_def, vec![i64_id]);
    let holder_ty = types.nominal(holder, Vec::new());

    let cases = vec![
        (TypeTerm::Resolved(i64_id), true, false),
        (
            TypeTerm::Tuple(vec![
                TypeTerm::Resolved(i64_id),
                TypeTerm::Resolved(bool_id),
            ]),
            true,
            false,
        ),
        (TypeTerm::from_type(array_i64, &types), false, true),
        (TypeTerm::from_type(holder_ty, &types), false, true),
        (
            TypeTerm::Parameter(GenericParamId::from_u32(77)),
            false,
            true,
        ),
    ];
    for (term, expected_copyable, expect_error) in cases {
        let mut infer = TypeInference::new(&definitions, &types, &[]);
        let key = infer.defer_copy_shape(term, span());
        let solved = infer.solve(&mut types);
        assert_eq!(solved.copy_decisions.get(&key), Some(&expected_copyable));
        if expect_error {
            assert!(matches!(
                solved.errors.as_slice(),
                [InferenceError::CopyNotAllowed { .. }]
            ));
        } else {
            assert!(solved.is_ok(), "{:?}", solved.errors);
        }
    }
}

#[test]
fn requests_resolve_after_base_and_element_types_are_known() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let ids = definitions.prelude_type_ids().expect("prelude").clone();
    let pair = definitions.type_by_name("Pair").expect("Pair").id;
    let left = definitions.field_by_name(pair, "left").expect("left").id;
    let left_name = definitions.symbol_id("left").expect("left symbol");
    let i64_id = types.i64();
    let bool_id = types.bool();
    let array_def = ids.array;
    let pair_ty = types.nominal(pair, vec![i64_id, bool_id]);

    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let base = infer.fresh_var(span(), "base");
    let field_result = infer.fresh_var(span(), "field result");
    let field_key = infer.request_select_field(
        RequestKey::new(5),
        TypeTerm::Var(base),
        left_name,
        TypeTerm::Var(field_result),
        span(),
    );
    infer.equalize(
        TypeTerm::Var(base),
        TypeTerm::from_type(pair_ty, &types),
        span(),
        ExpectedSource::Annotation,
    );

    let iterate_item = infer.fresh_var(span(), "iterate item");
    let kind_var = infer.fresh_var(span(), "iterate kind");
    let iterate_key = infer.request_iterate(
        RequestKey::new(6),
        TypeTerm::Nominal {
            definition: ids.range,
            arguments: vec![TypeTerm::Resolved(i64_id)],
        },
        TypeTerm::Var(iterate_item),
        TypeTerm::Var(kind_var),
        span(),
    );

    let array_result = infer.fresh_var(span(), "array result");
    let array_key = infer.request_array_literal(
        RequestKey::new(7),
        TypeTerm::Resolved(i64_id),
        2,
        TypeTerm::Var(array_result),
        span(),
    );

    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);

    match solved.resolved_requests.get(&field_key) {
        Some(ResolvedRequest::SelectField {
            base,
            field,
            result,
            ..
        }) => {
            assert_eq!(*base, pair_ty);
            assert_eq!(*field, left);
            assert_eq!(*result, i64_id);
        }
        other => panic!("unexpected SelectField request: {other:?}"),
    }
    match solved.resolved_requests.get(&iterate_key) {
        Some(ResolvedRequest::Iterate { item, kind, .. }) => {
            assert_eq!(*item, i64_id);
            assert_eq!(*kind, IteratorKind::Range);
        }
        other => panic!("unexpected Iterate request: {other:?}"),
    }
    match solved.resolved_requests.get(&array_key) {
        Some(ResolvedRequest::ArrayLiteral {
            element,
            length,
            result,
            ..
        }) => {
            assert_eq!(*element, i64_id);
            assert_eq!(*length, 2);
            assert_eq!(*result, types.nominal(array_def, vec![i64_id]));
        }
        other => panic!("unexpected ArrayLiteral request: {other:?}"),
    }
}

#[test]
fn unresolved_requests_report_missing_type_info_with_the_request_span() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let left_name = definitions.symbol_id("left").expect("left symbol");
    let mut infer = TypeInference::new(&definitions, &types, &[]);
    let base = infer.fresh_var(span(), "base");
    let result = infer.fresh_var(span(), "result");
    infer.request_select_field(
        RequestKey::new(9),
        TypeTerm::Var(base),
        left_name,
        TypeTerm::Var(result),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::MissingTypeInfo { span: error_span, .. }] if *error_span == span()
    ));
}

#[test]
fn request_and_branch_resolution_is_deterministic() {
    fn run() -> InferenceResult {
        let Fixture {
            definitions,
            mut types,
        } = fixture(source());
        let i64_id = types.i64();
        let pair = definitions.type_by_name("Pair").expect("Pair").id;
        let left_name = definitions.symbol_id("left").expect("left symbol");
        let pair_ty = types.nominal(pair, vec![i64_id, i64_id]);

        let mut infer = TypeInference::new(&definitions, &types, &[]);
        let base = infer.fresh_var(span(), "base");
        let field_result = infer.fresh_var(span(), "field result");
        infer.request_select_field(
            RequestKey::new(1),
            TypeTerm::Var(base),
            left_name,
            TypeTerm::Var(field_result),
            span(),
        );
        infer.equalize(
            TypeTerm::Var(base),
            TypeTerm::from_type(pair_ty, &types),
            span(),
            ExpectedSource::Annotation,
        );
        let branch = infer.fresh_var(span(), "branch");
        infer.branch_result(
            vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(i64_id)],
            TypeTerm::Var(branch),
            span(),
        );
        infer.defer_copy_shape(TypeTerm::Resolved(i64_id), span());
        infer.solve(&mut types)
    }

    let first = run();
    let second = run();
    assert_eq!(first.errors, second.errors);
    assert_eq!(first.diagnostics, second.diagnostics);
    assert_eq!(first.resolved_requests, second.resolved_requests);
    assert_eq!(first.copy_decisions, second.copy_decisions);
    assert_eq!(first.branch_types, second.branch_types);
}

#[test]
fn request_resolution_exhaustion_is_incomplete() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let left_name = definitions.symbol_id("left").expect("left symbol");
    let mut infer =
        TypeInference::new(&definitions, &types, &[]).with_limits(InferenceLimits::new(1, 100));
    let first_base = infer.fresh_var(span(), "first base");
    let first_result = infer.fresh_var(span(), "first result");
    infer.request_select_field(
        RequestKey::new(10),
        TypeTerm::Var(first_base),
        left_name,
        TypeTerm::Var(first_result),
        span(),
    );
    let second_base = infer.fresh_var(span(), "second base");
    let second_result = infer.fresh_var(span(), "second result");
    infer.request_select_field(
        RequestKey::new(11),
        TypeTerm::Var(second_base),
        left_name,
        TypeTerm::Var(second_result),
        span(),
    );
    let solved = infer.solve(&mut types);
    assert!(!solved.is_ok());
    assert_eq!(
        solved.incomplete.as_ref().map(|limit| limit.reason),
        Some(IncompleteReason::ConstraintLimit)
    );
}

#[test]
fn iterator_accepts_preinterned_type_ids() {
    let Fixture {
        definitions,
        mut types,
    } = fixture(source());
    let ids = definitions.prelude_type_ids().expect("prelude").clone();
    let i64_id = types.i64();
    let array_i64 = types.nominal(ids.array, vec![i64_id]);
    let range_i64 = types.nominal(ids.range, vec![i64_id]);
    let slice_i64 = types.slice(i64_id);
    let shared_slice = types.reference(RefMode::Shared, slice_i64);
    let exclusive_slice = types.reference(RefMode::Exclusive, slice_i64);

    let cases = vec![
        (range_i64, IteratorKind::Range, i64_id),
        (
            shared_slice,
            IteratorKind::Shared,
            types.reference(RefMode::Shared, i64_id),
        ),
        (
            exclusive_slice,
            IteratorKind::Exclusive,
            types.reference(RefMode::Exclusive, i64_id),
        ),
        (array_i64, IteratorKind::Owned, i64_id),
    ];
    for (source, expected_kind, expected_item) in cases {
        let mut infer = TypeInference::new(&definitions, &types, &[]);
        let item = infer.fresh_var(span(), "item");
        let kind = infer.iterator(TypeTerm::Resolved(source), TypeTerm::Var(item), span());
        assert_eq!(kind, expected_kind);
        let solved = infer.solve(&mut types);
        assert!(solved.is_ok(), "{:?}", solved.errors);
        assert_eq!(
            infer.materialize(&TypeTerm::Var(item), &mut types).unwrap(),
            expected_item
        );
    }
}
