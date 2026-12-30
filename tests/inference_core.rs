use some_lang::diagnostic::{DiagnosticCode, TypeCode};
use some_lang::frontend::parse_source;
use some_lang::ids::{FileId, GenericParamId, Span};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::infer::{
    ExpectedSource, IncompleteReason, InferenceError, InferenceLimits, InferenceResult,
    LiteralInfo, NumericType, TypeInference, TypeTerm,
};
use some_lang::types::{FloatType, IntType, RefMode, TypeInterner, TypeKind};

struct Fixture {
    definitions: Definitions,
    types: TypeInterner,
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

enum Expected {
    Int(IntType),
    Float(FloatType),
    Bool,
}

fn literal_against(expected: Expected, literal: LiteralInfo) -> Result<(), InferenceError> {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let expected_id = match expected {
        Expected::Int(kind) => types.integer(kind),
        Expected::Float(kind) => types.float(kind),
        Expected::Bool => types.bool(),
    };
    let mut infer = TypeInference::new(&definitions, &types);
    let variable = infer.fresh_var(span(), "literal");
    infer.equalize(
        TypeTerm::Var(variable),
        TypeTerm::Resolved(expected_id),
        span(),
        ExpectedSource::Annotation,
    );
    infer.literal(literal, TypeTerm::Var(variable), span());
    let result = infer.solve(&mut types);
    let substitution = result.into_result()?;
    assert_eq!(substitution.get(&variable), Some(&expected_id));
    Ok(())
}

fn check_integer_literal(
    kind: IntType,
    negative: bool,
    magnitude: u128,
) -> Result<(), InferenceError> {
    literal_against(
        Expected::Int(kind),
        LiteralInfo::signed_integer(negative, magnitude, span()),
    )
}

fn float_literal(decimal: &str) -> LiteralInfo {
    LiteralInfo::float(decimal.parse().unwrap(), span())
}

fn check_float_literal(kind: FloatType, decimal: &str) -> Result<(), InferenceError> {
    literal_against(Expected::Float(kind), float_literal(decimal))
}

enum NumericCase {
    Int(IntType),
    Float(FloatType),
    Bool,
    Struct,
    Parameter,
}

fn check_numeric(case: NumericCase, integer_only: bool) -> Result<(), InferenceError> {
    let Fixture {
        definitions,
        mut types,
    } = fixture("struct Sample { value: i64; }");
    let rigid = GenericParamId::from_u32(9);
    let term = match case {
        NumericCase::Int(kind) => TypeTerm::Resolved(types.integer(kind)),
        NumericCase::Float(kind) => TypeTerm::Resolved(types.float(kind)),
        NumericCase::Bool => TypeTerm::Resolved(types.bool()),
        NumericCase::Struct => {
            let definition = definitions.type_by_name("Sample").expect("Sample").id;
            TypeTerm::Nominal {
                definition,
                arguments: Vec::new(),
            }
        }
        NumericCase::Parameter => TypeTerm::Parameter(rigid),
    };
    let mut infer = TypeInference::new(&definitions, &types);
    if integer_only {
        infer.integer_only(term, span());
    } else {
        infer.require_numeric(term, span());
    }
    infer.solve(&mut types).into_result().map(|_| ())
}

#[test]
fn unify_resolved_primitives_tuples_and_references() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let i64_id = types.i64();
    let i32_id = types.i32();
    let bool_id = types.bool();
    let mut infer = TypeInference::new(&definitions, &types);

    let primitive = infer.fresh_var(span(), "primitive");
    infer
        .unify(
            TypeTerm::Var(primitive),
            TypeTerm::Resolved(i64_id),
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap();
    infer
        .unify(
            TypeTerm::Var(primitive),
            TypeTerm::Resolved(i64_id),
            span(),
            ExpectedSource::Contextual,
        )
        .unwrap();
    assert!(infer
        .unify(
            TypeTerm::Var(primitive),
            TypeTerm::Resolved(i32_id),
            span(),
            ExpectedSource::Contextual,
        )
        .is_err());

    let tuple = infer.fresh_var(span(), "tuple");
    let element = infer.fresh_var(span(), "element");
    infer
        .unify(
            TypeTerm::Var(tuple),
            TypeTerm::Tuple(vec![TypeTerm::Var(element), TypeTerm::Resolved(bool_id)]),
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap();
    infer
        .unify(
            TypeTerm::Var(tuple),
            TypeTerm::Tuple(vec![
                TypeTerm::Resolved(i64_id),
                TypeTerm::Resolved(bool_id),
            ]),
            span(),
            ExpectedSource::Contextual,
        )
        .unwrap();
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(element), &mut types)
            .unwrap(),
        i64_id
    );

    let reference = infer.fresh_var(span(), "reference");
    infer
        .unify(
            TypeTerm::Var(reference),
            TypeTerm::Reference {
                mode: RefMode::Shared,
                target: Box::new(TypeTerm::Var(element)),
            },
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap();
    infer
        .unify(
            TypeTerm::Var(reference),
            TypeTerm::Reference {
                mode: RefMode::Shared,
                target: Box::new(TypeTerm::Resolved(i64_id)),
            },
            span(),
            ExpectedSource::Contextual,
        )
        .unwrap();
    assert!(infer
        .unify(
            TypeTerm::Var(reference),
            TypeTerm::Reference {
                mode: RefMode::Exclusive,
                target: Box::new(TypeTerm::Resolved(i64_id)),
            },
            span(),
            ExpectedSource::Contextual,
        )
        .is_err());
}

#[test]
fn unify_nominal_and_function_terms() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("struct Pair<A, B> { left: A; right: B; }");
    let i64_id = types.i64();
    let bool_id = types.bool();
    let u8_id = types.u8();
    let pair = definitions.type_by_name("Pair").expect("Pair").id;
    let pair_type = types.nominal(pair, vec![i64_id, bool_id]);
    let mut infer = TypeInference::new(&definitions, &types);

    let left = infer.fresh_var(span(), "left");
    let right = infer.fresh_var(span(), "right");
    infer
        .unify(
            TypeTerm::from_type(pair_type, &types),
            TypeTerm::Nominal {
                definition: pair,
                arguments: vec![TypeTerm::Var(left), TypeTerm::Var(right)],
            },
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap();
    assert_eq!(
        infer.materialize(&TypeTerm::Var(left), &mut types).unwrap(),
        i64_id
    );
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(right), &mut types)
            .unwrap(),
        bool_id
    );

    let argument = infer.fresh_var(span(), "argument");
    let result = infer.fresh_var(span(), "result");
    infer
        .unify(
            TypeTerm::Function {
                parameters: vec![TypeTerm::Var(argument), TypeTerm::Resolved(bool_id)],
                vacancies: vec![false, false],
                result: Box::new(TypeTerm::Var(result)),
            },
            TypeTerm::Function {
                parameters: vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(bool_id)],
                vacancies: vec![false, false],
                result: Box::new(TypeTerm::Resolved(u8_id)),
            },
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap();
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
        u8_id
    );
}

#[test]
fn occurs_check_rejects_infinite_terms() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let mut infer = TypeInference::new(&definitions, &types);
    let variable = infer.fresh_var(span(), "recursive");
    let error = infer
        .unify(
            TypeTerm::Var(variable),
            TypeTerm::Tuple(vec![TypeTerm::Var(variable)]),
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap_err();
    assert!(matches!(error, InferenceError::Occurs { .. }));

    let first = infer.fresh_var(span(), "first");
    let second = infer.fresh_var(span(), "second");
    infer
        .unify(
            TypeTerm::Var(first),
            TypeTerm::Var(second),
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap();
    let error = infer
        .unify(
            TypeTerm::Var(first),
            TypeTerm::Slice {
                element: Box::new(TypeTerm::Var(second)),
            },
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap_err();
    assert!(matches!(error, InferenceError::Occurs { .. }));
    assert!(infer
        .materialize(&TypeTerm::Var(second), &mut types)
        .is_err());
}

#[test]
fn nominal_mismatch_and_arity_are_structured() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("struct Pair<A, B> { left: A; right: B; }\nstruct Other<A, B> { x: A; y: B; }\n");
    let i64_id = types.i64();
    let bool_id = types.bool();
    let pair = definitions.type_by_name("Pair").expect("Pair").id;
    let other = definitions.type_by_name("Other").expect("Other").id;
    let mut infer = TypeInference::new(&definitions, &types);

    let pair_a = TypeTerm::Nominal {
        definition: pair,
        arguments: vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(bool_id)],
    };
    let pair_b = TypeTerm::Nominal {
        definition: pair,
        arguments: vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(i64_id)],
    };
    let error = infer
        .unify(pair_a.clone(), pair_b, span(), ExpectedSource::Annotation)
        .unwrap_err();
    assert!(matches!(error, InferenceError::Mismatch { .. }));

    let short = TypeTerm::Nominal {
        definition: pair,
        arguments: vec![TypeTerm::Resolved(i64_id)],
    };
    let error = infer
        .unify(pair_a.clone(), short, span(), ExpectedSource::Annotation)
        .unwrap_err();
    assert!(matches!(
        error,
        InferenceError::ArityMismatch {
            expected: 2,
            actual: 1,
            ..
        }
    ));

    let different = TypeTerm::Nominal {
        definition: other,
        arguments: vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(bool_id)],
    };
    let error = infer
        .unify(
            pair_a.clone(),
            different.clone(),
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap_err();
    let diagnostic = error.to_diagnostic();
    assert_eq!(diagnostic.code, DiagnosticCode::Type(TypeCode::Mismatch));
    assert_eq!(diagnostic.primary, span());
    assert_eq!(
        diagnostic.message,
        format!("type mismatch: {pair_a} and {different} (expected from annotation)")
    );
    let InferenceError::Mismatch { left, right, .. } = error else {
        panic!("expected mismatched nominal types");
    };
    assert_eq!(left, pair_a);
    assert_eq!(*right, different);

    let error = infer
        .unify(
            TypeTerm::Function {
                parameters: vec![TypeTerm::Resolved(i64_id)],
                vacancies: vec![false],
                result: Box::new(TypeTerm::Resolved(bool_id)),
            },
            TypeTerm::Function {
                parameters: vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(bool_id)],
                vacancies: vec![false, false],
                result: Box::new(TypeTerm::Resolved(bool_id)),
            },
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap_err();
    assert!(matches!(error, InferenceError::Mismatch { .. }));
}

#[test]
fn generic_parameters_are_rigid() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let i64_id = types.i64();
    let rigid = GenericParamId::from_u32(7);
    let mut infer = TypeInference::new(&definitions, &types);
    let parameter = TypeTerm::Parameter(rigid);

    infer
        .unify(
            parameter.clone(),
            parameter.clone(),
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap();
    let error = infer
        .unify(
            parameter.clone(),
            TypeTerm::Resolved(i64_id),
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap_err();
    assert!(matches!(error, InferenceError::Mismatch { .. }));
    let error = infer
        .unify(
            TypeTerm::Parameter(GenericParamId::from_u32(8)),
            parameter,
            span(),
            ExpectedSource::Annotation,
        )
        .unwrap_err();
    assert!(matches!(error, InferenceError::Mismatch { .. }));
}

#[test]
fn literal_defaults_are_i64_and_f64() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let i64_id = types.i64();
    let f64_id = types.f64();
    let mut infer = TypeInference::new(&definitions, &types);
    let integer = infer.fresh_var(span(), "integer literal");
    let float = infer.fresh_var(span(), "float literal");
    infer.literal(
        LiteralInfo::integer(5, false, 10, span()),
        TypeTerm::Var(integer),
        span(),
    );
    infer.literal(float_literal("1.5"), TypeTerm::Var(float), span());
    let result = infer.solve(&mut types);
    assert!(result.is_ok(), "{:?}", result.errors);
    assert_eq!(result.substitution.get(&integer), Some(&i64_id));
    assert_eq!(result.substitution.get(&float), Some(&f64_id));
}

#[test]
fn integer_literals_respect_contextual_boundaries() {
    assert!(check_integer_literal(IntType::I8, false, 127).is_ok());
    assert!(matches!(
        check_integer_literal(IntType::I8, false, 128),
        Err(InferenceError::LiteralOutOfRange { .. })
    ));
    assert!(check_integer_literal(IntType::I8, true, 128).is_ok());
    assert!(matches!(
        check_integer_literal(IntType::I8, true, 129),
        Err(InferenceError::LiteralOutOfRange { .. })
    ));
    assert!(check_integer_literal(IntType::U8, false, 255).is_ok());
    assert!(matches!(
        check_integer_literal(IntType::U8, false, 256),
        Err(InferenceError::LiteralOutOfRange { .. })
    ));
    assert!(matches!(
        check_integer_literal(IntType::U8, true, 1),
        Err(InferenceError::LiteralOutOfRange { .. })
    ));
    assert!(check_integer_literal(IntType::I64, false, i64::MAX as u128).is_ok());
    assert!(matches!(
        check_integer_literal(IntType::I64, false, i64::MAX as u128 + 1),
        Err(InferenceError::LiteralOutOfRange { .. })
    ));
    assert!(check_integer_literal(IntType::I64, true, 1u128 << 63).is_ok());
    assert!(matches!(
        check_integer_literal(IntType::I64, true, (1u128 << 63) + 1),
        Err(InferenceError::LiteralOutOfRange { .. })
    ));
}

#[test]
fn float_literals_use_f32_or_f64_context() {
    assert!(check_float_literal(FloatType::F32, "1.5").is_ok());
    assert!(check_float_literal(FloatType::F64, "1.5").is_ok());
    assert!(check_float_literal(FloatType::F32, &f32::MAX.to_string()).is_ok());
    assert!(matches!(
        check_float_literal(FloatType::F32, "1e39"),
        Err(InferenceError::LiteralOutOfRange { .. })
    ));
    assert!(check_float_literal(FloatType::F32, "NaN").is_err());
    assert!(check_float_literal(FloatType::F32, "inf").is_err());
}

#[test]
fn literals_do_not_convert_across_numeric_categories() {
    let integer_as_float = literal_against(
        Expected::Float(FloatType::F64),
        LiteralInfo::integer(1, false, 10, span()),
    );
    assert!(matches!(
        integer_as_float,
        Err(InferenceError::LiteralOutOfRange { .. })
    ));

    let float_as_integer = literal_against(Expected::Int(IntType::I64), float_literal("1.0"));
    assert!(matches!(
        float_as_integer,
        Err(InferenceError::LiteralOutOfRange { .. })
    ));

    let integer_as_bool =
        literal_against(Expected::Bool, LiteralInfo::integer(1, false, 10, span()));
    assert!(matches!(
        integer_as_bool,
        Err(InferenceError::LiteralOutOfRange { .. })
    ));
}

#[test]
fn require_numeric_rejects_non_numeric_terms() {
    assert!(check_numeric(NumericCase::Int(IntType::I64), false).is_ok());
    assert!(check_numeric(NumericCase::Float(FloatType::F64), false).is_ok());
    assert!(matches!(
        check_numeric(NumericCase::Bool, false),
        Err(InferenceError::NotNumeric { .. })
    ));
    assert!(matches!(
        check_numeric(NumericCase::Struct, false),
        Err(InferenceError::NotNumeric { .. })
    ));
    assert!(matches!(
        check_numeric(NumericCase::Parameter, false),
        Err(InferenceError::NotNumeric { .. })
    ));
}

#[test]
fn integer_only_rejects_floating_types() {
    assert!(check_numeric(NumericCase::Int(IntType::U32), true).is_ok());
    assert!(matches!(
        check_numeric(NumericCase::Float(FloatType::F32), true),
        Err(InferenceError::IntegerRequired { .. })
    ));
    assert!(matches!(
        check_numeric(NumericCase::Bool, true),
        Err(InferenceError::NotNumeric { .. })
    ));
}

#[test]
fn shifts_require_integer_operand_and_count() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let i64_id = types.i64();
    let u32_id = types.u32();
    let mut infer = TypeInference::new(&definitions, &types);
    let operand = infer.fresh_var(span(), "shift operand");
    let count = infer.fresh_var(span(), "shift count");
    infer.equalize(
        TypeTerm::Var(operand),
        TypeTerm::Resolved(i64_id),
        span(),
        ExpectedSource::Operator,
    );
    infer.equalize(
        TypeTerm::Var(count),
        TypeTerm::Resolved(u32_id),
        span(),
        ExpectedSource::Operator,
    );
    infer.integer_only(TypeTerm::Var(operand), span());
    infer.integer_only(TypeTerm::Var(count), span());
    assert!(infer.solve(&mut types).is_ok());

    let f64_id = types.f64();
    let mut infer = TypeInference::new(&definitions, &types);
    let count = infer.fresh_var(span(), "float count");
    infer.equalize(
        TypeTerm::Var(count),
        TypeTerm::Resolved(f64_id),
        span(),
        ExpectedSource::Operator,
    );
    infer.integer_only(TypeTerm::Var(count), span());
    let result = infer.solve(&mut types);
    assert!(matches!(
        result.errors.as_slice(),
        [InferenceError::IntegerRequired { .. }]
    ));
}

#[test]
fn conversion_target_does_not_constrain_the_operand() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let i64_id = types.i64();
    let f64_id = types.f64();
    let mut infer = TypeInference::new(&definitions, &types);
    let variable = infer.fresh_var(span(), "conversion operand");
    infer.literal(
        LiteralInfo::integer(3, false, 10, span()),
        TypeTerm::Var(variable),
        span(),
    );
    let target = NumericType::float(FloatType::F64, f64_id);
    let converted = infer.conversion(TypeTerm::Var(variable), target, span());
    assert_eq!(converted, TypeTerm::Resolved(f64_id));
    let result = infer.solve(&mut types);
    assert!(result.is_ok(), "{:?}", result.errors);
    assert_eq!(result.substitution.get(&variable), Some(&i64_id));
}

#[test]
fn conversion_operand_must_be_numeric() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let bool_id = types.bool();
    let f64_id = types.f64();
    let mut infer = TypeInference::new(&definitions, &types);
    let target = NumericType::float(FloatType::F64, f64_id);
    infer.conversion(TypeTerm::Resolved(bool_id), target, span());
    let result = infer.solve(&mut types);
    assert!(matches!(
        result.errors.as_slice(),
        [InferenceError::InvalidConversion { .. }]
    ));
    let diagnostic = &result.diagnostics[0];
    assert_eq!(
        diagnostic.code,
        DiagnosticCode::Type(TypeCode::InvalidConversion)
    );
}

#[test]
fn branch_results_converge_independently() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let i64_id = types.i64();
    let mut infer = TypeInference::new(&definitions, &types);
    let result = infer.fresh_var(span(), "branch result");
    let left = infer.fresh_var(span(), "left branch");
    let right = infer.fresh_var(span(), "right branch");
    infer.equalize(
        TypeTerm::Var(left),
        TypeTerm::Resolved(i64_id),
        span(),
        ExpectedSource::Branch,
    );
    infer.equalize(
        TypeTerm::Var(right),
        TypeTerm::Resolved(i64_id),
        span(),
        ExpectedSource::Branch,
    );
    infer.equalize(
        TypeTerm::Var(result),
        TypeTerm::Var(left),
        span(),
        ExpectedSource::Branch,
    );
    infer.equalize(
        TypeTerm::Var(result),
        TypeTerm::Var(right),
        span(),
        ExpectedSource::Branch,
    );
    let solved = infer.solve(&mut types);
    assert!(solved.is_ok(), "{:?}", solved.errors);
    assert_eq!(
        infer
            .materialize(&TypeTerm::Var(result), &mut types)
            .unwrap(),
        i64_id
    );
}

#[test]
fn contradictory_branch_constraints_are_reported() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let i64_id = types.i64();
    let bool_id = types.bool();
    let mut infer = TypeInference::new(&definitions, &types);
    let result = infer.fresh_var(span(), "branch result");
    let left = infer.fresh_var(span(), "left branch");
    let right = infer.fresh_var(span(), "right branch");
    infer.equalize(
        TypeTerm::Var(left),
        TypeTerm::Resolved(i64_id),
        span(),
        ExpectedSource::Branch,
    );
    infer.equalize(
        TypeTerm::Var(right),
        TypeTerm::Resolved(bool_id),
        span(),
        ExpectedSource::Branch,
    );
    infer.equalize(
        TypeTerm::Var(result),
        TypeTerm::Var(left),
        span(),
        ExpectedSource::Branch,
    );
    infer.equalize(
        TypeTerm::Var(result),
        TypeTerm::Var(right),
        span(),
        ExpectedSource::Branch,
    );
    let solved = infer.solve(&mut types);
    assert!(matches!(
        solved.errors.as_slice(),
        [InferenceError::Mismatch { .. }]
    ));
    assert_eq!(solved.diagnostics.len(), 1);
}

#[test]
fn unresolved_constraints_report_missing_type_info_with_span() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let location = span();
    let mut infer = TypeInference::new(&definitions, &types);
    let variable = infer.fresh_var(location, "unresolved");
    infer.require_numeric(TypeTerm::Var(variable), location);
    let result = infer.solve(&mut types);
    match result.errors.as_slice() {
        [InferenceError::MissingTypeInfo {
            span,
            variables,
            related,
        }] => {
            assert_eq!(*span, location);
            assert!(variables.contains(&variable));
            assert!(related.is_empty());
        }
        other => panic!("unexpected inference errors: {other:?}"),
    }
    assert_eq!(result.diagnostics.len(), 1);
    assert_eq!(result.diagnostics[0].primary, location);
}

#[test]
fn materializing_an_unresolved_variable_is_missing_type_info() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let location = span();
    let mut infer = TypeInference::new(&definitions, &types);
    let variable = infer.fresh_var(location, "unresolved");
    let error = infer
        .materialize(&TypeTerm::Var(variable), &mut types)
        .unwrap_err();
    assert!(matches!(
        error,
        InferenceError::MissingTypeInfo { span, .. } if span == location
    ));
}

#[test]
fn constraint_limit_is_incomplete_and_deterministic() {
    fn run() -> InferenceResult {
        let Fixture {
            definitions,
            mut types,
        } = fixture("");
        let i64_id = types.i64();
        let mut infer =
            TypeInference::new(&definitions, &types).with_limits(InferenceLimits::new(1, 100));
        let first = infer.fresh_var(span(), "first");
        let second = infer.fresh_var(span(), "second");
        infer.equalize(
            TypeTerm::Var(first),
            TypeTerm::Resolved(i64_id),
            span(),
            ExpectedSource::Annotation,
        );
        infer.equalize(
            TypeTerm::Var(second),
            TypeTerm::Resolved(i64_id),
            span(),
            ExpectedSource::Annotation,
        );
        infer.solve(&mut types)
    }

    let first = run();
    let second = run();
    assert!(first.incomplete.is_some());
    assert_eq!(
        first.incomplete.as_ref().map(|limit| limit.reason),
        Some(IncompleteReason::ConstraintLimit)
    );
    assert!(!first.is_ok());
    assert_eq!(first.incomplete, second.incomplete);
    assert_eq!(first.diagnostics, second.diagnostics);
    assert_eq!(first.errors, second.errors);
}

#[test]
fn iteration_limit_is_incomplete() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let mut infer =
        TypeInference::new(&definitions, &types).with_limits(InferenceLimits::new(100, 1));
    let variable = infer.fresh_var(span(), "literal");
    infer.literal(
        LiteralInfo::integer(1, false, 10, span()),
        TypeTerm::Var(variable),
        span(),
    );
    let result = infer.solve(&mut types);
    assert!(!result.is_ok());
    assert_eq!(
        result.incomplete.as_ref().map(|limit| limit.reason),
        Some(IncompleteReason::IterationLimit)
    );
}

#[test]
fn materialize_resolves_tuples_of_variables_after_solve() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("");
    let i64_id = types.i64();
    let bool_id = types.bool();
    let mut infer = TypeInference::new(&definitions, &types);
    let tuple = infer.fresh_var(span(), "tuple");
    let first = infer.fresh_var(span(), "first");
    let second = infer.fresh_var(span(), "second");
    infer.equalize(
        TypeTerm::Var(tuple),
        TypeTerm::Tuple(vec![TypeTerm::Var(first), TypeTerm::Var(second)]),
        span(),
        ExpectedSource::Annotation,
    );
    infer.equalize(
        TypeTerm::Var(first),
        TypeTerm::Resolved(i64_id),
        span(),
        ExpectedSource::Annotation,
    );
    infer.equalize(
        TypeTerm::Var(second),
        TypeTerm::Resolved(bool_id),
        span(),
        ExpectedSource::Annotation,
    );
    let result = infer.solve(&mut types);
    assert!(result.is_ok(), "{:?}", result.errors);
    let materialized = infer
        .materialize(&TypeTerm::Var(tuple), &mut types)
        .unwrap();
    assert_eq!(
        types.resolve(materialized),
        &TypeKind::Tuple(vec![i64_id, bool_id])
    );
    assert_eq!(result.substitution.get(&tuple), Some(&materialized));
}

#[test]
fn from_type_expands_structural_types() {
    let Fixture {
        definitions,
        mut types,
    } = fixture("struct Pair<A, B> { left: A; right: B; }");
    let i64_id = types.i64();
    let bool_id = types.bool();
    let pair = definitions.type_by_name("Pair").expect("Pair").id;
    let pair_type = types.nominal(pair, vec![i64_id, bool_id]);
    let term = TypeTerm::from_type(pair_type, &types);
    assert_eq!(
        term,
        TypeTerm::Nominal {
            definition: pair,
            arguments: vec![TypeTerm::Resolved(i64_id), TypeTerm::Resolved(bool_id),],
        }
    );
}
