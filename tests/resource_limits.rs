//! Every structured limit outcome: preparation, inference, analysis resources,
//! execution instructions, and dump labeling for rejected/incomplete runs.
//!
//! A limit can only produce an incomplete result. It must never produce a
//! `CheckedProgram`, a `Returned` execution outcome, or a partial analysis dump.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use some_lang::analysis::{
    analyze_program, prepare_body_shape, prepare_specializations, AnalysisFailure, AnalysisLimits,
    LimitKind, PreparationError, PreparedBodyShapeTable, ProgramAnalysis, RoleAllocator,
    SpecializationError, SpecializationLimits,
};
use some_lang::diagnostic::{DiagnosticCode, InternalCode, ResourceLimitCode};
use some_lang::driver::{
    analyze_main, check_main, check_specializations, compile_mir_test_source, CompiledProgram,
    SomeLangDriver, EXIT_SOURCE_REJECTED,
};
use some_lang::dump::{analysis_failure_notice, dump_program, dump_schema, DumpMode};
use some_lang::frontend::parse_source;
use some_lang::ids::{BodyId, FileId, Span};
use some_lang::mir::TypedBody;
use some_lang::runtime::{ExecutionLimit, ExecutionLimits, ExecutionOutcome};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::infer::{
    ExpectedSource, IncompleteReason, InferenceError, InferenceLimits, LiteralInfo, TypeInference,
    TypeTerm,
};
use some_lang::types::TypeInterner;

const TWO_CALLS: &str = "fn add(a: i64, b: i64) -> i64 { a + b }\n\
    fn main() -> void {\n\
        let first: i64 = add(1, 2);\n\
        let second: i64 = add(3, 4);\n\
    }\n";

const LOOP_MAIN: &str = "fn main() -> void {\n\
        let @total: i64 = 0;\n\
        let @index: i64 = 0;\n\
        while (index < 5) {\n\
            total = total + index;\n\
            index = index + 1;\n\
        }\n\
    }\n";

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("{name} must compile, got {diagnostics:?}"))
}

fn main_body(program: &CompiledProgram) -> BodyId {
    let definition = program.definitions.value("main").expect("main declaration");
    *program.body_of.get(&definition.def_id).expect("main body")
}

#[test]
fn linear_code_stores_changes_between_points() {
    let declarations = (0..240)
        .map(|n| format!("let x{n}: i64 = {n};\n"))
        .collect::<String>();
    let expression = vec!["1"; 180].join(" + ");
    for body in [declarations, format!("let result: i64 = {expression};")] {
        let program = compile("linear.lang", &format!("fn main() -> void {{ {body} }}"));
        let report = some_lang::driver::analyze_main(&program, &AnalysisLimits::default())
            .expect("straight-line code fits the default fact limit");
        assert!(report.analysis.contexts.fact_count() < 50_000);
    }
}

#[test]
fn independent_scalar_operations_fit_a_linear_fact_visit_budget() {
    for size in [256, 1024] {
        let assignments = (0..size)
            .map(|n| format!("s += {n};\n"))
            .collect::<String>();
        let locals = (0..size)
            .map(|n| format!("let x{n}: i64 = {n};\n"))
            .collect::<String>();
        for body in [assignments, locals] {
            let program = compile(
                "scalar.lang",
                &format!(
                    "fn main() -> void {{ let @s = 0; {body} let pair = (s, s); drop pair; }}"
                ),
            );
            let limits = AnalysisLimits {
                max_fact_visits: 128 * size,
                ..AnalysisLimits::default()
            };
            analyze_main(&program, &limits).expect("each transfer visits only its operands");
        }
    }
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
                .expect("prepare body shape"),
        );
    }
    prepared
}

fn direct_analysis(
    program: &mut CompiledProgram,
    limits: &AnalysisLimits,
) -> Result<ProgramAnalysis, AnalysisFailure> {
    let root = main_body(program);
    let prepared = prepare_all(program);
    let bodies: BTreeMap<BodyId, TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let definitions = program.definitions.clone();
    analyze_program(
        root,
        &bodies,
        &prepared,
        &mut program.types,
        &definitions,
        limits,
    )
}

#[test]
fn preparation_resource_limit_is_incomplete_not_acceptance() {
    let program = compile(
        "preparation_limit.lang",
        "fn f<T>(x: T) -> void { f(move x); }\n\
         fn main() -> void { f(1); }\n",
    );
    let root = main_body(&program);
    let error = prepare_specializations(
        &program.bodies,
        &program.signatures,
        &program.types,
        &program.definitions,
        &[root],
        SpecializationLimits::new(1),
    )
    .expect_err("one specialization state cannot admit main plus f");
    let PreparationError::Specialization(SpecializationError::ResourceLimit {
        observed,
        limit,
        ..
    }) = error
    else {
        panic!("expected a preparation resource-limit error, got {error:?}");
    };
    assert_eq!(limit, 1);
    assert!(observed > limit);

    let diagnostics = check_specializations(&program, root, SpecializationLimits::new(1))
        .expect_err("driver must propagate preparation incompleteness");
    assert!(diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
    )));
    assert!(diagnostics.iter().all(|diagnostic| !matches!(
        diagnostic.code,
        DiagnosticCode::Internal(InternalCode::InvariantViolation)
    )));
}

struct InferenceFixture {
    definitions: Definitions,
    types: TypeInterner,
}

fn inference_fixture() -> InferenceFixture {
    let text = "";
    let mut sources = SourceMap::new();
    let file = sources
        .add_file("inference_limit.lang", text)
        .expect("source");
    let parsed = parse_source(file, text);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let collected = Definitions::collect(&parsed.file);
    assert!(
        collected.diagnostics.is_empty(),
        "{:?}",
        collected.diagnostics
    );
    InferenceFixture {
        definitions: collected.definitions,
        types: collected.types,
    }
}

fn span() -> Span {
    Span::new(FileId::from_u32(0), 0, 1)
}

#[test]
fn inference_constraint_limit_is_incomplete() {
    let InferenceFixture {
        definitions,
        mut types,
    } = inference_fixture();
    let i64_id = types.i64();
    let mut infer =
        TypeInference::new(&definitions, &types, &[]).with_limits(InferenceLimits::new(1, 100));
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
    let result = infer.solve(&mut types);
    assert!(!result.is_ok());
    assert_eq!(
        result
            .incomplete
            .as_ref()
            .map(|incomplete| incomplete.reason),
        Some(IncompleteReason::ConstraintLimit)
    );
    assert!(result
        .errors
        .iter()
        .any(|error| matches!(error, InferenceError::LimitExceeded(_))));
}

#[test]
fn inference_iteration_limit_is_incomplete() {
    let InferenceFixture {
        definitions,
        mut types,
    } = inference_fixture();
    let mut infer =
        TypeInference::new(&definitions, &types, &[]).with_limits(InferenceLimits::new(100, 1));
    let variable = infer.fresh_var(span(), "literal");
    infer.literal(
        LiteralInfo::integer(1, false, 10, span()),
        TypeTerm::Var(variable),
        span(),
    );
    let result = infer.solve(&mut types);
    assert!(!result.is_ok());
    assert_eq!(
        result
            .incomplete
            .as_ref()
            .map(|incomplete| incomplete.reason),
        Some(IncompleteReason::IterationLimit)
    );
    assert!(result
        .errors
        .iter()
        .any(|error| matches!(error, InferenceError::LimitExceeded(_))));
}

struct AnalysisLimitCase {
    name: &'static str,
    limits: AnalysisLimits,
    kind: LimitKind,
    resource: ResourceLimitCode,
}

fn analysis_limit_cases() -> Vec<AnalysisLimitCase> {
    vec![
        AnalysisLimitCase {
            name: "facts",
            limits: AnalysisLimits {
                max_facts: 0,
                ..AnalysisLimits::default()
            },
            kind: LimitKind::Facts,
            resource: ResourceLimitCode::Context,
        },
        AnalysisLimitCase {
            name: "fact-visits",
            limits: AnalysisLimits {
                max_fact_visits: 0,
                ..AnalysisLimits::default()
            },
            kind: LimitKind::FactVisits,
            resource: ResourceLimitCode::Context,
        },
        AnalysisLimitCase {
            name: "partition-entries",
            limits: AnalysisLimits {
                max_partition_entries: 0,
                ..AnalysisLimits::default()
            },
            kind: LimitKind::PartitionEntries,
            resource: ResourceLimitCode::Partition,
        },
        AnalysisLimitCase {
            name: "contexts",
            limits: AnalysisLimits::default().with_max_contexts(1),
            kind: LimitKind::Contexts,
            resource: ResourceLimitCode::Preparation,
        },
        AnalysisLimitCase {
            name: "waiters",
            limits: AnalysisLimits::default().with_max_waiters(0),
            kind: LimitKind::Waiters,
            resource: ResourceLimitCode::Context,
        },
        AnalysisLimitCase {
            name: "work-items",
            limits: AnalysisLimits {
                max_work_items: 0,
                ..AnalysisLimits::default()
            },
            kind: LimitKind::WorkItems,
            resource: ResourceLimitCode::Context,
        },
    ]
}

#[test]
fn every_analysis_limit_is_structured_incomplete_without_partial_acceptance() {
    for case in analysis_limit_cases() {
        let mut program = compile("analysis_limit.lang", TWO_CALLS);
        let failure = direct_analysis(&mut program, &case.limits)
            .err()
            .unwrap_or_else(|| panic!("{} must not produce a ProgramAnalysis", case.name));
        let AnalysisFailure::Incomplete(incomplete) = failure else {
            panic!("{} must be an incomplete limit, got {failure:?}", case.name);
        };
        assert_eq!(incomplete.kind, case.kind, "{}", case.name);
        assert!(
            incomplete.counts.observed > incomplete.counts.limit,
            "{}: observed {} must exceed limit {}",
            case.name,
            incomplete.counts.observed,
            incomplete.counts.limit
        );

        let program = compile("analysis_limit_driver.lang", TWO_CALLS);
        let diagnostics = analyze_main(&program, &case.limits)
            .err()
            .unwrap_or_else(|| panic!("{} must not produce an AnalysisReport", case.name));
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == DiagnosticCode::ResourceLimit(case.resource)),
            "{}: expected ResourceLimit({:?}), got {diagnostics:?}",
            case.name,
            case.resource
        );
        assert!(
            check_main(program, &case.limits).is_err(),
            "{} must not produce a CheckedProgram",
            case.name
        );
    }
}

#[test]
fn analysis_limit_propagates_through_a_call_and_never_partially_accepts() {
    let limits = AnalysisLimits::default().with_max_contexts(1);
    let mut program = compile("analysis_limit_call.lang", TWO_CALLS);
    let failure = direct_analysis(&mut program, &limits)
        .expect_err("entering add must exceed the one-context budget");
    match failure {
        AnalysisFailure::Incomplete(incomplete) => {
            assert_eq!(incomplete.kind, LimitKind::Contexts);
            assert!(
                incomplete.counts.observed > incomplete.counts.limit,
                "the callee context must be counted before returning incompleteness"
            );
        }
        other => panic!("expected structured incompleteness through the call, got {other:?}"),
    }

    let program = compile("analysis_limit_call_driver.lang", TWO_CALLS);
    let diagnostics = check_main(program, &limits)
        .expect_err("specialization preparation must respect the caller's context budget");
    assert!(diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
    )));
}

#[test]
fn execution_instruction_limit_is_incomplete_and_never_returned() {
    let checked = check_main(
        compile("execution_limit.lang", LOOP_MAIN),
        &AnalysisLimits::default(),
    )
    .expect("loop program checks");
    let outcome =
        some_lang::driver::execute_checked(&checked, ExecutionLimits::with_instruction_limit(2));
    match outcome {
        ExecutionOutcome::Incomplete { limit, .. } => {
            assert_eq!(limit, ExecutionLimit::Instructions);
        }
        other => panic!("instruction limit must be Incomplete, got {other:?}"),
    }
}

#[test]
fn execution_instruction_limit_propagates_through_calls() {
    let checked = check_main(
        compile(
            "execution_limit_call.lang",
            "fn add(a: i64, b: i64) -> i64 { a + b }\n\
             fn main() -> void { let value: i64 = add(1, 2); }\n",
        ),
        &AnalysisLimits::default(),
    )
    .expect("call program checks");
    let outcome =
        some_lang::driver::execute_checked(&checked, ExecutionLimits::with_instruction_limit(1));
    match outcome {
        ExecutionOutcome::Incomplete { limit, .. } => {
            assert_eq!(limit, ExecutionLimit::Instructions);
        }
        other => panic!("call instruction limit must be Incomplete, got {other:?}"),
    }
}

struct TempSource {
    path: PathBuf,
}

impl TempSource {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ordinal = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "some-lang-limits-{}-{ordinal}.lang",
            std::process::id()
        ));
        fs::write(&path, contents).expect("write temporary source");
        Self { path }
    }

    fn display(&self) -> String {
        self.path.to_string_lossy().into_owned()
    }
}

impl Drop for TempSource {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

const REJECTED_USES: &str = "fn main() -> void {\n\
    let @x: i64 = 1;\n\
    let y: i64 = move x;\n\
    let z: i64 = x;\n\
}\n";

#[test]
fn dump_analysis_labels_a_rejected_run_and_keeps_exit_one() {
    let source = TempSource::new(REJECTED_USES);
    let path = source.display();
    let mut sources = SourceMap::new();
    let outcome = SomeLangDriver::new(
        &mut sources,
        ["dump".to_owned(), "analysis".to_owned(), path],
    )
    .run();
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    assert_eq!(outcome.output, b"analysis rejected\n");
    let text = String::from_utf8(outcome.output.clone()).expect("UTF-8 notice");
    assert!(!text.contains("some-lang dump analysis"));
    assert!(!text.contains("status ok"));
    assert!(outcome
        .diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Capability(_))));
}

#[test]
fn dump_analysis_labels_an_incomplete_run_without_a_checked_result() {
    let program = compile("analysis_incomplete_dump.lang", TWO_CALLS);
    let limits = AnalysisLimits {
        max_work_items: 0,
        ..AnalysisLimits::default()
    };
    let diagnostics = analyze_main(&program, &limits)
        .expect_err("the zero work budget must produce an incomplete result");
    assert!(diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::ResourceLimit(_))));

    let notice = analysis_failure_notice(&diagnostics);
    assert_eq!(notice, "analysis incomplete\n");
    assert!(!notice.contains("some-lang dump analysis"));
    assert!(!notice.contains("status ok"));

    // There is no `AnalysisReport`, so `dump_analysis` cannot be used as a
    // checked result for this run.
    assert!(analyze_main(&program, &limits).is_err());
}

#[test]
fn mir_and_schema_dumps_are_deterministic_and_repeatable() {
    let program = compile("dump_determinism.lang", TWO_CALLS);

    let mut first_mir = String::new();
    let mut second_mir = String::new();
    dump_program(&program, DumpMode::Mir, &mut first_mir).expect("first MIR dump");
    dump_program(&program, DumpMode::Mir, &mut second_mir).expect("second MIR dump");
    assert_eq!(first_mir, second_mir);
    assert!(first_mir.starts_with("some-lang dump mir\n"));

    let mut first_schema = String::new();
    let mut second_schema = String::new();
    dump_schema(&program, &mut first_schema).expect("first schema dump");
    dump_schema(&program, &mut second_schema).expect("second schema dump");
    assert_eq!(first_schema, second_schema);
    assert!(first_schema.starts_with("some-lang dump schema\n"));

    let source = TempSource::new(TWO_CALLS);
    let path = source.display();
    let mut first_sources = SourceMap::new();
    let first = SomeLangDriver::new(
        &mut first_sources,
        ["dump".to_owned(), "mir".to_owned(), path.clone()],
    )
    .run();
    let mut second_sources = SourceMap::new();
    let second = SomeLangDriver::new(
        &mut second_sources,
        ["dump".to_owned(), "mir".to_owned(), path],
    )
    .run();
    assert_eq!(first.code, 0);
    assert_eq!(second.code, 0);
    assert_eq!(first.output, second.output);
}
