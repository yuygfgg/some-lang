//! Regression coverage for finite specialization admission and regularity.
//!
//! The preparation pass accepts unchanged recursion, finite permutations, and
//! closed substitutions. It rejects a cycle that visibly grows a constructor
//! around an argument, and it rejects inline recursive nominal layout. Budget
//! exhaustion is reported as an incomplete preparation, never as a proof that
//! the program is regular.

#[path = "support/program.rs"]
pub mod program;

use std::fs;
use std::path::PathBuf;

use program::{body_id, compile};
use some_lang::analysis::{
    prepare_specializations, AnalysisLimits, PreparationError, SpecializationError,
    SpecializationLimits, SpecializationTable,
};
use some_lang::diagnostic::{DiagnosticCode, InternalCode, ResourceLimitCode};
use some_lang::driver::{
    check_main, check_specializations, CompiledProgram, SomeLangDriver, EXIT_SOURCE_REJECTED,
};
use some_lang::ids::BodyId;
use some_lang::source::SourceMap;

fn main_body(program: &CompiledProgram) -> BodyId {
    body_id(program, "main")
}

#[test]
fn a_mir_signature_can_share_an_id_with_an_unrelated_declaration() {
    // Prelude functions have declaration signatures but no MIR bodies.
    let offset = compile("empty.lang", "").definitions.signatures().len();
    let mut source = String::from("fn ordinary() -> i64 { 42 }\n");
    for n in 1..offset {
        source.push_str(&format!("fn filler_{n}() -> void {{}}\n"));
    }
    source
        .push_str("fn id<T>(x: T) -> T { move x }\nfn main() -> void { let _ = id(ordinary()); }");
    let program = compile("signatures.lang", &source);
    let def = program.definitions.value("ordinary").unwrap().def_id;
    let ordinary = program.definitions.signature_for(def).unwrap();
    let generic = program
        .bodies
        .iter()
        .find(|b| b.id == body_id(&program, "id"))
        .unwrap();
    assert_eq!(ordinary.id, generic.signature);
    assert!(ordinary.generics.is_empty());
    assert_eq!(
        program
            .signatures
            .get(generic.signature)
            .unwrap()
            .generic_params
            .len(),
        1
    );
    check_main(program, &AnalysisLimits::default()).unwrap();
}

fn prepare(
    program: &CompiledProgram,
    limits: SpecializationLimits,
) -> Result<SpecializationTable, PreparationError> {
    prepare_specializations(
        &program.bodies,
        &program.signatures,
        &program.types,
        &program.definitions,
        &[main_body(program)],
        limits,
    )
}

fn temp_source(name: &str, source: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "some_lang_specialization_{}_{}.lang",
        std::process::id(),
        name
    ));
    fs::write(&path, source).expect("write temporary source");
    path
}

#[test]
fn unchanged_recursion_is_admitted() {
    let program = compile(
        "unchanged.lang",
        "fn f<T>(x: T) -> void { f(move x); }\n\
         fn main() -> void { f(1); }\n",
    );
    let table = prepare(&program, SpecializationLimits::default()).expect("unchanged recursion");
    let f = body_id(&program, "f");
    assert_eq!(table.states(f).map(|states| states.len()), Some(1));
}

#[test]
fn mutual_unchanged_recursion_is_admitted() {
    let program = compile(
        "mutual.lang",
        "fn a<T>(x: T) -> void { b(move x); }\n\
         fn b<T>(x: T) -> void { a(move x); }\n\
         fn main() -> void { a(1); }\n",
    );
    let table = prepare(&program, SpecializationLimits::default()).expect("mutual recursion");
    let a = body_id(&program, "a");
    let b = body_id(&program, "b");
    assert_eq!(table.states(a).map(<[_]>::len), Some(1));
    assert_eq!(table.states(b).map(<[_]>::len), Some(1));
}

#[test]
fn finite_closed_substitution_is_admitted() {
    let program = compile(
        "closed.lang",
        "fn f<T>(x: T) -> void { f(7); }\n\
         fn main() -> void { f(true); }\n",
    );
    let table = prepare(&program, SpecializationLimits::default())
        .expect("a closed substitution stabilizes");
    let f = body_id(&program, "f");
    assert_eq!(table.states(f).map(|states| states.len()), Some(2));
}

#[test]
fn finite_argument_swap_is_admitted() {
    let program = compile(
        "swap.lang",
        "fn f<T, U>(x: T, y: U) -> void { f(move y, move x); }\n\
         fn main() -> void { f(1, true); }\n",
    );
    let table = prepare(&program, SpecializationLimits::default()).expect("finite swap");
    let f = body_id(&program, "f");
    assert_eq!(table.states(f).map(|states| states.len()), Some(2));
}

#[test]
fn a_wrapper_passed_to_a_discarded_parameter_stabilizes() {
    let program = compile(
        "discarded_parameter.lang",
        r#"
fn f<T, U>(x: T, unused: U, stop: bool) -> void {
    if (stop) { return; }
    f(1, (move x, 1), true);
}
fn main() -> void { f(false, 1, false); }
"#,
    );
    let table = prepare(&program, SpecializationLimits::default()).unwrap();
    assert_eq!(table.states(body_id(&program, "f")).unwrap().len(), 3);
    check_main(program, &AnalysisLimits::default()).unwrap();
}

#[test]
fn bounded_three_argument_rotation_stabilizes() {
    let program = compile(
        "rotate.lang",
        "fn f<T, U, V>(x: T, y: U, z: V) -> void { f(move z, move x, move y); }\n\
         fn main() -> void { f(1, true, 2); }\n",
    );
    let table = prepare(&program, SpecializationLimits::default()).expect("bounded rotation");
    let f = body_id(&program, "f");
    assert_eq!(table.states(f).map(|states| states.len()), Some(3));
    assert!(table
        .states(f)
        .expect("f states")
        .iter()
        .all(|state| state.depth >= 1 && state.size >= 3));
}

#[test]
fn array_growth_is_rejected_with_specialization_diagnostic() {
    let program = compile(
        "array_growth.lang",
        "fn f<T>(x: T) -> void {\n\
             let @a = array();\n\
             push(&mut a, move x);\n\
             f(move a);\n\
         }\n\
         fn main() -> void { f(1); }\n",
    );
    let error = prepare(&program, SpecializationLimits::default())
        .expect_err("Array<T> growth must be rejected");
    let PreparationError::Specialization(SpecializationError::ExpandingCycle {
        body,
        callee,
        call_site,
        span,
    }) = error
    else {
        panic!("expected an expanding-cycle diagnostic");
    };
    let f = body_id(&program, "f");
    assert_eq!(body, f);
    assert_eq!(callee, f);
    assert!(!span.is_synthetic(), "diagnostic must have a source span");
    let _ = call_site;
}

#[test]
fn box_indirection_is_admitted_when_layout_is_regular() {
    let program = compile(
        "box_growth.lang",
        "fn f<T>(x: T) -> void { f(boxed(move x)); }\n\
         fn main() -> void { f(1); }\n",
    );
    let table = prepare(&program, SpecializationLimits::default())
        .expect("Box is an opaque indirection boundary");
    let f = body_id(&program, "f");
    assert!(table.states(f).is_some_and(|states| states.len() >= 2));
}

#[test]
fn inline_recursive_struct_is_rejected() {
    let program = compile(
        "inline_recursion.lang",
        "struct Node { value: i64; next: Node; }\n\
         fn main() -> void { }\n",
    );
    let error = prepare(&program, SpecializationLimits::default())
        .expect_err("inline recursive struct must be rejected");
    let PreparationError::InlineLayoutRecursion {
        name, expanding, ..
    } = error
    else {
        panic!("expected an inline-layout diagnostic");
    };
    assert_eq!(name, "Node");
    assert!(
        !expanding,
        "an exact recursive layout repeat is not expanding"
    );
}

#[test]
fn boxed_recursive_struct_is_regular() {
    let program = compile(
        "boxed_recursion.lang",
        "struct Node { value: i64; next: Box<Node>; }\n\
         fn main() -> void { }\n",
    );
    prepare(&program, SpecializationLimits::default())
        .expect("recursive nominal data behind Box is regular");
}

#[test]
fn array_backed_recursive_struct_is_regular() {
    let program = compile(
        "array_recursion.lang",
        "struct Tree { children: Array<Tree>; }\n\
         fn main() -> void { }\n",
    );
    prepare(&program, SpecializationLimits::default())
        .expect("recursive nominal data behind an owned Array handle is regular");
}

#[test]
fn repeated_edges_share_the_same_specialization_state() {
    let calls = "read(&x);".repeat(128);
    let program = compile(
        "repeated.lang",
        &format!(
            "fn read<T>(x: T) -> void {{ drop x; }}
             fn repeat<T>(x: T) -> void {{ {calls} }}
             fn main() -> void {{ repeat(1); }}"
        ),
    );
    // The limit also covers the prelude's nominal layouts.
    let table = prepare(&program, SpecializationLimits::new(64)).unwrap();
    assert_eq!(table.body_count(), 3);
    assert_eq!(table.states(body_id(&program, "read")).unwrap().len(), 1);
}

#[test]
fn preparation_resource_limit_is_incomplete_not_regular() {
    let program = compile(
        "resource_limit.lang",
        "fn f<T>(x: T) -> void { f(move x); }\n\
         fn main() -> void { f(1); }\n",
    );
    let error = prepare(&program, SpecializationLimits::new(1))
        .expect_err("a one-state budget cannot admit main plus f");
    let PreparationError::Specialization(SpecializationError::ResourceLimit {
        observed,
        limit,
        ..
    }) = error
    else {
        panic!("expected a preparation resource-limit error");
    };
    assert_eq!(limit, 1);
    assert!(observed > limit);
}

#[test]
fn driver_maps_expanding_cycle_to_source_rejection() {
    let source = "fn f<T>(x: T) -> void {\n\
                      let @a = array();\n\
                      push(&mut a, move x);\n\
                      f(move a);\n\
                  }\n\
                  fn main() -> void { f(1); }\n";
    let program = compile("driver_expanding.lang", source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("check_main must reject the expanding cycle");
    assert!(diagnostics.iter().all(|diagnostic| !matches!(
        diagnostic.code,
        DiagnosticCode::Internal(InternalCode::InvariantViolation)
    )));
    assert!(diagnostics
        .iter()
        .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Type(_))));

    let path = temp_source("driver_expanding", source);
    let mut sources = SourceMap::new();
    let outcome = SomeLangDriver::new(
        &mut sources,
        ["check".to_owned(), path.to_string_lossy().into_owned()],
    )
    .run();
    let _ = fs::remove_file(&path);
    assert_eq!(outcome.code, EXIT_SOURCE_REJECTED);
    assert!(outcome.diagnostics.iter().all(|diagnostic| !matches!(
        diagnostic.code,
        DiagnosticCode::Internal(InternalCode::InvariantViolation)
    )));
}

#[test]
fn driver_maps_preparation_limit_to_resource_diagnostic() {
    let program = compile(
        "driver_limit.lang",
        "fn f<T>(x: T) -> void { f(move x); }\n\
         fn main() -> void { f(1); }\n",
    );
    let diagnostics =
        check_specializations(&program, main_body(&program), SpecializationLimits::new(1))
            .expect_err("one-state specialization budget must be incomplete");
    assert!(diagnostics.iter().any(|diagnostic| matches!(
        diagnostic.code,
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation)
    )));
    assert!(diagnostics.iter().all(|diagnostic| !matches!(
        diagnostic.code,
        DiagnosticCode::Internal(InternalCode::InvariantViolation)
    )));
}

#[test]
fn row_pipeline_still_checks_under_specialization_preparation() {
    let source = include_str!("../examples/row_pipeline.lang");
    let program = compile("examples/row_pipeline.lang", source);
    check_main(program, &AnalysisLimits::default())
        .expect("row_pipeline must still pass specialization preparation and analysis");
}
