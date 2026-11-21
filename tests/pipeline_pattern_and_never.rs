//! Regression tests for the frontend/type/pattern/lowering/finalization audit.
//!
//! These tests pin the soundness fixes: refutable payload patterns cannot make
//! an unresolved match exhaustive, zero-capture closures use ordinary copy
//! rules, resume receivers require real moves/borrows, and finalization records
//! recovery instead of silently fabricating types or skipping verification.

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{check_main, compile_mir_test_source, CompiledProgram};
use some_lang::frontend::parse_source;
use some_lang::ids::{BlockId, TypeVarId};
use some_lang::mir::body::{AggregateKind, OperationKind, Terminator, TerminatorKind, TypedBody};
use some_lang::mir::draft::{DraftOpKind, UnresolvedOp};
use some_lang::mir::finalize::{DiagnosticOrigin, FinalizeOutput, VerificationStatus};
use some_lang::mir::{finalize_program, lower_program, ConstantPool, LowerOutput, SignatureTable};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::infer::TypeTerm;
use some_lang::types::{RefMode, TypeInterner};

struct Lowered {
    output: LowerOutput,
    definitions: Definitions,
    types: TypeInterner,
}

struct Finalized {
    output: FinalizeOutput,
}

fn parse_and_collect(text: &str) -> (some_lang::frontend::ast::File, Definitions, TypeInterner) {
    let mut sources = SourceMap::new();
    let file = sources.add_file("audit.lang", text).expect("source file");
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

fn lower(text: &str) -> Lowered {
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
    Lowered {
        output,
        definitions,
        types,
    }
}

fn finalize(lowered: Lowered) -> Finalized {
    assert!(
        lowered.output.diagnostics.is_empty(),
        "unexpected lowering diagnostics: {:?}",
        lowered.output.diagnostics
    );
    let mut types = lowered.types;
    let output = finalize_program(lowered.output.program, &mut types, &lowered.definitions);
    Finalized { output }
}

fn body_by_name<'a>(program: &'a CompiledProgram, name: &str) -> &'a TypedBody {
    let def = program
        .definitions
        .value(name)
        .unwrap_or_else(|| panic!("missing value {name}"))
        .def_id;
    let id = *program
        .body_of
        .get(&def)
        .unwrap_or_else(|| panic!("missing body for {name}"));
    program
        .bodies
        .iter()
        .find(|body| body.id == id)
        .unwrap_or_else(|| panic!("missing typed body {id}"))
}

fn has_message(diagnostics: &[some_lang::diagnostic::Diagnostic], needle: &str) -> bool {
    diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message.contains(needle))
}

#[test]
fn iteration_items_check_the_whole_pattern() {
    for (setup, pattern, iter) in [
        ("", "()", "0..3"),
        ("let a = [(1, 2)];", "(x,)", "move a"),
        ("let a = [(1, 2)];", "(x, y, z)", "&a"),
        ("let @g = pairs();", "((x,), y)", "&mut g"),
    ] {
        let source = format!(
            "gen pairs() -> ((i64, i64), i64) {{ yield ((1, 2), 3); }}
             fn main() -> void {{ {setup} for ({pattern} in {iter}) {{}} }}"
        );
        let errors = compile_mir_test_source("items.lang", &source).expect_err("incompatible item shape");
        assert!(
            has_message(&errors, "tuple pattern does not match"),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn inferred_destructuring_constrains_tuple_arity() {
    let source = |argument: &str| {
        format!(
            "fn main() -> void {{
            let first = |pair| {{ let (x, _) = move pair; x }};
            print_i64(first({argument}));
        }}"
        )
    };
    compile_mir_test_source("pair.lang", &source("(1, 2)")).expect("exact pair");
    let errors = compile_mir_test_source("triple.lang", &source("(1, 2, 3)")).expect_err("wrong arity");
    assert!(
        errors
            .iter()
            .all(|e| matches!(e.code, DiagnosticCode::Type(_))),
        "{errors:?}"
    );
}

#[test]
fn a_read_of_never_has_no_normal_successor() {
    for expr in [
        "match (x) { _ => 1 }",
        "if (x) { 1 } else { 2 }",
        "(x, 3)",
        "[x, 3]",
        "sink(x)",
        "x == x",
        "s.value",
    ] {
        let source = format!(
            "struct S {{ value: never; }}
             fn sink(n: i64) -> i64 {{ n }}
             fn f(x: never, s: S) -> i64 {{ {expr} }}
             fn main() -> void {{}}"
        );
        compile_mir_test_source("never_read.lang", &source)
            .unwrap_or_else(|errors| panic!("{expr}: {errors:?}"));
    }
    for range in ["abort()..1", "0..abort()"] {
        let source =
            format!("fn f() -> never {{ for (_ in {range}) {{}} }} fn main() -> void {{}}");
        compile_mir_test_source("range.lang", &source).expect("diverging range bound");
    }
}

#[test]
fn refutable_closure_match_payload_is_not_exhaustive() {
    let source = "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let f = |x| match (x) {\n\
                 Maybe::Some(5) => 1,\n\
                 Maybe::None => 0,\n\
             };\n\
         }\n";
    let diagnostics = compile_mir_test_source("audit.lang", source)
        .expect_err("Some(5) does not cover every Some payload");
    assert!(
        has_message(&diagnostics, "non-exhaustive match"),
        "{diagnostics:?}"
    );

    let annotated = "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let f = |x: Maybe| match (x) {\n\
                 Maybe::Some(5) => 1,\n\
                 Maybe::None => 0,\n\
             };\n\
         }\n";
    let diagnostics = compile_mir_test_source("audit.lang", annotated)
        .expect_err("the full usefulness matrix rejects a refutable payload");
    assert!(
        has_message(&diagnostics, "non-exhaustive match"),
        "{diagnostics:?}"
    );
}

#[test]
fn irrefutable_closure_match_payloads_still_prove_coverage() {
    let wildcard = "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let f = |x| match (x) {\n\
                 Maybe::Some(_) => 1,\n\
                 Maybe::None => 0,\n\
             };\n\
         }\n";
    compile_mir_test_source("audit.lang", wildcard)
        .unwrap_or_else(|diagnostics| panic!("payload wildcard is exhaustive: {diagnostics:?}"));

    let finite = "enum E { A(bool), B }\n\
         fn main() -> void {\n\
             let f = |x: E| match (x) {\n\
                 E::A(true) => 1,\n\
                 E::A(false) => 2,\n\
                 E::B => 0,\n\
             };\n\
         }\n";
    compile_mir_test_source("audit.lang", finite)
        .unwrap_or_else(|diagnostics| panic!("full bool coverage is exhaustive: {diagnostics:?}"));
}

#[test]
fn zero_capture_closure_read_uses_the_ordinary_copy_path() {
    let source = "fn main() -> void {\n\
             let f = || 1;\n\
             let g = f;\n\
             let x = g();\n\
         }\n";
    let program = compile_mir_test_source("audit.lang", source)
        .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}"));
    let main = body_by_name(&program, "main");
    let constructs = main
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter(|operation| {
            matches!(
                operation.kind,
                OperationKind::Construct {
                    kind: AggregateKind::ClosureEnvironment { .. },
                    ..
                }
            )
        })
        .count();
    assert_eq!(
        constructs, 1,
        "only closure creation builds an environment; the read must copy"
    );
    assert!(
        main.iter_blocks()
            .flat_map(|(_, block)| block.operations.iter())
            .any(|operation| matches!(operation.kind, OperationKind::Copy { .. })),
        "copying a zero-capture closure is an ordinary Copy operation"
    );
}

#[test]
fn explicit_move_then_reuse_of_a_zero_capture_closure_is_rejected() {
    let source = "fn main() -> void {\n\
             let f = || 1;\n\
             let g = move f;\n\
             let h = f;\n\
             drop g;\n\
             drop h;\n\
         }\n";
    let program = compile_mir_test_source("audit.lang", source)
        .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}"));
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("reading f after `move f` must violate the affine move rule");
    assert!(
        !diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "{diagnostics:?}"
    );
}

#[test]
fn next_requires_an_exclusive_borrow_and_accepts_boxed_frames() {
    let counter = "gen counter() -> i64 { yield 1; }\n";
    let bare = format!(
        "{counter}fn main() -> void {{\n\
             let g = counter();\n\
             let a = next(g);\n\
             drop a;\n\
         }}\n"
    );
    let diagnostics = compile_mir_test_source("audit.lang", &bare)
        .expect_err("bare owned-frame resume must not hide an implicit move");
    assert!(
        has_message(&diagnostics, "receiver type"),
        "{diagnostics:?}"
    );

    let boxed = format!(
        "{counter}fn main() -> void {{\n\
             let @source = boxed(counter());\n\
             let a = next(&mut *source);\n\
             drop a;\n\
         }}\n"
    );
    let program = compile_mir_test_source("audit.lang", &boxed)
        .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}"));
    let main = body_by_name(&program, "main");
    let borrows: Vec<_> = main
        .iter_blocks()
        .flat_map(|(_, block)| block.operations.iter())
        .filter(|operation| {
            matches!(
                operation.kind,
                OperationKind::Borrow {
                    mode: RefMode::Exclusive,
                    ..
                }
            )
        })
        .collect();
    assert_eq!(
        borrows.len(),
        1,
        "boxed resume must expose a real exclusive borrow to analysis"
    );
}

#[test]
fn unresolved_requests_and_void_substitutions_are_recorded_and_skip_verification() {
    let mut lowered = lower(
        "fn main() -> void {\n\
             let x: i64 = 1;\n\
             let y: i64 = x;\n\
         }\n",
    );
    assert!(
        lowered.output.diagnostics.is_empty(),
        "{:?}",
        lowered.output.diagnostics
    );
    let unbound = TypeTerm::Var(TypeVarId::from_u32(9999));
    for body in &mut lowered.output.program.bodies {
        for (_, declaration) in body.locals.iter_mut() {
            declaration.ty = unbound.clone();
        }
        for (_, block) in body.blocks.iter_mut() {
            for operation in &mut block.operations {
                if let DraftOpKind::Unresolved(UnresolvedOp::ReadPlace { result_ty, .. }) =
                    &mut operation.kind
                {
                    *result_ty = unbound.clone();
                }
            }
        }
    }
    for requests in &mut lowered.output.program.requests {
        requests.sites.clear();
        std::sync::Arc::make_mut(&mut requests.inference)
            .resolved_requests
            .clear();
    }

    let finalized = finalize(lowered);
    assert!(
        !finalized.output.recovery.unresolved_requests.is_empty(),
        "unresolved requests are recorded structurally"
    );
    assert!(
        !finalized.output.recovery.void_substitutions.is_empty(),
        "void substitutions are recorded structurally"
    );
    assert_eq!(
        finalized.output.verification,
        VerificationStatus::SkippedRecoveryOnly
    );
    assert!(
        finalized
            .output
            .diagnostic_origins
            .iter()
            .all(|origin| *origin == DiagnosticOrigin::Recovery),
        "{:?}",
        finalized.output.diagnostic_origins
    );
}

#[test]
fn source_errors_do_not_erase_invariant_violations() {
    let mut lowered = lower(
        "fn main() -> void {\n\
             let a: Array<i64> = [1];\n\
             let b = a;\n\
         }\n",
    );
    assert!(
        lowered.output.diagnostics.is_empty(),
        "{:?}",
        lowered.output.diagnostics
    );
    // Corrupt one CFG edge after lowering while also keeping a real source
    // rejection (`b = a` needs an explicit move). Verification must still run
    // and its invariant diagnosis must remain present.
    if let Some(body) = lowered.output.program.bodies.first_mut() {
        let first_block = body.blocks.iter().next().map(|(block_id, _)| block_id);
        if let Some(block_id) = first_block {
            if let Some(block) = body.blocks.get_mut(block_id) {
                block.terminator = Terminator::new(
                    block.terminator.source,
                    TerminatorKind::Goto(BlockId::from_u32(9999)),
                );
            }
        }
    }

    let finalized = finalize(lowered);
    assert_eq!(finalized.output.verification, VerificationStatus::Ran);
    assert!(
        finalized
            .output
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("move required")),
        "{:?}",
        finalized.output.diagnostics
    );
    assert!(
        finalized
            .output
            .diagnostics
            .iter()
            .any(|diagnostic| matches!(
                diagnostic.code,
                DiagnosticCode::Internal(some_lang::diagnostic::InternalCode::InvariantViolation)
            )),
        "an InvariantViolation must survive alongside a source error: {:?}",
        finalized.output.diagnostics
    );
    assert!(
        finalized
            .output
            .diagnostic_origins
            .contains(&DiagnosticOrigin::Internal),
        "{:?}",
        finalized.output.diagnostic_origins
    );
}
