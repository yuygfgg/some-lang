//! Exercise assertion lowering and execution independently of proof checking.

#[path = "support/program.rs"]
pub mod program;

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{analyze_function, build_runtime_program, compile_source, CompiledProgram};
use some_lang::ids::{LocalId, ProofSiteId};
use some_lang::mir::{Operand, OperationKind, ProofKind, TypedBody, VerifyContext};
use some_lang::runtime::{
    AbortReasonKind, ExecutionLimits, ExecutionOutcome, Machine, ObservedValue,
};
use some_lang::types::IntType;

fn compile(source: &str) -> CompiledProgram {
    program::compile("assert.lang", source)
}

fn body(program: &CompiledProgram) -> &TypedBody {
    let id = program::body_id(program, "test");
    program.bodies.iter().find(|b| b.id == id).unwrap()
}

fn execute(program: &CompiledProgram) -> ExecutionOutcome {
    let entry = program.entry_value("test").unwrap().def_id;
    analyze_function(program, entry, &AnalysisLimits::default()).unwrap();
    let runtime = build_runtime_program(program);
    Machine::new(&runtime, ExecutionLimits::unlimited()).execute(body(program).id)
}

#[test]
fn markers_are_statements_and_assertions_need_one_boolean() {
    let program = compile("fn test() -> void { #ok assert true; }");
    assert_eq!(program::returned(execute(&program)), ObservedValue::Unit);
    for source in [
        "fn test() -> void { #ok assert; }",
        "fn test() -> void { #ok assert true, false; }",
        "fn test() -> void { #ok assert 1; }",
        "fn test(x: i64) -> void { #ok assert x; }",
        "fn test() -> void { #ok assert true }",
        "fn test() -> void { #ok(true); }",
        "fn test() -> void { #ok; #ok; }",
        "fn test() -> void { requires(true); }",
        "fn test() -> void requires() {}",
        "fn test(x: usize) -> void requires(x) {}",
        "fn test() -> void requires(missing) {}",
        "fn test() -> void { #ok assert #nested assert true; }",
        "fn test() -> bool { #ok assert true; }",
        "fn test() -> void { #ok assert missing; }",
        "fn test() -> void { let x = #ok; }",
    ] {
        let errors = compile_source("assert.lang", source).expect_err(source);
        assert!(
            errors
                .iter()
                .all(|e| !matches!(e.code, DiagnosticCode::Internal(_))),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn former_proof_keywords_are_ordinary_names() {
    for (name, params, args) in [
        ("proof_assert", "b: bool", "true"),
        ("local_assert", "b: bool", "true"),
        ("proof_reach", "", ""),
        ("local_reach", "", ""),
    ] {
        let source = format!("fn test() -> void {{ {name}({args}); }}");
        assert!(compile_source("removed.lang", &source).is_err());
        let program = compile(&format!("fn {name}({params}) -> void {{}} {source}"));
        assert!(body(&program).iter_blocks().all(|(_, block)| block
            .operations
            .iter()
            .all(|op| !matches!(op.kind, OperationKind::ProofStart { .. }))));
    }
}

#[test]
fn requirements_run_once_in_order_before_the_body() {
    let program = compile(
        r#"
        fn checked(@n: i64) -> i64
            requires({ n += 1; true })
            requires(n == 1)
        {
            #ok assert n == 1;
            #done;
            n
        }
        fn test() -> i64 {
            let n = checked(0);
            #start;
            n
        }
        "#,
    );
    assert_eq!(
        program::returned(execute(&program)),
        ObservedValue::Integer {
            ty: IntType::I64,
            bits: 1
        }
    );
}

#[test]
fn bare_markers_survive_early_return_without_boolean_checks() {
    let program = compile("fn test() -> void { return; #start; #done; }");
    let mut sites = Vec::new();
    for (_, block) in body(&program).iter_blocks() {
        for op in &block.operations {
            match op.kind {
                OperationKind::ProofStart { site, kind } => sites.push((site.index(), kind)),
                OperationKind::ProofAssert { .. } => panic!("unexpected condition"),
                _ => (),
            }
        }
    }
    sites.sort();
    assert_eq!(sites, [(0, ProofKind::Marker), (1, ProofKind::Marker)]);
    assert_eq!(program::returned(execute(&program)), ObservedValue::Unit);
}

#[test]
fn effects_short_circuiting_and_nested_checks_run_once_per_visit() {
    let program = compile(
        r#"
        fn bump(x: &mut i64) -> bool { *x += 1; true }
        fn test() -> i64 {
            let @count = 0;
            for (i in 0..3) {
                #step assert {
                    #before assert count == i;
                    bump(&mut count) || bump(&mut count)
                };
            }
            count
        }
    "#,
    );
    let root = body(&program);
    let mut sites = Vec::new();
    for (_, block) in root.iter_blocks() {
        for op in &block.operations {
            if let OperationKind::ProofStart { site, .. } = op.kind {
                sites.push((
                    site.index(),
                    program.sources.span_text(op.source.primary).unwrap(),
                ));
            }
        }
    }
    sites.sort();
    assert_eq!(sites.len(), 2);
    assert!(sites[0].0 == 0 && sites[0].1.starts_with("#step assert {"));
    assert_eq!(sites[1], (1, "#before assert count == i"));
    assert_eq!(
        program::returned(execute(&program)),
        ObservedValue::Integer {
            ty: IntType::I64,
            bits: 3
        }
    );
}

#[test]
fn a_failed_check_has_its_own_reason_and_source() {
    for (source, expected) in [
        (
            "fn test() -> void { #ok assert 2 < 1; abort(); }",
            "#ok assert 2 < 1",
        ),
        (
            "fn test() -> void { #ok assert false; abort(); }",
            "#ok assert false",
        ),
        (
            "fn test() -> void requires(false) requires(abort()) {}",
            "requires(false)",
        ),
    ] {
        let program = compile(source);
        let ExecutionOutcome::Aborted { reason, span, .. } = execute(&program) else {
            panic!("a false assertion must stop execution")
        };
        assert_eq!(reason.kind, AbortReasonKind::ProofAssertion);
        assert_eq!(program.sources.span_text(span), Some(expected));
    }
}

#[test]
fn an_aborting_condition_preserves_the_original_failure() {
    let program = compile("fn test() -> void { #ok assert abort(); }");
    assert!(body(&program).iter_blocks().any(|(_, block)| block
        .operations
        .iter()
        .any(|op| matches!(op.kind, OperationKind::ProofStart { .. }))));
    let ExecutionOutcome::Aborted { reason, .. } = execute(&program) else {
        panic!("the condition must run")
    };
    assert_eq!(reason.kind, AbortReasonKind::SourceAbort);
}

#[test]
fn unreachable_branches_keep_their_types_and_sites_without_running() {
    for statements in [
        "return; #ok assert false;",
        "if (abort()) { #ok assert false; }",
        "if (abort()) {} else { #ok assert false; }",
        "if (abort() && { #ok assert false; true }) {}",
        "while (abort()) { #ok assert false; }",
        "for (i in abort()..2) { #ok assert false; }",
        "for (i in 0..abort()) { #ok assert false; }",
        "for (i in abort()..abort()) { #ok assert false; }",
        "for (i in abort()) { #ok assert false; }",
        "for ((i, j) in abort()) { #ok assert false; }",
        "match (abort()) { _ => { #ok assert false; }, }",
        "let _ = match (abort()) { _ => { #ok assert false; 1 }, };",
        "match (abort()) { true => { #ok assert false; }, false => {}, }",
        "match (abort()) { 42 => { #ok assert false; }, _ => {}, }",
        "match (abort()) { Option::Some(42) => { #ok assert false; }, Option::None => {}, _ => {}, }",
        "(abort())({ #ok assert false; });",
        "let _ = abort()[{ #ok assert false; 0 }];",
        "let _ = &abort()[{ #ok assert false; 0 }..];",
        "let a = [1, 2]; let _ = &a[abort()..{ #ok assert false; 1 }];",
        "let @a = [1, 2]; a[abort()] = { #ok assert false; 1 };",
        "let _ = || with (x = abort(), y = { #ok assert false; }) {};",
        "let _ = || with (x = abort()) { #ok assert false; };",
    ] {
        let source = format!("fn test() -> void {{ {statements} }}");
        let program = compile(&source);
        let operations = program
            .bodies
            .iter()
            .flat_map(|body| body.iter_blocks())
            .flat_map(|(_, block)| &block.operations);
        let mut starts = 0;
        let mut checks = 0;
        for op in operations {
            match op.kind {
                OperationKind::ProofStart { .. } => starts += 1,
                OperationKind::ProofAssert { .. } => checks += 1,
                _ => {}
            }
        }
        assert_eq!((starts, checks), (1, 1), "{source}");
        match execute(&program) {
            ExecutionOutcome::Returned { .. } if statements.starts_with("return") => {}
            ExecutionOutcome::Aborted { reason, .. } => {
                assert_eq!(reason.kind, AbortReasonKind::SourceAbort, "{source}");
            }
            other => panic!("{source}: {other:?}"),
        }
        let invalid = source.replace("#ok assert false", "#ok assert 0");
        let errors = compile_source("assert.lang", &invalid).expect_err(&invalid);
        assert!(
            errors
                .iter()
                .any(|e| matches!(e.code, DiagnosticCode::Type(_))),
            "{invalid}: {errors:?}"
        );
    }
}

#[test]
fn a_diverging_projection_does_not_repeat_its_inner_index() {
    let program = compile(
        r#"
        fn test() -> void {
            let a = [[1, 2], [3, 4]];
            let _ = a[{ #outer assert true; abort() }][{ #inner assert false; 0 }];
        }
    "#,
    );
    let starts: Vec<_> = body(&program)
        .iter_blocks()
        .flat_map(|(_, block)| &block.operations)
        .filter_map(|op| match op.kind {
            OperationKind::ProofStart { site, .. } => Some((
                site.index(),
                program.sources.span_text(op.source.primary).unwrap(),
            )),
            _ => None,
        })
        .collect();
    assert_eq!(
        starts,
        [(0, "#outer assert true"), (1, "#inner assert false")]
    );
    let ExecutionOutcome::Aborted { reason, .. } = execute(&program) else {
        panic!("the first index must abort")
    };
    assert_eq!(reason.kind, AbortReasonKind::SourceAbort);
}

#[test]
fn a_dead_break_cannot_turn_a_diverging_loop_into_a_void_result() {
    let program =
        compile("fn test() -> i64 { while (true) { return 9; #ok assert false; break; } }");
    assert_eq!(
        program::returned(execute(&program)),
        ObservedValue::Integer {
            ty: IntType::I64,
            bits: 9
        }
    );
    let program =
        compile("fn test() -> i64 { while (true) { if (abort()) { #ok assert false; break; } } }");
    let ExecutionOutcome::Aborted { reason, .. } = execute(&program) else {
        panic!("the original guard must abort")
    };
    assert_eq!(reason.kind, AbortReasonKind::SourceAbort);
}

#[test]
fn ownership_checks_apply_inside_and_after_the_condition() {
    for source in [
        "fn test() -> void { let @ready: bool; #ok assert ready; }",
        "fn test() -> void { let a = boxed(5); #ok assert { let b = move a; *b == 5 }; let _ = *a; }",
    ] {
        let program = compile(source);
        let entry = program.entry_value("test").unwrap().def_id;
        let errors = analyze_function(&program, entry, &AnalysisLimits::default()).unwrap_err();
        program::assert_capability("assert.lang", &errors);
    }
}

#[test]
fn the_verifier_checks_identity_order_and_type() {
    let program = compile("fn test(x: i64) -> void { #ok assert x == 0; }");
    let original = body(&program);
    let verifier = VerifyContext::new(&program.signatures)
        .with_constants(&program.constants)
        .with_types(&program.types);
    assert!(verifier.verify_body(original).is_empty());
    let rejects = |edit: fn(&mut Vec<some_lang::mir::Operation>, usize, usize), message: &str| {
        let mut copy = original.clone();
        let ops = &mut copy.blocks[copy.entry].operations;
        let start = ops
            .iter()
            .position(|op| matches!(op.kind, OperationKind::ProofStart { .. }))
            .unwrap();
        let end = ops
            .iter()
            .position(|op| matches!(op.kind, OperationKind::ProofAssert { .. }))
            .unwrap();
        edit(ops, start, end);
        let errors = verifier.verify_body(&copy);
        assert!(
            errors.iter().any(|e| e.message.contains(message)),
            "{errors:?}"
        );
    };
    rejects(|ops, start, end| ops.swap(start, end), "bypass");
    rejects(
        |ops, start, _| ops.push(ops[start].clone()),
        "duplicate marker",
    );
    rejects(
        |ops, start, _| {
            ops[start].kind = OperationKind::ProofStart {
                site: ProofSiteId::from_u32(99),
                kind: ProofKind::Assert,
            }
        },
        "missing start",
    );
    rejects(
        |ops, start, _| {
            ops[start].kind = OperationKind::ProofStart {
                site: ProofSiteId::from_u32(0),
                kind: ProofKind::Marker,
            }
        },
        "cannot have a condition",
    );
    rejects(
        |ops, _, end| {
            ops[end].kind = OperationKind::ProofAssert {
                site: ProofSiteId::from_u32(0),
                condition: Operand::Local(LocalId::from_u32(0)),
            }
        },
        "condition is not Boolean",
    );
}

#[test]
fn a_short_circuit_path_cannot_bypass_the_start() {
    let program = compile("fn test(x: bool) -> void { #ok assert x && true; }");
    let mut invalid = body(&program).clone();
    let first = &mut invalid.blocks[invalid.entry];
    let some_lang::mir::TerminatorKind::Branch { then_block, .. } = first.terminator.kind else {
        panic!("expected a short-circuit branch")
    };
    let index = first
        .operations
        .iter()
        .position(|op| matches!(op.kind, OperationKind::ProofStart { .. }))
        .unwrap();
    let start = first.operations.remove(index);
    invalid.blocks[then_block].operations.insert(0, start);
    let errors = VerifyContext::new(&program.signatures)
        .with_constants(&program.constants)
        .with_types(&program.types)
        .verify_body(&invalid);
    assert!(
        errors.iter().any(|e| e.message.contains("bypass")),
        "{errors:?}"
    );
}
