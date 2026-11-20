use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::compile_source;
use some_lang::mir::{CallTarget, TerminatorKind, VerifyContext};
use some_lang::types::{interner::TypeInterner, prelude::Prelude};

#[test]
fn parallel_prelude_names_are_reserved_in_source_declarations() {
    let prelude = Prelude::new(&mut TypeInterner::new());
    for intrinsic in prelude
        .intrinsics
        .iter()
        .filter(|entry| entry.intrinsic_kind.is_parallel())
    {
        let name = intrinsic.name;
        let text = format!("fn {name}() -> void {{}} fn main() -> void {{}}");
        let errors = compile_source("reserved.lang", &text).expect_err(name);
        assert!(
            errors
                .iter()
                .any(|d| d.message == format!("value name `{name}` is reserved by the prelude")),
            "{errors:?}"
        );
    }
    for name in ["Atomic", "Task", "Claim", "Shared"] {
        let text = format!("struct {name} {{ value: i64; }} fn main() -> void {{}}");
        let errors = compile_source("reserved.lang", &text).expect_err(name);
        assert!(
            errors
                .iter()
                .any(|d| d.message == format!("type name `{name}` is reserved by the prelude")),
            "{errors:?}"
        );
    }
}

#[test]
fn parallel_apis_lower_through_registered_identities() {
    let source = r#"
fn main() -> void {
    let cell: Atomic<i64> = atomic(0);
    let old = atomic_fetch_add(&cell, 2);
    let exchanged = atomic_compare_exchange(&cell, old, 3);
    let worker = spawn(|| with (slot = &cell) atomic_load(slot));
    request_cancel(&worker);
    let value = join(move worker);
    let owner = shared(value);
    let other = retain(&owner);
    match (try_claim(&other)) {
        Option::Some(t) => { let @claim = move t; *claim_mut(&mut claim) = 42; publish(move claim); },
        Option::None => {},
    }
    release(move owner);
}
"#;
    let program = compile_source("parallel.lang", source).expect("parallel operations lower");
    let targets: Vec<_> = program
        .bodies
        .iter()
        .flat_map(|body| body.iter_blocks())
        .filter_map(|(_, block)| match &block.terminator.kind {
            TerminatorKind::Call { target, .. } => Some(target),
            _ => None,
        })
        .collect();
    assert!(targets.contains(&&CallTarget::Spawn));
    assert!(targets.contains(&&CallTarget::Join));
}

#[test]
fn invalid_parallel_operands_are_source_type_errors() {
    for src in [
        "fn main() -> void { let a = atomic(1.0); }",
        "fn main() -> void { let a = atomic(true); let x = atomic_fetch_add(&a, true); }",
        "fn bad(a: Atomic<f32>) -> void {} fn main() -> void {}",
        "fn main() -> void { let a = spawn(|x: i64| x); }",
        "fn main() -> void { let a = join(123); }",
    ] {
        let errors = compile_source("invalid.lang", src).expect_err(src);
        assert!(
            errors
                .iter()
                .any(|e| matches!(e.code, DiagnosticCode::Type(_))),
            "{src}: {errors:?}"
        );
        assert!(
            errors
                .iter()
                .all(|e| !matches!(e.code, DiagnosticCode::Internal(_))),
            "{src}: {errors:?}"
        );
    }
}

#[test]
fn verifier_rejects_wrong_task_result_and_atomic_instantiation() {
    let src =
        "fn main() -> void { let a = atomic(1); let h = spawn(|| 10); let x = join(move h); }";
    let mut program = compile_source("forged.lang", src).unwrap();
    let wrong = program.types.f64();
    let atomic = program
        .definitions
        .value("atomic")
        .unwrap()
        .intrinsic
        .unwrap();
    for body in &mut program.bodies {
        for (_, block) in body.blocks.iter_mut() {
            if let TerminatorKind::Call {
                target,
                type_arguments,
                ..
            } = &mut block.terminator.kind
            {
                if *target == CallTarget::Join || *target == CallTarget::Intrinsic(atomic) {
                    type_arguments[0] = wrong;
                }
            }
        }
    }
    let issues = VerifyContext::new(&program.signatures)
        .with_types(&program.types)
        .with_definitions(&program.definitions)
        .verify_bodies(&program.bodies);
    assert!(
        issues
            .iter()
            .any(|d| d.message.contains("invalid result type for join")),
        "{issues:?}"
    );
    assert!(
        issues
            .iter()
            .any(|d| d.message.contains("invalid scalar type for atomic")),
        "{issues:?}"
    );
}
