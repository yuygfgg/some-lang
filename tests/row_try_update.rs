//! Regression coverage for the generic `try_update` pattern from the row
//! pipeline: move the referent out, run a callable transform, then restore the
//! referent on both the `Ok` and `Err` paths.
//!
//! The positive cases require a generic `T` to remain a whole-move resource
//! even when a particular instantiation such as `i64` is copyable. The negative
//! cases require the analysis to keep the referent vacancy visible across the
//! callable boundary, so a missing or illegal restoration is still rejected.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_mir_test_source, CompiledProgram};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source).unwrap_or_else(|diagnostics| {
        panic!("expected `{name}` to compile, got {diagnostics:?}");
    })
}

fn accepted(name: &str, source: &str) {
    let program = compile(name, source);
    if let Err(diagnostics) = check_main(program, &AnalysisLimits::default()) {
        panic!("expected `{name}` to be accepted, got {diagnostics:?}");
    }
}

fn rejected(name: &str, source: &str) -> Vec<Diagnostic> {
    let program = compile(name, source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected `{name}` to fail with a capability rejection, got {diagnostics:?}"
    );
    diagnostics
}

fn generic_try_update() -> &'static str {
    r#"
enum E { Bad }

fn try_update<T, E>(
    target: &mut T,
    @transform: fn(T) -> Result<T, (T, E)>,
) -> Result<void, E> {
    let old = move *target;
    match (transform(move old)) {
        Result::Ok(next) => {
            *target = move next;
            Result::Ok(())
        },
        Result::Err((restored, error)) => {
            *target = move restored;
            Result::Err(move error)
        },
    }
}
"#
}

#[test]
fn generic_try_update_accepts_ok_and_err_closure_paths() {
    let source = format!(
        "{}\n\
         fn update_ok(x: &mut i64, bias: i64) -> Result<void, E> {{\n\
             try_update(&mut *x, |old: i64| with (bias = bias) {{\n\
                 if (bias < 0) {{\n\
                     Result::Err((move old, E::Bad))\n\
                 }} else {{\n\
                     let @next = move old;\n\
                     next += bias;\n\
                     Result::Ok(move next)\n\
                 }}\n\
             }})?;\n\
             Result::Ok(())\n\
         }}\n\
         fn update_err(x: &mut i64, bias: i64) -> Result<void, E> {{\n\
             try_update(&mut *x, |old: i64| with (bias = bias) {{\n\
                 if (bias < 0) {{\n\
                     Result::Err((move old, E::Bad))\n\
                 }} else {{\n\
                     let @next = move old;\n\
                     next += bias;\n\
                     Result::Ok(move next)\n\
                 }}\n\
             }})?;\n\
             Result::Ok(())\n\
         }}\n\
         fn main() -> void {{\n\
             let @x: i64 = 1;\n\
             match (update_ok(&mut x, 2)) {{\n\
                 Result::Ok(()) => {{ }},\n\
                 Result::Err(E::Bad) => {{ abort(); }},\n\
             }}\n\
             match (update_err(&mut x, -1)) {{\n\
                 Result::Ok(()) => {{ abort(); }},\n\
                 Result::Err(E::Bad) => {{ }},\n\
             }}\n\
         }}\n",
        generic_try_update()
    );
    accepted("row_try_update_ok_err.lang", &source);
}

#[test]
fn generic_closure_transform_over_record_is_accepted() {
    let source = format!(
        "{}\n\
         struct Plan {{ bias: i64; gain: i64; }}\n\
         fn main() -> void {{\n\
             let @plan = Plan {{ bias: 0, gain: 2 }};\n\
             match (try_update(&mut plan, |old: Plan| with (bias = 10) {{\n\
                 if (bias < 0) {{\n\
                     Result::Err((move old, E::Bad))\n\
                 }} else {{\n\
                     let @next = move old;\n\
                     next.bias = bias;\n\
                     Result::Ok(move next)\n\
                 }}\n\
             }})) {{\n\
                 Result::Ok(()) => {{ }},\n\
                 Result::Err(E::Bad) => {{ abort(); }},\n\
             }}\n\
         }}\n",
        generic_try_update()
    );
    accepted("row_try_update_record_closure.lang", &source);
}

#[test]
fn missing_err_restore_leaves_the_referent_vacant_and_is_rejected() {
    let source = r#"
enum E { Bad }

fn try_update_no_restore<T, E>(
    target: &mut T,
    @transform: fn(T) -> Result<T, (T, E)>,
) -> Result<void, E> {
    let old = move *target;
    match (transform(move old)) {
        Result::Ok(next) => {
            *target = move next;
            Result::Ok(())
        },
        Result::Err((restored, error)) => {
            drop restored;
            Result::Err(move error)
        },
    }
}

fn main() -> void {
    let @x: i64 = 1;
    let r = try_update_no_restore(&mut x, |old: i64| with (bias = -1) {
        if (bias < 0) {
            Result::Err((move old, E::Bad))
        } else {
            Result::Ok(move old)
        }
    });
    drop r;
}
"#;
    let diagnostics = rejected("row_try_update_missing_restore.lang", source);
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("restoring the borrowed target")),
        "expected the missing restoration to reject the borrowed target: {diagnostics:?}"
    );
}

#[test]
fn restore_after_losing_the_exclusive_reference_is_rejected() {
    let source = r#"
enum E { Bad }

fn try_update_lost<T, E>(
    target: &mut T,
    @transform: fn(T) -> Result<T, (T, E)>,
) -> Result<void, E> {
    let old = move *target;
    drop target;
    match (transform(move old)) {
        Result::Ok(next) => {
            *target = move next;
            Result::Ok(())
        },
        Result::Err((restored, error)) => {
            *target = move restored;
            Result::Err(move error)
        },
    }
}

fn main() -> void {
    let @x: i64 = 1;
    let r = try_update_lost(&mut x, |old: i64| with (bias = -1) {
        if (bias < 0) {
            Result::Err((move old, E::Bad))
        } else {
            Result::Ok(move old)
        }
    });
    drop r;
}
"#;
    rejected("row_try_update_lost_loan.lang", source);
}

#[test]
fn external_surviving_loan_blocks_moving_out_of_the_referent() {
    let source = r#"
fn move_while_reborrowed(target: &mut i64) -> void {
    let alias = &mut *target;
    let old = move *target;
    drop old;
    drop alias;
}

fn main() -> void {
    let @x: i64 = 1;
    move_while_reborrowed(&mut x);
}
"#;
    rejected("row_try_update_external_loan.lang", source);
}

#[test]
fn no_stale_pre_update_full_survives_the_transform_call() {
    let source = r#"
fn double_take<T>(target: &mut T, @take: fn(T) -> T) -> T {
    let first = move *target;
    let updated = take(move first);
    let second = move *target;
    drop second;
    move updated
}

fn main() -> void {
    let @x: i64 = 1;
    let y = double_take(&mut x, |v: i64| with (bias = 1) { v + bias });
    drop y;
}
"#;
    let diagnostics = rejected("row_try_update_stale_full.lang", source);
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("move requires an initialized value")),
        "expected the second move from the still-vacant referent to be Bad: {diagnostics:?}"
    );
}
