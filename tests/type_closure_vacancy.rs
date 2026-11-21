//! Cross-cutting regressions for closure match sinks and vacancy contracts.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn rejects(name: &str, source: &str) {
    let diagnostics = compile_mir_test_source(name, source).expect_err("expected a source rejection");
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| !matches!(diagnostic.code, DiagnosticCode::Internal(_))),
        "{diagnostics:?}"
    );
}

fn accepts(name: &str, source: &str) {
    let program = compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"));
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
}

fn run_main(name: &str, source: &str) -> Vec<u8> {
    let program = compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"));
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

#[test]
fn closure_match_result_is_not_an_annotated_never_sink() {
    accepts(
        "fix3_closure_match_wildcard.lang",
        "enum Maybe { Some(i64), None }\n\
         fn main() -> void {\n\
             let f = |x| match (x) {\n\
                 Maybe::Some(_) => 1,\n\
                 Maybe::None => 0,\n\
             };\n\
             drop f;\n\
         }\n",
    );
    accepts(
        "fix3_closure_match_finite.lang",
        "enum E { A(bool), B }\n\
         fn main() -> void {\n\
             let f = |x: E| match (x) {\n\
                 E::A(true) => 1,\n\
                 E::A(false) => 2,\n\
                 E::B => 0,\n\
             };\n\
             drop f;\n\
         }\n",
    );
    rejects(
        "fix3_never_match_annotation.lang",
        "fn value() -> i64 { 41 }\n\
         fn main() -> void {\n\
             let x: never = match (true) { true => value(), false => abort() };\n\
             print_i64(1);\n\
             print(\"\\n\");\n\
         }\n",
    );
    run_main(
        "fix3_never_match_one_diverging_arm.lang",
        "fn f() -> i64 { match (true) { true => 7, false => abort() } }\n\
         fn main() -> void { print_i64(f()); print(\"\\n\"); }\n",
    );
}

#[test]
fn vacancy_contracts_survive_closure_locals_returns_and_generics() {
    rejects(
        "fix3_vac_closure_let_indirect.lang",
        "enum E { Bad }\n\
         fn main() -> void {\n\
             let f = |vacant p:&mut i64| { *p = *p + 1; Result::Ok(()) };\n\
             let g: fn(&mut i64)->Result<void,E> = move f;\n\
             drop g;\n\
         }\n",
    );
    rejects(
        "fix3_vac_indirect.lang",
        "enum E { Bad }\n\
         fn vac(vacant p: &mut i64) -> Result<void, E> { Result::Err(E::Bad) }\n\
         fn main() -> void {\n\
             let f = vac;\n\
             let g: fn(&mut i64) -> Result<void, E> = f;\n\
             drop g;\n\
         }\n",
    );
    rejects(
        "fix3_vac_return_widen.lang",
        "enum E { Bad }\n\
         fn vac(vacant p: &mut i64) -> Result<void, E> { Result::Err(E::Bad) }\n\
         fn drop_vacancy(f: fn(vacant &mut i64) -> Result<void, E>) -> fn(&mut i64) -> Result<void, E> {\n\
             return f;\n\
         }\n\
         fn main() -> void { print_i64(1); print(\"\\n\"); }\n",
    );
    rejects(
        "fix3_vac_generic_wrap.lang",
        "enum E { Bad }\n\
         struct Wrap<F> { f: F; }\n\
         fn vac(vacant p: &mut i64) -> Result<void, E> { Result::Err(E::Bad) }\n\
         fn wrap<F>(x: F) -> Wrap<F> { Wrap { f: x } }\n\
         fn main() -> void {\n\
             let h: Wrap<fn(&mut i64) -> Result<void, E>> = wrap(vac);\n\
             drop h;\n\
         }\n",
    );
    rejects(
        "fix3_vac_generic_wrap2.lang",
        "enum E { Bad }\n\
         struct Wrap<F> { f: F; }\n\
         fn vac(vacant p: &mut i64) -> Result<void, E> { Result::Err(E::Bad) }\n\
         fn wrap<F>(x: F) -> Wrap<F> { Wrap { f: move x } }\n\
         fn main() -> void {\n\
             let h: Wrap<fn(&mut i64) -> Result<void, E>> = wrap(vac);\n\
             drop h;\n\
         }\n",
    );
    rejects(
        "fix3_vac_generic_wrap_infer.lang",
        "enum E { Bad }\n\
         struct Wrap<F> { f: F; }\n\
         fn vac(vacant p: &mut i64) -> Result<void, E> { Result::Err(E::Bad) }\n\
         fn wrap<F>(x: F) -> Wrap<F> { Wrap { f: move x } }\n\
         fn main() -> void {\n\
             let h = wrap(vac);\n\
             let k: Wrap<fn(&mut i64) -> Result<void, E>> = h;\n\
             drop k;\n\
         }\n",
    );
    rejects(
        "fix3_vac_holder_indirect.lang",
        "struct Holder<F> { f: F; }\n\
         enum E { Bad }\n\
         fn vac(vacant p: &mut i64) -> Result<void, E> { Result::Err(E::Bad) }\n\
         fn main() -> void {\n\
             let f = vac;\n\
             let h: Holder<fn(&mut i64) -> Result<void, E>> = Holder { f: f };\n\
             drop h;\n\
         }\n",
    );
}

#[test]
fn matching_vacancy_contracts_still_accept() {
    run_main(
        "fix3_vac_direct_marker.lang",
        "enum E { Bad }\n\
         fn main() -> void {\n\
             let f: fn(vacant &mut i64) -> Result<void, E> =\n\
                 |vacant p: &mut i64| { *p += 1; Result::Ok(()) };\n\
             let @x: i64 = 1;\n\
             match (f(vacant &mut x)) {\n\
                 Result::Ok(()) => { print_i64(x); },\n\
                 Result::Err(e) => { drop e; },\n\
             }\n\
         }\n",
    );
    accepts(
        "fix3_vac_holder_vacant.lang",
        "struct Holder<F> { f: F; }\n\
         enum E { Bad }\n\
         fn vac(vacant p: &mut i64) -> Result<void, E> { Result::Err(E::Bad) }\n\
         fn main() -> void {\n\
             let h: Holder<fn(vacant &mut i64) -> Result<void, E>> = Holder { f: vac };\n\
             drop h;\n\
         }\n",
    );
    accepts(
        "fix3_vac_holder_plain.lang",
        "struct Holder<F> { f: F; }\n\
         fn plain(p: &mut i64) -> i64 { *p }\n\
         fn main() -> void {\n\
             let h: Holder<fn(&mut i64) -> i64> = Holder { f: plain };\n\
             drop h;\n\
         }\n",
    );
    accepts(
        "fix3_vac_error_only_closure.lang",
        "enum E { Bad }\n\
         fn main() -> void {\n\
             let f = |vacant p: &mut i64| {\n\
                 let old = move *p;\n\
                 drop old;\n\
                 Result::Err(E::Bad)\n\
             };\n\
             drop f;\n\
         }\n",
    );
    rejects(
        "fix3_vac_holder_direct.lang",
        "struct Holder<F> { f: F; }\n\
         enum E { Bad }\n\
         fn vac(vacant p: &mut i64) -> Result<void, E> { Result::Err(E::Bad) }\n\
         fn main() -> void {\n\
             let h: Holder<fn(&mut i64) -> Result<void, E>> = Holder { f: vac };\n\
             drop h;\n\
         }\n",
    );
    rejects(
        "fix3_vac_closure_direct_mismatch.lang",
        "enum E { Bad }\n\
         fn main() -> void {\n\
             let f: fn(&mut i64) -> Result<void, E> =\n\
                 |vacant p: &mut i64| { *p += 1; Result::Ok(()) };\n\
             drop f;\n\
         }\n",
    );
}
