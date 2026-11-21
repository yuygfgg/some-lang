//! Documentation-conflict regressions.
//!
//! These tests pin the sound source rules that resolve the documented
//! spec/implementation conflicts. They are executable assertions for
//! `docs/syntax.md`, `docs/language-guide.md`, `docs/implementation-decisions.md`,
//! and `docs/conformance-map.md`.

use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{
    check_main, compile_mir_test_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn checked(name: &str, source: &str) -> CheckedProgram {
    let program = compile(name, source);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"))
}

fn run(name: &str, source: &str) -> Vec<u8> {
    let checked = checked(name, source);
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

#[test]
fn index_and_slice_bases_auto_dereference_one_reference_level() {
    let output = run(
        "docs_index_base.lang",
        "fn main() -> void {\n\
             let @a: [i64; 3] = [10, 20, 30];\n\
             let v = &mut a[..];\n\
             v[1] += 2;\n\
             drop v;\n\
             let s = &a[..];\n\
             print_i64(s[1]);\n\
             let part = &a[1..3];\n\
             print_i64(part[0]);\n\
         }\n",
    );
    assert_eq!(output, b"2222");
}

#[test]
fn exclusive_parameter_reborrow_is_allowed_but_locals_still_need_move() {
    let output = run(
        "docs_parameter_reborrow.lang",
        "fn set(slot: &mut i64, v: i64) -> void { *slot = v; }\n\
         fn wrap(slot: &mut i64) -> void { set(slot, 9); }\n\
         fn main() -> void { let @x: i64 = 1; wrap(&mut x); print_i64(x); }\n",
    );
    assert_eq!(output, b"9");

    let diagnostics = compile_mir_test_source(
        "docs_local_needs_move.lang",
        "fn set(slot: &mut i64, v: i64) -> void { *slot = v; }\n\
         fn main() -> void { let @x: i64 = 1; let r = &mut x; set(r, 5); }\n",
    )
    .expect_err("a local exclusive reference still needs `move`");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("move required")),
        "expected a move-required diagnostic, got {diagnostics:?}"
    );
}

#[test]
fn non_void_expression_statements_are_discarded_with_cleanup() {
    let output = run(
        "docs_discarded_values.lang",
        "fn make_array() -> Array<i64> { [1, 2] }\n\
         fn make_result() -> Result<i64, i64> { Result::Ok(1) }\n\
         fn make_number() -> i64 { 7 }\n\
         fn main() -> void {\n\
             make_array();\n\
             make_result();\n\
             make_number();\n\
             1;\n\
             print_i64(7);\n\
         }\n",
    );
    assert_eq!(output, b"7");
}

#[test]
fn implicit_closure_capture_is_a_value_snapshot() {
    let output = run(
        "docs_capture_snapshot.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let f = |v: i64| v + x;\n\
             x = 5;\n\
             print_i64(f(1));\n\
         }\n",
    );
    assert_eq!(
        output, b"2",
        "an implicit capture stores the value at creation, not a shared reference"
    );
}

#[test]
fn print_and_parse_accept_array_inline_and_subslice_byte_views() {
    let output = run(
        "docs_byte_views.lang",
        "fn main() -> void {\n\
             let a: Array<u8> = [65, 66, 67];\n\
             print(a);\n\
             print(&a[1..3]);\n\
             let b: [u8; 3] = [45, 52, 50];\n\
             print(b);\n\
             match (parse_i64(b)) {\n\
                 Result::Ok(value) => { print_i64(value); },\n\
                 Result::Err(error) => { drop error; print_i64(-1); },\n\
             }\n\
             let digits: Array<u8> = [49, 50];\n\
             match (parse_i64(digits)) { Result::Ok(v) => print_i64(v), Result::Err(e) => { drop e; } }\n\
             let rows: [[u8; 1]; 1] = [[33]];\n\
             print(rows[index()]); print([63]);\n\
             print(\"\\n\");\n\
         }\nfn index() -> usize { print(\".\"); 0 }\n",
    );
    assert_eq!(output, b"ABCBC-42-4212.!?\n");
}
