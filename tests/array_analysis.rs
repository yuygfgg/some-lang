//! Abstract-analysis regression coverage for arrays, slices, and the
//! array-related prelude intrinsics.
//!
//! The analysis keeps a coarse element family for dynamic indices and prepares
//! separate child slots for provably constant indices over known-length arrays.
//! These cases pin the resulting contracts:
//!
//! - array construction requires full fields and installs a writable owner;
//! - indexed reads and writes use the base slot's access facts;
//! - exclusive element borrows suspend and then restore base access;
//! - `push`, `remove`, and `clear` require an exclusive array argument;
//! - `len` and `parse_i64` do not retain an input loan;
//! - a statically accepted index access may still abort at runtime.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_mir_test_source, CheckedProgram, CompiledProgram};

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program, got {diagnostics:?}"))
}

fn check_ok(name: &str, text: &str) -> CheckedProgram {
    let program = compile(name, text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
}

fn check_capability_rejection(name: &str, text: &str) -> Vec<Diagnostic> {
    let program = compile(name, text);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err("expected the capability analysis to reject the program");
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected a C001 capability rejection, got {diagnostics:?}"
    );
    diagnostics
}

#[test]
fn array_literal_and_index_reads_check() {
    check_ok(
        "arrays_analysis_reads.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let x: i64 = a[1];\n\
             let y: i64 = a[0];\n\
         }\n",
    );
}

#[test]
fn inline_array_index_reads_and_writes_check() {
    check_ok(
        "arrays_analysis_inline.lang",
        "fn main() -> void {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let x: i64 = a[1];\n\
             a[2] = 4;\n\
         }\n",
    );
}

#[test]
fn indexed_loop_reads_check() {
    check_ok(
        "arrays_analysis_loop.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let @s: i64 = 0;\n\
             for (i in 0..3) {\n\
                 s += a[i];\n\
             }\n\
         }\n",
    );
}

#[test]
fn array_intrinsic_push_and_len_check() {
    check_ok(
        "arrays_analysis_push_len.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = array::<i64>();\n\
             push(&mut a, 4);\n\
             let n = len(&a[..]);\n\
         }\n",
    );
}

#[test]
fn remove_returns_a_usable_element_and_clear_keeps_the_array_full() {
    check_ok(
        "arrays_analysis_remove_clear.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let removed = remove(&mut a, 0);\n\
             let value: i64 = removed;\n\
             clear(&mut a);\n\
         }\n",
    );
}

#[test]
fn boxed_and_unbox_check() {
    check_ok(
        "arrays_analysis_boxed.lang",
        "fn main() -> void {\n\
             let boxed_value = boxed(1);\n\
             let payload: i64 = unbox(move boxed_value);\n\
         }\n",
    );
}

#[test]
fn parse_i64_defined_error_path_is_accepted_without_abort() {
    let simple = check_ok(
        "arrays_analysis_parse_simple.lang",
        "fn main() -> void {\n\
             let r = parse_i64(\"not a number\");\n\
         }\n",
    );
    assert!(
        !simple.report.analysis.may_abort,
        "parse_i64 defines `Err`, so the intrinsic itself must not introduce an abort"
    );

    // Matching a `Result` lowers a structural `Abort` for the unreachable
    // non-selected variant. The defined `Err` arm is still an ordinary exit,
    // so the program must check.
    check_ok(
        "arrays_analysis_parse_match.lang",
        "fn main() -> void {\n\
             let r = parse_i64(\"not a number\");\n\
             match (r) {\n\
                 Result::Ok(value) => { let parsed: i64 = value; },\n\
                 Result::Err(error) => { let failure = error; },\n\
             }\n\
         }\n",
    );
}

#[test]
fn out_of_bounds_index_is_statically_accepted_but_may_abort() {
    let checked = check_ok(
        "arrays_analysis_oob.lang",
        "fn main() -> void {\n\
             let a: Array<i64> = [1, 2, 3];\n\
             let x: i64 = a[5];\n\
         }\n",
    );
    assert!(
        checked.report.analysis.may_abort,
        "an index operation defines a possible bounds abort"
    );
}

#[test]
fn push_without_write_authority_is_rejected() {
    check_capability_rejection(
        "arrays_analysis_push_shared.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let shared = &a;\n\
             push(&mut a, 4);\n\
             drop shared;\n\
         }\n",
    );
}

#[test]
fn moving_an_element_respects_the_borrowed_index() {
    let source = "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let shared = &a[1];\n\
             let x: i64 = move a[0];\n\
             print_i64(x + *shared);\n\
             drop shared;\n\
         }\n";
    let checked = check_ok("disjoint_move.lang", source);
    assert!(
        matches!(some_lang::driver::execute_checked(&checked, Default::default()),
        some_lang::runtime::ExecutionOutcome::Returned { output, .. } if output == b"3")
    );
    check_capability_rejection(
        "overlapping_move.lang",
        &source.replace("move a[0]", "move a[1]"),
    );
}

#[test]
fn two_exclusive_element_borrows_require_distinct_indices() {
    let source = "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let first = &mut a[0];\n\
             let second = &mut a[1];\n\
             *first = 7; *second = 8;\n\
             drop first;\n\
             drop second;\n\
             print_i64(a[0] + a[1]);\n\
         }\n";
    let checked = check_ok("disjoint_borrow.lang", source);
    assert!(
        matches!(some_lang::driver::execute_checked(&checked, Default::default()),
        some_lang::runtime::ExecutionOutcome::Returned { output, .. } if output == b"15")
    );
    check_capability_rejection(
        "overlapping_borrow.lang",
        &source.replace("&mut a[1]", "&mut a[0]"),
    );
}

#[test]
fn clear_with_an_external_element_loan_is_rejected() {
    check_capability_rejection(
        "arrays_analysis_clear_external.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let element = &a[0];\n\
             clear(&mut a);\n\
             drop element;\n\
         }\n",
    );
}
