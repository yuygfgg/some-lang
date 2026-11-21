//! Per-index element precision for arrays and inline arrays.
//!
//! A provably constant index over an array with a statically known length
//! resolves to one prepared element child slot. Moving that index vacates only
//! that child, while sibling indices stay independently usable. Dynamic indices
//! keep the coarse element-family approximation and remain runtime-authoritative.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{
    check_main, compile_mir_test_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn checked(name: &str, text: &str) -> CheckedProgram {
    let program = compile(name, text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"))
}

fn accepted(name: &str, text: &str) {
    checked(name, text);
}

fn rejected(name: &str, text: &str) -> Vec<Diagnostic> {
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
fn conditional_move_then_same_index_is_rejected() {
    rejected(
        "element_precision_repro.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let c: bool = true;\n\
             if (c) { let x = move a[0]; drop x; }\n\
             let y = move a[1];\n\
             let z = move a[0];\n\
         }\n",
    );
}

#[test]
fn definite_double_move_of_one_index_is_rejected() {
    rejected(
        "element_precision_double.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let x = move a[1];\n\
             let y = move a[1];\n\
         }\n",
    );
}

#[test]
fn distinct_constant_indices_move_independently() {
    accepted(
        "element_precision_distinct.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let x = move a[0];\n\
             let y = move a[1];\n\
             let z = move a[2];\n\
         }\n",
    );
}

#[test]
fn conditional_move_of_one_index_keeps_the_other_available() {
    accepted(
        "element_precision_conditional.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let c: bool = true;\n\
             if (c) { let x = move a[0]; drop x; }\n\
             let y = move a[1];\n\
         }\n",
    );
}

#[test]
fn inline_array_elements_and_tuple_components_are_precise() {
    accepted(
        "element_precision_inline_tuple.lang",
        "fn main() -> void {\n\
             let @a: [(i64, i64); 2] = [(1, 2), (3, 4)];\n\
             let x = move a[0].0;\n\
             let y = move a[0].1;\n\
             let z = move a[1].0;\n\
         }\n",
    );
    rejected(
        "element_precision_inline_tuple_double.lang",
        "fn main() -> void {\n\
             let @a: [(i64, i64); 2] = [(1, 2), (3, 4)];\n\
             let x = move a[0].0;\n\
             let y = move a[0].0;\n\
         }\n",
    );
}

#[test]
fn owned_array_fields_inherit_literal_lengths() {
    accepted(
        "element_precision_struct_arrays.lang",
        "struct R { a: Array<i64>; b: Array<i64>; }\n\
         fn main() -> void {\n\
             let @r = R { a: [1, 2, 3], b: [4, 5, 6] };\n\
             let x = move r.a[0];\n\
             let y = move r.a[1];\n\
             let z = move r.b[0];\n\
         }\n",
    );
    rejected(
        "element_precision_struct_arrays_double.lang",
        "struct R { a: Array<i64>; b: Array<i64>; }\n\
         fn main() -> void {\n\
             let @r = R { a: [1, 2, 3], b: [4, 5, 6] };\n\
             let x = move r.a[0];\n\
             let y = move r.a[1];\n\
             let z = move r.a[0];\n\
         }\n",
    );
}

#[test]
fn whole_array_move_then_index_is_rejected() {
    rejected(
        "element_precision_whole_move.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let moved = move a;\n\
             let x = move a[0];\n\
         }\n",
    );
}

#[test]
fn array_literal_initializes_every_element_child() {
    accepted(
        "element_precision_literal_full.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [10, 20, 30];\n\
             let x = move a[0];\n\
             let y = move a[1];\n\
             let z = move a[2];\n\
         }\n",
    );
}

#[test]
fn whole_array_copy_and_move_preserve_element_children() {
    accepted(
        "element_precision_whole_copy.lang",
        "fn main() -> void {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let copy = a;\n\
             let x = move copy[0];\n\
             let y = move copy[1];\n\
         }\n",
    );
    accepted(
        "element_precision_whole_move_value.lang",
        "fn main() -> void {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let moved = move a;\n\
             let x = move moved[0];\n\
             let y = move moved[1];\n\
         }\n",
    );
}

#[test]
fn push_and_remove_discard_stale_element_facts_conservatively() {
    let source = "fn main() -> void {\n\
         let @a: Array<i64> = [1, 2, 3];\n\
         push(&mut a, 4);\n\
         let first: i64 = a[0];\n\
         let removed = remove(&mut a, 0);\n\
         let second: i64 = a[0];\n\
         drop removed;\n\
         drop first;\n\
         drop second;\n\
     }\n";
    let checked = checked("element_precision_push_remove.lang", source);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "push/remove program must still run, got {outcome:?}"
    );
}

#[test]
fn dynamic_owned_for_loop_still_checks_and_runs() {
    let source = "fn main() -> void {\n\
         let @a: Array<i64> = [1, 2, 3];\n\
         let @sum: i64 = 0;\n\
         for (x in move a) { sum += x; }\n\
     }\n";
    let checked = checked("element_precision_dynamic_loop.lang", source);
    let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "dynamic owned loop must still run, got {outcome:?}"
    );
}

#[test]
fn constant_binding_index_is_resolved_to_the_same_child() {
    rejected(
        "element_precision_binding_index.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let i: usize = 0;\n\
             let x = move a[i];\n\
             let y = move a[0];\n\
         }\n",
    );
}

#[test]
fn nonconstant_dynamic_index_double_move_is_rejected_statically() {
    // The analysis cannot prove that the two call-supplied indices differ, so
    // the second dynamic move is rejected statically instead of being deferred
    // to the concrete interpreter.
    rejected(
        "element_precision_dynamic_index.lang",
        "fn pick(value: usize) -> usize { value }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let i: usize = pick(0);\n\
             let x = move a[i];\n\
             let y = move a[i];\n\
         }\n",
    );
}

#[test]
fn boundary_return_maps_inline_array_element_children() {
    accepted(
        "element_precision_boundary_distinct.lang",
        "fn identity(a: [i64; 3]) -> [i64; 3] { move a }\n\
         fn main() -> void {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let b = identity(move a);\n\
             let x = move b[0];\n\
             let y = move b[1];\n\
         }\n",
    );
    rejected(
        "element_precision_boundary_double.lang",
        "fn identity(a: [i64; 3]) -> [i64; 3] { move a }\n\
         fn main() -> void {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let b = identity(move a);\n\
             let x = move b[0];\n\
             let y = move b[0];\n\
         }\n",
    );
}
