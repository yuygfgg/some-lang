//! Final analysis fixes for element holes through helper boundaries and
//! shared byte-slice printing.
//!
//! Accepted programs must check and execute with the concrete output shown.
//! Programs that still read a vacant element (or that take the non-restoring
//! branch of a conditional repair) remain C001 rejections.

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::driver::{check_main, compile_mir_test_source, execute_checked, CompiledProgram};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

#[test]
fn writing_through_a_dynamic_outer_index_preserves_other_elements() {
    let source = "fn row(i: usize) -> usize { i }
        fn main() -> void {
            let @a: [[i64; 2]; 2] = [[1, 2], [3, 4]];
            a[row(1)][0] = 7;
            print_i64(a[0][0] + a[1][0] + a[1][1]);
        }";
    assert_eq!(accepts_and_runs("dynamic_row_write.lang", source), b"12");
    rejects(
        "dynamic_row_write_with_a_hole.lang",
        &source.replace(
            "a[row(1)][0] = 7",
            "let old = move a[0][0]; a[row(1)][0] = 7",
        ),
    );
}

#[test]
fn copying_a_record_preserves_holes_in_its_array_field() {
    rejects(
        "copy_field_hole.lang",
        "struct R { xs: [i64; 2]; } struct S { r: R; }
        fn index(i: usize) -> usize { i }
        fn main() -> void {
            let @s = S { r: R { xs: [1, 2] } };
            let x = move s.r.xs[index(0)]; let r = s.r;
            print_i64(x + r.xs[0]);
        }",
    );
}

#[test]
fn removing_a_record_cannot_restore_a_vacant_nested_element() {
    rejects(
        "remove_nested_hole.lang",
        "struct R { xs: [i64; 2]; }
        fn main() -> void {
            let @a: Array<R> = [R { xs: [1, 2] }];
            let x = move a[0].xs[1]; let r = remove(&mut a, 0);
            print_i64(x + r.xs[1]);
        }",
    );
}

#[test]
fn repeated_push_keeps_old_holes_and_preserves_intact_records() {
    let source = "struct R { xs: [i64; 2]; }
        fn main() -> void {
            let @a: Array<R> = [R { xs: [1, 2] }, R { xs: [3, 4] }];
            let x = move a[0];
            push(&mut a, R { xs: [5, 6] });
            push(&mut a, R { xs: [7, 8] });
            print_i64(a[1].xs[1] + a[3].xs[1]);
        }";
    assert_eq!(accepts_and_runs("push_intact_siblings.lang", source), b"12");
    rejects(
        "push_with_old_hole.lang",
        &source.replace("a[1].xs[1]", "a[0].xs[1]"),
    );
}

#[test]
fn nested_owned_array_writes_restore_only_the_selected_element() {
    let source = r#"
        fn main() -> void {
            let @a: Array<Array<i64>> = [[1, 2], [3, 4]];
            let x = move a[0][1];
            a[0][1] = 9;
            print_i64(x); print(" "); print_i64(a[0][1]); print("\n");
        }"#;
    assert_eq!(accepts_and_runs("nested_owned_array.lang", source), b"2 9\n");
    for other in ["a[0][0]", "a[1][1]"] {
        rejects(
            "nested_owned_array_wrong_cell.lang",
            &source.replace("a[0][1] = 9", &format!("{other} = 9")),
        );
    }
}

#[test]
fn array_length_joins_keep_only_the_rows_that_agree() {
    let source = r#"
        fn run(flag: bool) -> i64 {
            let @a: Array<Array<i64>> = if (flag) { [[1], [2, 3, 4]] }
                                        else { [[5, 6], [7, 8, 9]] };
            let x = move a[1][2];
            a[1][2] = 10;
            x + a[1][2]
        }
        fn main() -> void { print_i64(run(true)); print_i64(run(false)); }"#;
    assert_eq!(accepts_and_runs("joined_row_lengths.lang", source), b"1419");
}

#[test]
fn reading_a_repaired_element_requires_the_loop_to_execute() {
    let source = "fn main() -> void {
        let @a: Array<i64> = [1, 2]; let x = move a[1]; let @i = 0;
        while (i < 1) { a[1] = 9; i += 1; }
        print_i64(a[1]);
    }";
    assert_eq!(accepts_and_runs("repaired_element.lang", source), b"9");
    rejects("unrepaired_element.lang", &source.replace("i < 1", "i < 0"));
}

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source)
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to compile, got {diagnostics:?}"))
}

fn accepts_and_runs(name: &str, source: &str) -> Vec<u8> {
    let program = compile(name, source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected `{name}` to return normally, got {other:?}"),
    }
}

fn rejects(name: &str, source: &str) {
    let program = compile(name, source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected `{name}` to fail with C001, got {diagnostics:?}"
    );
}

const PUNCH_FIRST: &str = "fn punch(a: &mut Array<i64>) -> void {\n\
    let x = move a[0];\n\
    drop x;\n\
}\n";

#[test]
fn helper_element_holes_reach_the_caller_and_can_be_repaired() {
    assert_eq!(
        accepts_and_runs(
            "final_helper_hole_then_clear_read.lang",
            &format!(
                "{PUNCH_FIRST}\
                 fn main() -> void {{\n\
                     let @a: Array<i64> = [1, 2, 3];\n\
                     punch(&mut a);\n\
                     clear(&mut a);\n\
                     push(&mut a, 4);\n\
                     print_i64(a[0]);\n\
                     drop a;\n\
                 }}\n"
            ),
        ),
        b"4"
    );
    assert_eq!(
        accepts_and_runs(
            "final_helper_hole_then_push_read_new.lang",
            &format!(
                "{PUNCH_FIRST}\
                 fn main() -> void {{\n\
                     let @a: Array<i64> = [1, 2, 3];\n\
                     punch(&mut a);\n\
                     push(&mut a, 4);\n\
                     print_i64(a[3]);\n\
                     drop a;\n\
                 }}\n"
            ),
        ),
        b"4"
    );
    assert_eq!(
        accepts_and_runs(
            "final_helper_hole_then_remove_shift.lang",
            "fn punch(a: &mut Array<i64>) -> void {\n\
                 let x = move a[1];\n\
                 drop x;\n\
             }\n\
             fn main() -> void {\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 punch(&mut a);\n\
                 let w = remove(&mut a, 0);\n\
                 print_i64(w);\n\
                 drop a;\n\
             }\n",
        ),
        b"1"
    );
}

#[test]
fn helper_element_holes_stay_rejected_when_read_directly() {
    rejects(
        "final_helper_hole_read.lang",
        &format!(
            "{PUNCH_FIRST}\
             fn main() -> void {{\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 punch(&mut a);\n\
                 print_i64(a[0]);\n\
                 drop a;\n\
             }}\n"
        ),
    );
    rejects(
        "final_helper_hole_remove_vacant.lang",
        &format!(
            "{PUNCH_FIRST}\
             fn main() -> void {{\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 punch(&mut a);\n\
                 let w = remove(&mut a, 0);\n\
                 print_i64(w);\n\
                 drop a;\n\
             }}\n"
        ),
    );
}

#[test]
fn returned_array_hole_conditional_restore_is_selected_by_the_call() {
    let conditional = "fn punch(@a: Array<i64>, c: bool) -> Array<i64> {\n\
        let x = move a[0];\n\
        if (c) { a[0] = x; } else { drop x; }\n\
        move a\n\
    }\n";
    assert_eq!(
        accepts_and_runs(
            "final_ret_array_hole_conditional_restore.lang",
            &format!(
                "{conditional}\
                 fn main() -> void {{\n\
                     let @a: Array<i64> = [1, 2, 3];\n\
                     let b = punch(move a, true);\n\
                     print_i64(b[0]);\n\
                     drop b;\n\
                 }}\n"
            ),
        ),
        b"1"
    );
    rejects(
        "final_ret_array_hole_conditional_no_restore.lang",
        &format!(
            "{conditional}\
             fn main() -> void {{\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 let b = punch(move a, false);\n\
                 print_i64(b[0]);\n\
                 drop b;\n\
             }}\n"
        ),
    );
}

#[test]
fn a_hole_survives_push_and_len_only_observes_the_length() {
    assert_eq!(
        accepts_and_runs(
            "final_array_hole_push_len.lang",
            "fn main() -> void {\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 let v = move a[0];\n\
                 push(&mut a, 5);\n\
                 print_i64(len(&a[..]) as i64);\n\
                 print_i64(v);\n\
             }\n",
        ),
        b"41"
    );
}

#[test]
fn shared_prints_of_disjoint_exclusive_halves_do_not_retain_loans() {
    assert_eq!(
        accepts_and_runs(
            "final_print_split_part.lang",
            "fn main() -> void {\n\
                 let @a: Array<u8> = [65, 66];\n\
                 let (l, r) = split_at(&mut a[..], 1);\n\
                 print(&*l);\n\
                 print(&*r);\n\
             }\n",
        ),
        b"AB"
    );
}
