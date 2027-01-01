//! Final analysis fixes for element holes through helper boundaries and
//! shared byte-slice printing.
//!
//! Accepted programs must check and execute with the concrete output shown.
//! Programs that still read a vacant element (or that take the non-restoring
//! branch of a conditional repair) remain capability rejections.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, run as accepts_and_runs};
use some_lang::driver::execute_checked;
use some_lang::runtime::{AbortReasonKind, ExecutionLimits, ExecutionOutcome};

// When the index is dynamic, the runtime checks the current length
// before reading a member. No old value can survive beyond the new end.
fn bounds_failure(name: &str, source: &str) {
    let program = program::checked(name, source);
    assert!(program.report.analysis.may_abort);
    match execute_checked(&program, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Aborted { reason, .. } => {
            assert_eq!(reason.kind, AbortReasonKind::BoundsFailure)
        }
        outcome => panic!("expected a bounds failure for {name}, got {outcome:?}"),
    }
}

#[test]
fn an_evaluated_subscript_can_exclude_a_known_vacancy() {
    for array in ["Array<i64>", "[i64; 3]"] {
        for first in ["drop a[0];", "let old = move a[0];"] {
            for access in [
                "let value = a[j];",
                "let value = move a[j];",
                "let value = &a[j]; let read = *value;",
                "let value = &mut a[j]; *value += 1;",
                "drop a[j];",
            ] {
                let input = format!(
                    "fn take(j: usize) -> void {{
                        let @a: {array} = [2, 5, 7];
                        {first}
                        if (j == 0) {{ return; }}
                        {access}
                     }}
                     fn main() -> void {{ take(0); take(1); take(2); }}"
                );
                accepts_and_runs("excluded_position.lang", &input);
                rejects("wrong_guard.lang", &input.replace("j == 0", "j == 1"));
            }
        }
    }
}

#[test]
fn a_guard_for_one_vacancy_does_not_exclude_another() {
    let source = "
        fn take(j: usize) -> void {
            let a = [2, 5, 7];
            drop a[0];
            drop a[1];
            if (j == 0 || j == 1) { return; }
            let y = a[j];
            if (y != 7) { abort(); }
        }
        fn main() -> void { take(1); take(2); }";
    accepts_and_runs("two_positions.lang", source);
    rejects("one_guard.lang", &source.replace(" || j == 1", ""));
    let changed = source.replace("let y = a[j];", "let @k = j; k = 0; let y = a[k];");
    rejects("changed_index.lang", &changed);
}

#[test]
fn a_prepared_vacancy_survives_a_join_with_an_intact_array() {
    for take in ["let previous = move a[i];", "drop a[i];"] {
        let source = format!(
            "fn select(i: usize) -> void {{
                let @a = [3, 5];
                if (i == 0) {{ {take} }}
                let value = a[i];
             }}
             fn main() -> void {{ select(0); select(1); }}"
        );
        for read in ["a[i]", "a[0]", "move a[i]", "&a[i]", "&mut a[i]", "&a[..]"] {
            let input = source.replace("let value = a[i];", &format!("let value = {read};"));
            let errors = rejects("conditional_vacancy.lang", &input);
            assert!(
                errors.iter().any(|d| d.code.code() == "C007"),
                "{input}: {errors:?}"
            );
        }
        let sibling = source.replace("let value = a[i];", "let value = a[1];");
        accepts_and_runs("intact_sibling.lang", &sibling);
        let repaired = source.replace(take, &format!("{take} a[0] = 7;"));
        accepts_and_runs("filled_on_same_branch.lang", &repaired);
    }
}

#[test]
fn rebuilding_an_array_through_a_parameter_installs_each_new_member() {
    let source = "
        import /fmt/raw as out;
        fn rebuild(xs: &mut Array<i64>, flag: bool) -> void {
            push(&mut *xs, 2);
            let head = remove(&mut *xs, 0);
            clear(&mut *xs);
            push(&mut *xs, head + 1);
            if (flag) { push(&mut *xs, 6); } else { push(&mut *xs, 7); }
            push(&mut *xs, 8);
        }
        fn run(flag: bool) -> void {
            let @xs: Array<i64> = [10, 20, 30];
            rebuild(&mut xs, flag);
            out::write_i64(xs[0] + xs[1] + xs[2]);
        }
        fn main() -> void { run(true); run(false); }";
    assert_eq!(accepts_and_runs("rebuild.lang", source), b"2526");
    let shorter = source.replace("push(&mut *xs, 8);", "");
    rejects("unfilled.lang", &shorter);
    let dynamic = shorter.replace("xs[2]", "xs[index(2)]");
    bounds_failure(
        "unfilled_dynamic.lang",
        &format!("fn index(i: usize) -> usize {{ i }} {dynamic}"),
    );
}

#[test]
fn a_prepared_append_position_can_cross_call_boundaries() {
    let source = "
        import /fmt/raw as out;
        fn reset(xs: &mut Array<i64>) -> void { clear(xs); }
        fn extend(xs: &mut Array<i64>) -> void { push(xs, 8); }
        fn main() -> void {
            let @xs: Array<i64> = [1, 2, 3];
            reset(&mut xs);
            extend(&mut xs);
            push(&mut xs, 9);
            out::write_i64(xs[0] + xs[1]);
        }";
    assert_eq!(accepts_and_runs("returned_length.lang", source), b"17");
    let stopped = source.replace("push(&mut xs, 9);", "");
    rejects("absent_suffix.lang", &stopped);
}

#[test]
fn an_append_cannot_repair_a_previous_or_conditional_hole() {
    for (edit, index) in [
        ("drop xs[0]; if (flag) { clear(&mut *xs); }", 0),
        ("clear(&mut *xs); push(&mut *xs, 8); drop xs[0];", 0),
        (
            "clear(&mut *xs); push(&mut *xs, 8); extend(&mut *xs); drop xs[1];",
            1,
        ),
        (
            "clear(&mut *xs); push(&mut *xs, 8); *xs = [4, 5]; drop xs[1];",
            1,
        ),
        (
            "clear(&mut *xs); push(&mut *xs, 8); push(&mut *xs, 9);
          drop xs[1]; let _ = remove(&mut *xs, 0);",
            0,
        ),
    ] {
        let source = format!(
            "fn extend(xs: &mut Array<i64>) -> void {{ push(xs, 9); }}
             fn edit(xs: &mut Array<i64>, flag: bool) -> void {{
                 {edit}
                 push(&mut *xs, 10);
             }}
             fn run(flag: bool) -> void {{
                 let @xs: Array<i64> = [1, 2, 3];
                 edit(&mut xs, flag);
                 let _ = xs[{index}];
             }}
             fn main() -> void {{ run(true); run(false); }}"
        );
        let diagnostics = rejects("preserved_hole.lang", &source);
        assert!(
            diagnostics.iter().any(|d| d.code.code() == "C007"),
            "{source}\n{diagnostics:?}"
        );
    }
}

#[test]
fn writing_through_a_dynamic_outer_index_preserves_other_elements() {
    let source = "import /fmt/raw as out;
        fn row(i: usize) -> usize { i }
        fn main() -> void {
            let @a: [[i64; 2]; 2] = [[1, 2], [3, 4]];
            a[row(1)][0] = 7;
            out::write_i64(a[0][0] + a[1][0] + a[1][1]);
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
        "import /fmt/raw as out;
        struct R { xs: [i64; 2]; } struct S { r: R; }
        fn index(i: usize) -> usize { i }
        fn main() -> void {
            let @s = S { r: R { xs: [1, 2] } };
            let x = move s.r.xs[index(0)]; let r = s.r;
            out::write_i64(x + r.xs[0]);
        }",
    );
}

#[test]
fn removing_a_record_cannot_restore_a_vacant_nested_element() {
    rejects(
        "remove_nested_hole.lang",
        "import /fmt/raw as out;
        struct R { xs: [i64; 2]; }
        fn main() -> void {
            let @a: Array<R> = [R { xs: [1, 2] }];
            let x = move a[0].xs[1]; let r = remove(&mut a, 0);
            out::write_i64(x + r.xs[1]);
        }",
    );
}

#[test]
fn repeated_push_keeps_old_holes_and_preserves_intact_records() {
    let source = "import /fmt/raw as out;
        struct R { xs: [i64; 2]; }
        fn main() -> void {
            let @a: Array<R> = [R { xs: [1, 2] }, R { xs: [3, 4] }];
            let x = move a[0];
            push(&mut a, R { xs: [5, 6] });
            push(&mut a, R { xs: [7, 8] });
            out::write_i64(a[1].xs[1] + a[3].xs[1]);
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
        import /fmt/raw as out;
        fn main() -> void {
            let @a: Array<Array<i64>> = [[1, 2], [3, 4]];
            let x = move a[0][1];
            a[0][1] = 9;
            out::write_i64(x); out::write_bytes(" "); out::write_i64(a[0][1]); out::write_bytes("\n");
        }"#;
    assert_eq!(
        accepts_and_runs("nested_owned_array.lang", source),
        b"2 9\n"
    );
    for other in ["a[0][0]", "a[1][1]"] {
        rejects(
            "nested_owned_array_wrong_cell.lang",
            &source.replace("a[0][1] = 9", &format!("{other} = 9")),
        );
    }
}

#[test]
fn returned_and_cloned_arrays_keep_their_handles_during_nested_writes() {
    let source = r#"
        import /fmt/raw as out;
        fn rows() -> Array<Array<i64>> { [[8], [1, 2]] }
        fn main() -> void {
            let @a = rows();
            let @b = a.clone();
            a[1][0] = 7;
            b[1][0] = 9;
            out::write_i64(a[1][0]); out::write_i64(b[1][0]);
            out::write_i64(a[0][0]); out::write_i64(b[1][1]);
        }"#;
    assert_eq!(accepts_and_runs("returned_rows.lang", source), b"7982");
}

#[test]
fn nested_writes_to_returned_arrays_require_a_live_row_and_write_access() {
    for preceding in [
        "let row = move a[1];",
        "let row = &a[1][0];",
        "let row = move a;",
    ] {
        let source = format!(
            "fn rows() -> Array<Array<i64>> {{ [[8], [1, 2]] }}
             fn main() -> void {{ let @a = rows(); {preceding} a[1][0] = 7; drop row; }}"
        );
        let diagnostics = rejects("unavailable_row.lang", &source);
        assert!(
            diagnostics.iter().any(|d| {
                source[d.primary.start as usize..d.primary.end as usize].contains("a[1][0] = 7")
            }),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn array_length_joins_keep_only_the_rows_that_agree() {
    let source = r#"
        import /fmt/raw as out;
        fn run(flag: bool) -> i64 {
            let @a: Array<Array<i64>> = if (flag) { [[1], [2, 3, 4]] }
                                        else { [[5, 6], [7, 8, 9]] };
            let x = move a[1][2];
            a[1][2] = 10;
            x + a[1][2]
        }
        fn main() -> void { out::write_i64(run(true)); out::write_i64(run(false)); }"#;
    assert_eq!(accepts_and_runs("joined_row_lengths.lang", source), b"1419");
}

#[test]
fn reading_a_repaired_element_requires_the_loop_to_execute() {
    let source = "import /fmt/raw as out;
    fn main() -> void {
        let @a: Array<i64> = [1, 2]; let x = move a[1]; let @i = 0;
        while (i < 1) { a[1] = 9; i += 1; }
        out::write_i64(a[1]);
    }";
    assert_eq!(accepts_and_runs("repaired_element.lang", source), b"9");
    rejects("unrepaired_element.lang", &source.replace("i < 1", "i < 0"));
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
                "import /fmt/raw as out;\n\
                 {PUNCH_FIRST}\
                 fn main() -> void {{\n\
                     let @a: Array<i64> = [1, 2, 3];\n\
                     punch(&mut a);\n\
                     clear(&mut a);\n\
                     push(&mut a, 4);\n\
                     out::write_i64(a[0]);\n\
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
                "import /fmt/raw as out;\n\
                 {PUNCH_FIRST}\
                 fn main() -> void {{\n\
                     let @a: Array<i64> = [1, 2, 3];\n\
                     punch(&mut a);\n\
                     push(&mut a, 4);\n\
                     out::write_i64(a[3]);\n\
                     drop a;\n\
                 }}\n"
            ),
        ),
        b"4"
    );
    assert_eq!(
        accepts_and_runs(
            "final_helper_hole_then_remove_shift.lang",
            "import /fmt/raw as out;\n\
             fn punch(a: &mut Array<i64>) -> void {\n\
                 let x = move a[1];\n\
                 drop x;\n\
             }\n\
             fn main() -> void {\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 punch(&mut a);\n\
                 let w = remove(&mut a, 0);\n\
                 out::write_i64(w);\n\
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
            "import /fmt/raw as out;\n\
             {PUNCH_FIRST}\
             fn main() -> void {{\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 punch(&mut a);\n\
                 out::write_i64(a[0]);\n\
                 drop a;\n\
             }}\n"
        ),
    );
    rejects(
        "final_helper_hole_remove_vacant.lang",
        &format!(
            "import /fmt/raw as out;\n\
             {PUNCH_FIRST}\
             fn main() -> void {{\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 punch(&mut a);\n\
                 let w = remove(&mut a, 0);\n\
                 out::write_i64(w);\n\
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
                "import /fmt/raw as out;\n\
                 {conditional}\
                 fn main() -> void {{\n\
                     let @a: Array<i64> = [1, 2, 3];\n\
                     let b = punch(move a, true);\n\
                     out::write_i64(b[0]);\n\
                     drop b;\n\
                 }}\n"
            ),
        ),
        b"1"
    );
    rejects(
        "final_ret_array_hole_conditional_no_restore.lang",
        &format!(
            "import /fmt/raw as out;\n\
             {conditional}\
             fn main() -> void {{\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 let b = punch(move a, false);\n\
                 out::write_i64(b[0]);\n\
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
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 let v = move a[0];\n\
                 push(&mut a, 5);\n\
                 out::write_i64(len(&a[..]) as i64);\n\
                 out::write_i64(v);\n\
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
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: Array<u8> = [65, 66];\n\
                 let (l, r) = split_at(&mut a[..], 1);\n\
                 out::write_bytes(&*l);\n\
                 out::write_bytes(&*r);\n\
             }\n",
        ),
        b"AB"
    );
}

#[test]
fn borrowing_an_owned_payload_through_an_array_element_pins_the_array() {
    let source = r#"
        import /fmt/raw as out;
        fn payload(v: &Option<Array<i64>>) -> &Array<i64> {
            match (v) {
                Option::Some(a) => a,
                Option::None => abort(),
            }
        }
        fn get(a: &Array<Option<Array<i64>>>, i: usize) -> &Array<i64> {
            payload(&a[i])
        }
        fn main() -> void {
            let @a = array::<Option<Array<i64>>>();
            push(&mut a, Option::Some([42]));
            let item = get(&a, 0);
            out::write_i64(item[0]);
        }"#;
    assert_eq!(accepts_and_runs("shared_payload.lang", source), b"42");
    for mutation in [
        "drop a;",
        "clear(&mut a);",
        "a[0] = Option::None;",
        "let stolen = move a[0];",
    ] {
        rejects(
            "live_payload.lang",
            &source.replace(
                "out::write_i64(item[0]);",
                &format!("{mutation} out::write_i64(item[0]);"),
            ),
        );
    }
}

#[test]
fn independent_moves_through_disjoint_views_restore_both_elements() {
    let source = r#"
        import /fmt/raw as out;
        fn exchange<T>(a: &mut T, b: &mut T) -> void {
            let x = move *a;
            let y = move *b;
            *a = move y;
            *b = move x;
        }
        fn rearrange<T>(xs: &mut [T], split: usize, index: usize) -> void {
            let (left, right) = split_at(xs, split);
            exchange(&mut left[index], &mut right[0]);
        }
        fn main() -> void {
            let @xs = [boxed(1), boxed(2), boxed(2)];
            rearrange(&mut xs[..], 2, 0);
            out::write_i64(*xs[0]); out::write_i64(*xs[1]); out::write_i64(*xs[2]);
        }"#;
    assert_eq!(accepts_and_runs("disjoint_owners.lang", source), b"221");
    let inline = source.replace("let @xs =", "let @xs: [Box<i64>; 3] =");
    assert_eq!(accepts_and_runs("disjoint_inline.lang", &inline), b"221");
    let generic = format!("struct Wrapped<T> {{ value: T; }}\n{source}")
        .replace("boxed(1)", "Wrapped { value: boxed(1) }")
        .replace("boxed(2)", "Wrapped { value: boxed(2) }")
        .replace("*xs[0]", "*xs[0].value")
        .replace("*xs[1]", "*xs[1].value")
        .replace("*xs[2]", "*xs[2].value");
    assert_eq!(accepts_and_runs("disjoint_record.lang", &generic), b"221");

    for (from, to) in [
        ("&mut right[0]", "&mut left[index]"),
        ("let x = move *a;", "let r = &*a; let x = move *a; drop r;"),
        ("let y = move *b;", "let y = move *a;"),
        ("*b = move x;", "drop x;"),
        ("*b = move x;", "*a = move x;"),
        ("*a = move y;", "let alias = &*a; *a = move y;"),
        ("rearrange(&mut", "let missing = move xs[1]; rearrange(&mut"),
    ] {
        rejects("invalid_disjoint_move.lang", &source.replace(from, to));
    }
}

#[test]
fn disjoint_elements_keep_nested_loans_and_task_obligations() {
    let source = r#"
        fn exchange<T>(a: &mut T, b: &mut T) -> void {
            let x = move *a;
            let y = move *b;
            *a = move y;
            *b = move x;
        }
        fn main() -> void {
            let n = 1;
            let @xs = ITEMS;
            let (left, right) = split_at(&mut xs[..], 1);
            exchange(&mut left[0], &mut right[0]);
            drop left; drop right;
            drop n; drop xs;
        }"#;
    for items in ["[boxed(&n), boxed(&n)]", "[spawn(|| 1), spawn(|| 2)]"] {
        rejects("dependent_elements.lang", &source.replace("ITEMS", items));
    }

    // Even an empty array can gain a loan during the call.
    rejects(
        "new_element_loan.lang",
        r#"
        fn replace(a: &mut Array<&i64>, b: &mut Array<&i64>, n: &i64) -> void {
            let x = move *a;
            let y = move *b;
            *a = move y;
            *b = [n];
        }
        fn main() -> void {
            let @xs = [array::<&i64>(), array::<&i64>()];
            let n = 2;
            let (left, right) = split_at(&mut xs[..], 1);
            replace(&mut left[0], &mut right[0], &n);
            drop left; drop right;
            drop n; drop xs;
        }"#,
    );
}
