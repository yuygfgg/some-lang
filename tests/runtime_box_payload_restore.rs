//! Final audit2 runtime coverage for restored Box payloads and remaining
//! accepted-program runtime invariants.
//!
//! Moving a payload out through `*box` vacates the payload cell but must leave
//! the allocation and the cell's storage lifetime usable through the surviving
//! handle. A later store through that handle restores the payload. The slot is
//! still unusable once the handle that owned it has been consumed or dropped.

#[path = "support/program.rs"]
pub mod program;

use program::{checked, compile};
use some_lang::driver::{build_runtime_program, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};

fn run_checked(name: &str, text: &str) -> Vec<u8> {
    output_of(execute_checked(
        &checked(name, text),
        ExecutionLimits::unlimited(),
    ))
}

fn run_unchecked(name: &str, text: &str) -> ExecutionOutcome {
    let program = compile(name, text);
    let definition = program.entry_main().expect("main").def_id;
    let main = *program.body_of.get(&definition).expect("main body");
    let runtime = build_runtime_program(&program);
    Machine::new(&runtime, ExecutionLimits::unlimited()).execute(main)
}

fn output_of(outcome: ExecutionOutcome) -> Vec<u8> {
    match outcome {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn assert_not_returned(name: &str, text: &str) {
    let outcome = run_unchecked(name, text);
    assert!(
        !matches!(outcome, ExecutionOutcome::Returned { .. }),
        "expected `{name}` to fail after its payload storage ended, got {outcome:?}"
    );
}

#[test]
fn a_vacated_box_payload_can_be_restored_through_its_handle() {
    // The exact audit2 repro. Direct `move *b` currently has a separate static
    // disposition, so exercise the concrete storage rule directly.
    assert!(matches!(run_unchecked(
            "audit2_final_box_restore.lang",
            "fn main() -> void { let @b = boxed(1); let x: i64 = move *b; *b = 9; if (*b + x != 10) { abort(); } }\n",
        ), ExecutionOutcome::Returned { .. }));
    // Restoring a moved aggregate payload rebuilds its components at the same
    // payload slot.
    assert!(matches!(
        run_unchecked(
            "audit2_final_box_aggregate_restore.lang",
            "struct P { x: i64; y: i64; }\n\
             fn main() -> void {\n\
                 let @b = boxed(P { x: 1, y: 2 });\n\
                 let p = move *b;\n\
                 *b = P { x: 3, y: 4 };\n\
                 if ((*b).x + p.x != 4) { abort(); }\n\
             }\n",
        ),
        ExecutionOutcome::Returned { .. }
    ));
    // The exclusive reference that vacated the payload can restore it too.
    assert!(matches!(
        run_unchecked(
            "audit2_final_payload_ref_restore.lang",
            "fn main() -> void {\n\
                 let @b = boxed(1);\n\
                 let r = &mut *b;\n\
                 let x = move *r;\n\
                 *r = 9;\n\
                 if (*r + x != 10) { abort(); }\n\
             }\n",
        ),
        ExecutionOutcome::Returned { .. }
    ));
    // A nested handle restored through the same outer payload.
    assert!(matches!(
        run_unchecked(
            "audit2_final_nested_box_restore.lang",
            "fn main() -> void {\n\
                 let @b = boxed(boxed(1));\n\
                 let x = move *b;\n\
                 *b = move x;\n\
                 if (**b != 1) { abort(); }\n\
             }\n",
        ),
        ExecutionOutcome::Returned { .. }
    ));
}

#[test]
fn box_payload_restoration_through_references_and_fields_is_checked_and_runs() {
    assert_eq!(
        run_checked(
            "audit2_final_box_handle_ref_restore.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @b = boxed(1);\n\
                 let r = &mut b;\n\
                 let x = move **r;\n\
                 **r = 9;\n\
                 out::write_i64(**r + x);\n\
             }\n",
        ),
        b"10"
    );
    assert_eq!(
        run_checked(
            "audit2_final_box_field_restore.lang",
            "import /fmt/raw as out;\n\
             struct R { a: Box<i64>; }\n\
             fn main() -> void {\n\
                 let @r = R { a: boxed(1) };\n\
                 let x = move *r.a;\n\
                 *r.a = 9;\n\
                 out::write_i64(*r.a + x);\n\
             }\n",
        ),
        b"10"
    );
    assert_eq!(
        run_checked(
            "audit2_final_box_in_array_restore.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: [Box<i64>; 2] = [boxed(1), boxed(2)];\n\
                 let x = move *a[0];\n\
                 *a[0] = 9;\n\
                 out::write_i64(*a[0] + x + *a[1]);\n\
             }\n",
        ),
        b"12"
    );
    assert_eq!(
        run_checked(
            "audit2_final_owned_array_box_restore.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: Array<Box<i64>> = [boxed(1), boxed(2)];\n\
                 let x = move *a[0];\n\
                 *a[0] = 9;\n\
                 out::write_i64(*a[0] + x + *a[1]);\n\
             }\n",
        ),
        b"12"
    );
}

#[test]
fn array_element_holes_remain_reinitializable_after_a_move() {
    assert_eq!(
        run_checked(
            "audit2_final_owned_array_hole.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: Array<i64> = [1, 2];\n\
                 let x = move a[0];\n\
                 a[0] = 9;\n\
                 out::write_i64(a[0] + x + a[1]);\n\
             }\n",
        ),
        b"12"
    );
    assert_eq!(
        run_checked(
            "audit2_final_inline_array_hole.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: [i64; 2] = [1, 2];\n\
                 let x = move a[0];\n\
                 a[0] = 9;\n\
                 out::write_i64(a[0] + x + a[1]);\n\
             }\n",
        ),
        b"12"
    );
}

#[test]
fn a_vacated_box_payload_cannot_be_used_once_its_handle_is_gone() {
    assert_not_returned(
        "audit2_final_box_stale_after_drop.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @b = boxed(1);\n\
             let x = move *b;\n\
             drop b;\n\
             out::write_i64(*b + x);\n\
         }\n",
    );
    assert_not_returned(
        "audit2_final_box_unbox_after_move.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @b = boxed(1);\n\
             let x = move *b;\n\
             let y = unbox(move b);\n\
             out::write_i64(x + y);\n\
         }\n",
    );
    assert_not_returned(
        "audit2_final_box_double_payload_move.lang",
        "fn main() -> void {\n\
             let @b = boxed(boxed(7));\n\
             let inner = move *b;\n\
             let inner2 = move *b;\n\
         }\n",
    );
}

#[test]
fn a_box_with_a_vacated_payload_can_still_be_dropped_or_overwritten() {
    assert_eq!(
        run_checked(
            "audit2_final_drop_vacated_box.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @b = boxed(1);\n\
                 let x = move *b;\n\
                 drop b;\n\
                 out::write_i64(x);\n\
             }\n",
        ),
        b"1"
    );
    assert_eq!(
        run_checked(
            "audit2_final_overwrite_vacated_box.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @b = boxed(1);\n\
                 let x = move *b;\n\
                 b = boxed(9);\n\
                 out::write_i64(*b + x);\n\
             }\n",
        ),
        b"10"
    );
}

#[test]
fn collection_edits_preserve_empty_box_handles() {
    let source = r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @a: Array<Box<i64>> = [boxed(1), boxed(2)];
            let x = move *a[0];
            let b = remove(&mut a, 1);
            out::write_i64(x + *b);
            let @empty = remove(&mut a, 0);
            *empty = 9;
            out::write_i64(*empty);
            let @others: Array<Box<i64>> = [boxed(5)];
            let y = move *others[0];
            clear(&mut others);
            out::write_i64(y);
            let @shift: Array<Box<i64>> = [boxed(3), boxed(4)];
            let saved = move *shift[1];
            let first = remove(&mut shift, 0);
            let @last = remove(&mut shift, 0);
            *last = saved;
            out::write_i64(*first + *last);
        }
    "#;
    assert_eq!(run_checked("array_empty_boxes.lang", source), b"3957");
}

#[test]
fn removing_an_empty_box_transfers_the_handle_and_preserves_the_successor() {
    for take in ["drop *a[0];", "let old = move *a[0];"] {
        let source = format!(
            "fn main() -> void {{
                let @a = [boxed(3), boxed(7)];
                {take}
                let @empty = remove(&mut a, 0);
                *empty = 11;
                if (*empty != 11 || *a[0] != 7) {{ abort(); }}
             }}"
        );
        program::run("retained_handle.lang", &source);
        let missing = source.replace("*empty = 11;", "");
        program::capability_rejection("missing_payload.lang", &missing);
        let missing = source.replace(take, "let old = move a[0];");
        program::capability_rejection("missing_handle.lang", &missing);
    }
}

#[test]
fn a_conditional_payload_vacancy_blocks_both_direct_and_indexed_reads() {
    for take in ["drop *a[0];", "let old = move *a[0];"] {
        let source = format!(
            "fn read(take: bool, i: usize) -> i64 {{
                let @a = [boxed(3), boxed(7)];
                if (take) {{ {take} }}
                *a[i]
             }}
             fn main() -> void {{ let value = read(true, 0); }}"
        );
        program::capability_rejection("possible_payload.lang", &source);
        program::capability_rejection(
            "possible_payload_zero.lang",
            &source.replace("*a[i]", "*a[0]"),
        );
        program::run("intact_payload.lang", &source.replace("*a[i]", "*a[1]"));
    }
}
