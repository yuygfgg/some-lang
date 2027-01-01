//! Closure coverage for the last audit2 analysis residuals.
//!
//! These cases reproduce the reported false rejections against the concrete
//! runtime. Accepted programs must check and execute normally; invalid matrix
//! and hole-transport controls must stay capability rejections so no accepted program
//! can turn into an `I004` resource violation.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, run as accepts_and_runs};

#[test]
fn yielded_elements_retain_exclusive_access_to_their_own_view() {
    let source = r#"
        import /fmt/raw as out;
        gen cells(v: &mut RowView<i64>) -> &mut i64 {
            for (i in 0..row_count(&*v)) {
                yield element_mut(&mut *v, i, 0);
            }
        }
        fn adjust(v: &mut RowView<i64>, delta: i64) -> void {
            let @items = cells(move v);
            for (x in &mut items) { *x += delta; }
        }
        fn main() -> void {
            let @a = matrix_from_values(2, 1, [1, 2]);
            let @b = matrix_from_values(2, 1, [5, 6]);
            let @left = matrix_rows(&mut a);
            let @right = matrix_rows(&mut b);
            adjust(&mut left, 10);
            adjust(&mut right, -1);
            out::write_i64(*element_mut(&mut left, 1, 0));
            out::write_bytes(" ");
            out::write_i64(*element_mut(&mut right, 0, 0));
        }
    "#;
    assert_eq!(accepts_and_runs("yielded_cells.lang", source), b"12 4");

    // The second instantiation must still reject a resume while a yielded
    // reference survives. Losing that context would hide the conflict.
    let invalid = source.replace(
        "adjust(&mut right, -1);",
        "let @it = cells(&mut right); let live = it.next(); let _ = it.next(); drop live; drop it;",
    );
    let errors = rejects("live_yielded_cell.lang", &invalid);
    use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
    assert!(
        errors
            .iter()
            .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::GeneratorBorrow)),
        "{errors:?}"
    );
}

#[test]
fn a_moved_box_payload_can_be_restored_by_assignment() {
    assert_eq!(
        accepts_and_runs(
            "closure_c05_box_payload_assign_after_move.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @b = boxed(1);
    let x: i64 = move *b;
    *b = 9;
    out::write_i64(*b + x);
}
"#,
        ),
        b"10"
    );
}

#[test]
fn tuple_external_suspended_move_with_a_live_item_is_accepted() {
    assert_eq!(
        accepts_and_runs(
            "closure_x018_tuple_external_suspended_move_with_live_item.lang",
            r#"import /fmt/raw as out;
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @g = each_mut(&mut xs);
    let a = next(&mut g);
    let f = move g;
    let t = (move f, 7);
    let @h = move t;
    match (move a) { Option::Some(v) => { out::write_i64(*v); }, Option::None => { out::write_i64(-1); } }
    drop h;
    out::write_i64(7);
}
"#,
        ),
        b"17"
    );
}

#[test]
fn matrix_cases_the_runtime_accepts_are_accepted_statically() {
    assert_eq!(
        accepts_and_runs(
            "closure_a_element_write_exact_sum.lang",
            r#"import /fmt/raw as out;
fn main() -> void {
    let @m = matrix_from_values(4, 2, [1,2,3,4,5,6,7,8]);
    let @v = matrix_rows(&mut m);
    for (r in 0..4) {
        for (c in 0..2) {
            let x = element_mut(&mut v, r, c);
            *x = *x + 10;
            drop x;
        }
    }
    drop v;
    let @whole = matrix_rows(&mut m);
    let @sum: i64 = 0;
    for (r in 0..4) {
        for (c in 0..2) {
            let x = element_mut(&mut whole, r, c);
            sum += *x;
            drop x;
        }
    }
    out::write_i64(sum); out::write_bytes("\n");
    drop whole; drop m;
}
"#,
        ),
        b"116\n"
    );
    assert_eq!(
        accepts_and_runs(
            "closure_h_move_array_with_view.lang",
            r#"fn main() -> void {
    let @arr = array::<Matrix<i64>>();
    push(&mut arr, matrix_from_values(2, 1, [1,2]));
    let @v = matrix_rows(&mut arr[0]);
    let @arr2 = move arr;
    drop v; clear(&mut arr2);
}
"#,
        ),
        b""
    );
    assert_eq!(
        accepts_and_runs(
            "closure_m_two_param_helper_after_split.lang",
            r#"fn noop(a: &mut RowView<i64>, b: &mut RowView<i64>) -> void { }
fn main() -> void {
    let @m = matrix_from_values(4, 1, [1,2,3,4]);
    let @v = matrix_rows(&mut m);
    let (@a, @b) = split_rows(move v, 2);
    noop(&mut a, &mut b);
    let @w = recombine_rows(move a, move b);
    drop w; drop m;
}
"#,
        ),
        b""
    );
}

#[test]
fn matrix_construction_and_cross_source_append_stay_rejected() {
    use some_lang::diagnostic::{CheckEvidence, CheckOutcome, Requirement};

    // The runtime relocates array elements into matrix storage, so a live
    // element loan pins the source payload.
    let errors = rejects(
        "closure_p_con2_matrix_from_values_live_element_loan.lang",
        r#"fn main() -> void {
    let @a: Array<i64> = [1,2];
    let r = &mut a[0];
    let @m = matrix_from_values(1, 2, move a);
    drop r; drop m;
}
"#,
    );
    assert_eq!(errors.len(), 1);
    let error = &errors[0];
    assert_eq!(error.code.code(), "C008");
    assert_eq!(
        error.evidence.as_deref(),
        Some(&CheckEvidence::new(
            Requirement::AddressStable,
            CheckOutcome::Unproven,
        ))
    );
    assert!(!error.related.is_empty());
    assert!(error.suggestion.is_none());
    // Rows from two constructor instances share a prepared port but are not the
    // same source domain; appending one into the other is not valid.
    rejects(
        "closure_t016_cross_source_append.lang",
        r#"fn make() -> Matrix<i64> { matrix_from_values(2, 1, [1, 2]) }
fn main() -> void {
    let @a = make();
    let @b = make();
    let @va = matrix_rows(&mut a);
    let @vb = matrix_rows(&mut b);
    let (@ea, @ra) = split_rows(move va, 0);
    match (take_row(&mut ra)) {
        Option::Some(@r) => { append_rows(&mut vb, move r); },
        Option::None => { abort(); },
    }
    drop ea;
    drop ra;
    drop vb;
}
"#,
    );
    // The concrete runtime reports an exclusive-access conflict for this
    // disjoint-removal probe, so it remains a documented rejection.
    rejects(
        "closure_probe_array_remove_disjoint.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let @arr = array::<Matrix<i64>>();
    push(&mut arr, matrix_from_values(2, 1, [1,2]));
    push(&mut arr, matrix_from_values(2, 1, [3,4]));
    let @v = matrix_rows(&mut arr[0]);
    let @m = remove(&mut arr, 1);
    let x = element_mut(&mut v, 1, 0); out::write_i64(*x); out::write_bytes("\n"); drop x;
    drop v; drop m; clear(&mut arr);
}
"#,
    );
}

#[test]
fn holes_transported_through_aggregates_returns_and_box_arrays_stay_rejected() {
    // A returned array keeps the moved-element hole; reading it would expose
    // moved storage.
    rejects(
        "closure_a1_array_hole_return_read.lang",
        r#"import /fmt/raw as out;
fn hole(@a: Array<i64>) -> Array<i64> {
    let x = move a[0];
    drop x;
    move a
}
fn main() -> void {
    let @a: Array<i64> = [1];
    let b = hole(move a);
    out::write_i64(b[0]);
    drop b;
}
"#,
    );
    // The hole survives a whole-struct move.
    rejects(
        "closure_a1_struct_array_hole_move_read.lang",
        r#"import /fmt/raw as out;
struct P { a: Array<i64>; }
fn main() -> void {
    let @p = P { a: [1] };
    let x = move p.a[0];
    let q = move p;
    out::write_i64(q.a[0]);
    drop q;
    drop x;
}
"#,
    );
    // A `Box<Array>` handle move does not erase the payload hole.
    rejects(
        "closure_a1_box_array_hole_move_read.lang",
        r#"import /fmt/raw as out;
fn main() -> void {
    let @b = boxed([1]);
    let x = move (*b)[0];
    let c = move b;
    out::write_i64((*c)[0]);
    drop c;
    drop x;
}
"#,
    );
}
