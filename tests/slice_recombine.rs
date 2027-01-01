//! End-to-end slice `recombine_slices` regressions.
//!
//! The accepted cases exercise typing, lowering, capability analysis, and the
//! concrete interpreter together, including the recoverable error paths.

#[path = "support/program.rs"]
pub mod program;
mod support;

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::check_main;
use some_lang::runtime::{ExecutionOutcome, ObservedValue};
use some_lang::types::prelude::IntrinsicKind;

use program::compile;
use support::prelude::intrinsic_kind;

fn run_checked(name: &str, text: &str) -> (ExecutionOutcome, Vec<ObservedValue>) {
    let checked = check_main(compile(name, text), &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"));
    let (outcome, observed) = program::inspect(&checked, program::live_values);
    #[cfg(feature = "native")]
    for optimize in [false, true] {
        let executable = native::run(&checked, optimize).expect("native slice program");
        assert!(
            executable.status.success(),
            "{name} optimize={optimize}: {}",
            String::from_utf8_lossy(&executable.stderr)
        );
        assert_eq!(
            executable.stdout,
            returned_output(&outcome),
            "{name} optimize={optimize}"
        );
    }
    (outcome, observed)
}

fn returned_output(outcome: &ExecutionOutcome) -> Vec<u8> {
    match outcome {
        ExecutionOutcome::Returned { output, .. } => output.clone(),
        other => panic!("expected a normal return, got {other:?}"),
    }
}

#[test]
fn prelude_registers_recombine_slices_with_deterministic_metadata() {
    let program = compile("slice_recombine_empty.lang", "fn main() -> void {}\n");
    let prelude = &program.definitions;
    let intrinsic = prelude
        .intrinsics()
        .iter()
        .find(|intrinsic| intrinsic.name == "recombine_slices")
        .expect("recombine_slices is registered");
    assert_eq!(intrinsic.intrinsic_kind, IntrinsicKind::RecombineSlices);
    assert_eq!(intrinsic.params.len(), 2);
    assert_eq!(intrinsic.generics.len(), 1);
    assert_eq!(
        intrinsic_kind(prelude, "recombine_slices"),
        IntrinsicKind::RecombineSlices
    );
    let first = compile("slice_recombine_empty.lang", "fn main() -> void {}\n");
    let second = compile("slice_recombine_empty.lang", "fn main() -> void {}\n");
    assert_eq!(
        first
            .definitions
            .intrinsics()
            .iter()
            .find(|intrinsic| intrinsic.name == "recombine_slices")
            .expect("registered")
            .id,
        second
            .definitions
            .intrinsics()
            .iter()
            .find(|intrinsic| intrinsic.name == "recombine_slices")
            .expect("registered")
            .id
    );
}

const SPLIT_RECOMBINE: &str = "import /fmt/raw as out;\n\
fn main() -> void {\n\
    let @a: [i64; 4] = [10, 20, 30, 40];\n\
    let (head, tail) = split_at(&mut a[..], 2);\n\
    match (recombine_slices(move head, move tail)) {\n\
        Result::Ok(whole) => {\n\
            out::write_i64(len(&*whole) as i64);\n\
            out::write_i64((*whole)[0]);\n\
            out::write_i64((*whole)[1]);\n\
            out::write_i64((*whole)[2]);\n\
            out::write_i64((*whole)[3]);\n\
            drop whole;\n\
        },\n\
        Result::Err((left, right)) => {\n\
            drop left;\n\
            drop right;\n\
            abort();\n\
        },\n\
    }\n\
}\n";

#[test]
fn split_then_recombine_recovers_the_full_slice_contents() {
    let (outcome, _) = run_checked("slice_recombine_full.lang", SPLIT_RECOMBINE);
    assert_eq!(returned_output(&outcome), b"410203040");
}

#[test]
fn recombine_after_collecting_split_prefixes_in_an_array() {
    let source = r#"
        import /unwrap;
        fn round_trip<T>(xs: &mut [T]) -> &mut [T] {
            let (@prefix, @rest) = split_at(move xs, 0);
            let @parts = array::<&mut [T]>();
            while (len(&*rest) > 0) {
                let (head, tail) = split_at(move rest, 1);
                push(&mut parts, move head);
                rest = move tail;
            }
            drop rest;
            for (part in move parts) {
                prefix = recombine_slices(move prefix, move part).unwrap();
            }
            move prefix
        }
        fn main() -> void {
            let @xs = [10, 20, 30];
            for (n in 0..4) {
                let full = round_trip(&mut xs[..n]);
                if (len(&*full) != n) { abort(); }
                for (x in &mut full[..]) { *x += 1; }
            }
            if (xs[0] != 13 || xs[1] != 22 || xs[2] != 31) { abort(); }
        }
    "#;
    let (outcome, _) = run_checked("slice_collect_recombine.lang", source);
    assert_eq!(returned_output(&outcome), b"");
    program::capability_rejection(
        "slice_collect_live_source.lang",
        &source.replace("if (len(&*full)", "xs[0] = 0; if (len(&*full)"),
    );
}

#[test]
fn a_gap_between_collected_prefixes_returns_both_views_in_order() {
    let source = r#"
        fn main() -> void {
            let @xs = [10, 20, 30];
            let (@prefix, @rest) = split_at(&mut xs[..], 0);
            let @parts = array::<&mut [i64]>();
            for (i in 0..3) {
                let (head, tail) = split_at(move rest, 1);
                if (i != 1) { push(&mut parts, move head); }
                rest = move tail;
            }
            drop rest;
            for (part in move parts) {
                match (recombine_slices(move prefix, move part)) {
                    Result::Ok(all) => { prefix = move all; },
                    Result::Err((left, right)) => {
                        right[0] += left[0];
                        prefix = move left;
                    },
                }
            }
            if (len(&*prefix) != 1) { abort(); }
            prefix[0] += 1;
            if (xs[0] != 11 || xs[1] != 20 || xs[2] != 40) { abort(); }
        }
    "#;
    let (outcome, _) = run_checked("slice_collect_gap.lang", source);
    assert_eq!(returned_output(&outcome), b"");
}

#[test]
fn temporary_reborrow_for_len_ends_before_recombining_halves() {
    let source = r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @a: [i64; 4] = [10, 20, 13, 18];
            let (base, current) = split_at(&mut a[..], 2);
            for (i in 0..len(&*base)) {
                current[i] -= base[i];
            }
            match (recombine_slices(move base, move current)) {
                Result::Ok(all) => { out::write_i64(all[2]); out::write_i64(all[3]); },
                Result::Err((left, right)) => { drop left; drop right; abort(); },
            }
        }
    "#;
    let (outcome, _) = run_checked("slice_recombine_after_len.lang", source);
    assert_eq!(returned_output(&outcome), b"3-2");
}

#[test]
fn temporary_reborrow_for_parse_ends_before_recombining_halves() {
    let source = r#"
        import /fmt/raw as out;
        import /unwrap;
        fn main() -> void {
            let @a: [u8; 4] = [49, 50, 51, 52];
            let (left, right) = split_at(&mut a[..], 2);
            out::write_i64(parse_i64(&*right).unwrap());
            match (recombine_slices(move left, move right)) {
                Result::Ok(all) => out::write_i64(len(&*all) as i64),
                Result::Err((left, right)) => { drop left; drop right; abort(); },
            }
        }
    "#;
    let (outcome, _) = run_checked("slice_recombine_after_parse.lang", source);
    assert_eq!(returned_output(&outcome), b"344");
}

#[test]
fn recombined_view_can_be_split_again() {
    let source = "import /fmt/raw as out;\n\
    fn main() -> void {\n\
        let @a: [i64; 5] = [1, 2, 3, 4, 5];\n\
        let (head, tail) = split_at(&mut a[..], 2);\n\
        match (recombine_slices(move head, move tail)) {\n\
            Result::Ok(whole) => {\n\
                let (left, right) = split_at(move whole, 3);\n\
                out::write_i64(len(&*left) as i64);\n\
                out::write_i64(len(&*right) as i64);\n\
                out::write_i64((*right)[0]);\n\
                out::write_i64((*right)[1]);\n\
                drop left;\n\
                drop right;\n\
            },\n\
            Result::Err((left, right)) => {\n\
                drop left;\n\
                drop right;\n\
                abort();\n\
            },\n\
        }\n\
    }\n";
    let (outcome, _) = run_checked("slice_recombine_resplit.lang", source);
    assert_eq!(returned_output(&outcome), b"3245");
}

#[test]
fn swapped_order_returns_the_original_views_unchanged() {
    let source = "import /fmt/raw as out;\n\
    fn main() -> void {\n\
        let @a: [i64; 3] = [10, 20, 30];\n\
        let (head, tail) = split_at(&mut a[..], 1);\n\
        match (recombine_slices(move tail, move head)) {\n\
            Result::Ok(whole) => { drop whole; abort(); },\n\
            Result::Err((left, right)) => {\n\
                out::write_i64(len(&*left) as i64);\n\
                out::write_i64(len(&*right) as i64);\n\
                out::write_i64((*left)[0]);\n\
                out::write_i64((*right)[0]);\n\
                drop left;\n\
                drop right;\n\
            },\n\
        }\n\
    }\n";
    let (outcome, _) = run_checked("slice_recombine_swapped.lang", source);
    assert_eq!(returned_output(&outcome), b"212010");
}

#[test]
fn disjoint_views_from_different_sources_return_err() {
    let source = "import /fmt/raw as out;\n\
    fn main() -> void {\n\
        let @a: [i64; 2] = [1, 2];\n\
        let @b: [i64; 2] = [3, 4];\n\
        let left = &mut a[..];\n\
        let right = &mut b[..];\n\
        match (recombine_slices(move left, move right)) {\n\
            Result::Ok(whole) => { drop whole; abort(); },\n\
            Result::Err((first, second)) => {\n\
                out::write_i64(len(&*first) as i64);\n\
                out::write_i64(len(&*second) as i64);\n\
                out::write_i64((*first)[0]);\n\
                out::write_i64((*second)[0]);\n\
                drop first;\n\
                drop second;\n\
            },\n\
        }\n\
    }\n";
    let (outcome, _) = run_checked("slice_recombine_sources.lang", source);
    assert_eq!(returned_output(&outcome), b"2213");
}

#[test]
fn error_tuple_fields_retain_loans_in_argument_order() {
    let source = r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @a: [i64; 1] = [1];
            let @b: [i64; 1] = [2];
            let left = &mut a[..];
            let right = &mut b[..];
            match (recombine_slices(move right, move left)) {
                Result::Ok(whole) => { drop whole; abort(); },
                Result::Err((first, second)) => {
                    drop first;
                    b[0] = 9;
                    out::write_i64((*second)[0] + b[0]);
                    drop second;
                },
            }
        }
    "#;
    let (outcome, _) = run_checked("recombine_argument_order.lang", source);
    assert_eq!(returned_output(&outcome), b"10");
    let bad = source.replace("b[0] = 9", "a[0] = 9");
    assert!(check_main(
        compile("recombine_live_source.lang", &bad),
        &AnalysisLimits::default()
    )
    .is_err());
}

#[test]
fn gap_in_source_coverage_returns_err() {
    let source = "import /fmt/raw as out;\n\
    fn main() -> void {\n\
        let @a: [i64; 4] = [1, 2, 3, 4];\n\
        let left = &mut a[0..1];\n\
        let right = &mut a[2..3];\n\
        match (recombine_slices(move left, move right)) {\n\
            Result::Ok(whole) => { drop whole; abort(); },\n\
            Result::Err((first, second)) => {\n\
                out::write_i64(len(&*first) as i64);\n\
                out::write_i64(len(&*second) as i64);\n\
                out::write_i64((*first)[0]);\n\
                out::write_i64((*second)[0]);\n\
                drop first;\n\
                drop second;\n\
            },\n\
        }\n\
    }\n";
    let (outcome, _) = run_checked("slice_recombine_gap.lang", source);
    assert_eq!(returned_output(&outcome), b"1113");
}

#[test]
fn empty_slices_keep_their_source_slots() {
    let source = r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @outer: [[i64; 0]; 2] = [[], []];
            let (head, tail) = split_at(&mut outer[..], 1);
            let first = &mut (*head)[0][..];
            let second = &mut (*tail)[0][..];
            match (recombine_slices(move first, move second)) {
                Result::Ok(view) => { drop view; abort(); },
                Result::Err((a, b)) => { drop a; drop b; },
            }
            let (a, b) = split_at(&mut (*head)[0][..], 0);
            match (recombine_slices(move a, move b)) {
                Result::Ok(view) => { out::write_i64(len(&*view) as i64); drop view; },
                Result::Err((a, b)) => { drop a; drop b; abort(); },
            }
            drop head;
            drop tail;
        }
    "#;
    let (outcome, _) = run_checked("empty_slice_sources.lang", source);
    assert_eq!(returned_output(&outcome), b"0");
}

#[test]
fn live_child_loan_blocks_recombination() {
    let source = "import /fmt/raw as out;\n\
    fn main() -> void {\n\
        let @a: [i64; 3] = [1, 2, 3];\n\
        let (head, tail) = split_at(&mut a[..], 1);\n\
        let child = &mut (*head)[0];\n\
        match (recombine_slices(move head, move tail)) {\n\
            Result::Ok(whole) => { drop whole; abort(); },\n\
            Result::Err((left, right)) => {\n\
                drop child;\n\
                out::write_i64(len(&*left) as i64);\n\
                out::write_i64(len(&*right) as i64);\n\
                drop left;\n\
                drop right;\n\
            },\n\
        }\n\
    }\n";
    let (outcome, _) = run_checked("slice_recombine_child.lang", source);
    assert_eq!(returned_output(&outcome), b"12");
}

#[test]
fn recombination_waits_for_the_last_derived_matrix_view() {
    let source = r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @a: [Matrix<i64>; 2] = [
                matrix_from_values(2, 1, [1, 2]),
                matrix_from_values(1, 1, [3]),
            ];
            let (head, tail) = split_at(&mut a[..], 1);
            let rows = matrix_rows(&mut head[0]);
            let (front, back) = split_rows(move rows, 1);
            drop front;
            match (recombine_slices(move head, move tail)) {
                Result::Ok(all) => { drop back; drop all; abort(); },
                Result::Err((left, right)) => {
                    out::write_i64(row_count(&back) as i64);
                    drop back;
                    match (recombine_slices(move left, move right)) {
                        Result::Ok(all) => out::write_i64(len(&*all) as i64),
                        Result::Err((a, b)) => { drop a; drop b; abort(); },
                    }
                },
            }
        }
    "#;
    let (outcome, _) = run_checked("slice_recombine_live_rows.lang", source);
    assert_eq!(returned_output(&outcome), b"12");
}

#[test]
fn halves_stored_in_an_array_keep_their_source_identity() {
    let source = "import /fmt/raw as out;\n\
    fn main() -> void {\n\
        let @data: [u8; 3] = [7, 8, 9];\n\
        let (head, tail) = split_at(&mut data[..], 1);\n\
        let @parts = array::<&mut [u8]>();\n\
        push(&mut parts, move head);\n\
        push(&mut parts, move tail);\n\
        let @first = move parts[0];\n\
        let @second = move parts[1];\n\
        match (recombine_slices(move first, move second)) {\n\
            Result::Ok(whole) => {\n\
                out::write_i64(len(&*whole) as i64);\n\
                out::write_i64((*whole)[0] as i64);\n\
                out::write_i64((*whole)[1] as i64);\n\
                out::write_i64((*whole)[2] as i64);\n\
                drop whole;\n\
            },\n\
            Result::Err((left, right)) => {\n\
                drop left;\n\
                drop right;\n\
                abort();\n\
            },\n\
        }\n\
        drop parts;\n\
    }\n";
    let (outcome, _) = run_checked("slice_recombine_array.lang", source);
    assert_eq!(returned_output(&outcome), b"3789");
}

#[test]
fn recombination_is_deterministic() {
    let first = run_checked("slice_recombine_deterministic.lang", SPLIT_RECOMBINE);
    let second = run_checked("slice_recombine_deterministic.lang", SPLIT_RECOMBINE);
    assert_eq!(returned_output(&first.0), returned_output(&second.0));
    assert_eq!(first.1, second.1);
}

#[test]
fn invalid_recombination_does_not_lose_source_authority() {
    let source = "import /fmt/raw as out;\n\
    fn main() -> void {\n\
        let @a: [i64; 3] = [10, 20, 30];\n\
        let (head, tail) = split_at(&mut a[..], 1);\n\
        match (recombine_slices(move tail, move head)) {\n\
            Result::Ok(whole) => { drop whole; abort(); },\n\
            Result::Err((left, right)) => {\n\
                drop left;\n\
                drop right;\n\
            },\n\
        }\n\
        let again = &mut a[..];\n\
        out::write_i64(len(&*again) as i64);\n\
        drop again;\n\
    }\n";
    let (outcome, _) = run_checked("slice_recombine_authority.lang", source);
    assert_eq!(returned_output(&outcome), b"3");
}
