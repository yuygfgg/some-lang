//! Check concrete element identities and loans independently of the static checker.

#[path = "support/program.rs"]
pub mod program;

use some_lang::driver::build_runtime_program;
use some_lang::runtime::{
    AbortReasonKind, ExecutionLimits, ExecutionOutcome, Machine, ResourceErrorKind, RuntimeValue,
};
use some_lang::types::RefMode;

fn execute(source: &str) -> ExecutionOutcome {
    let program = program::compile("strided.lang", source);
    let runtime = build_runtime_program(&program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(program::body_id(&program, "main"));
    if matches!(outcome, ExecutionOutcome::Returned { .. }) {
        assert!(machine.loans().is_empty());
    }
    outcome
}

#[test]
fn a_ragged_split_partitions_the_original_cells_and_loan_footprints() {
    let source = r#"
        fn inspect(first: &mut __Strided<i64>, rest: &mut __Lanes<i64>) -> void {}
        fn main() -> void {
            let @a = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
            let (first, rest) = __split_lane(__lanes_mut(&mut a[1..9], 3));
            inspect(move first, move rest);
        }
    "#;
    let program = program::compile("ragged.lang", source);
    let runtime = build_runtime_program(&program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let inspect = program::body_id(&program, "inspect");
    let mut seen = false;
    let outcome = machine.execute_with_boundary(program::body_id(&program, "main"), |m| {
        let frame = m.activations().last().unwrap();
        if frame.body != inspect || seen {
            return;
        }
        seen = true;
        for (arg, positions, remaining) in [
            (0, &[1, 4, 7][..], None),
            (1, &[2, 3, 5, 6, 8][..], Some(2)),
        ] {
            let RuntimeValue::Reference(view) = m.storage().value(frame.locals[arg]).unwrap()
            else {
                panic!("expected a sequence reference");
            };
            let origin = view.source.as_ref().unwrap();
            let RuntimeValue::Array(owner) = m.storage().value(origin.slot).unwrap() else {
                panic!("expected the original owner");
            };
            let cells: Vec<_> = positions.iter().map(|&i| owner.elements[i]).collect();
            assert_eq!(origin.cells, owner.elements);
            assert_eq!(origin.start, positions[0]);
            assert_eq!(origin.stride, 3);
            assert_eq!(origin.lanes, remaining);
            assert_eq!(view.elements.as_ref(), Some(&cells));
            assert_eq!(view.target.allocation, owner.allocation);
            assert_eq!(view.mode, RefMode::Exclusive);
            let loan = m.loans().get(view.loans[0]).unwrap();
            assert_eq!(loan.target.cells(), &cells.into_iter().collect());
        }
    });
    program::returned(outcome);
    assert!(seen);
    assert!(machine.loans().is_empty());
}

#[test]
fn split_lanes_reborrow_independently_and_write_through_logical_subviews() {
    program::returned(execute(
        r#"
        fn main() -> void {
            let @a: [i64; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
            {
                let (first, rest) = __split_lane(__lanes_mut(&mut a[..], 3));
                let (second, rest2) = __split_lane(move rest);
                let (last, empty) = __split_lane(move rest2);
                #complete assert __lane_count(&*empty) == 0;
                #ragged assert __strided_len(&*last) == 2;
                let shared = __strided_select(&*second, 0, 3, 2);
                let other = shared;
                #stride assert __strided_stride(other) == 6;
                let x = __strided_slice_mut(&mut *first, 2, 1);
                let y = __strided_slice_mut(&mut *last, 1, 1);
                x[0] += __strided_slice(other, 1, 1)[0];
                y[0] *= x[0];
            }
            #result assert a[6] == 13 && a[5] == 65 && a[7] == 7;
        }
        "#,
    ));
}

#[test]
fn lane_iteration_covers_empty_short_and_partial_frames_exactly_once() {
    program::returned(execute(
        r#"
        fn stamp(xs: &mut [i64], width: usize) -> usize {
            let @lanes = __lanes_mut(move xs, width);
            let @count: usize = 0;
            while (__lane_count(&*lanes) > 0) {
                let (lane, rest) = __split_lane(move lanes);
                for (i in 0..__strided_len(&*lane)) {
                    let one = __strided_slice_mut(&mut *lane, i, 1);
                    one[0] += (count + 1) as i64;
                }
                count += 1;
                lanes = move rest;
            }
            count
        }
        fn main() -> void {
            for (n in 0..8) {
                let @data: [i64; 9] = [0, 0, 0, 0, 0, 0, 0, 0, 0];
                #all assert stamp(&mut data[1..1 + n], 3) == 3;
                for (i in 0..n) { #value assert data[1 + i] == (i % 3 + 1) as i64; }
                #outside assert data[0] == 0 && data[n + 1] == 0;
            }
        }
        "#,
    ));
}

#[test]
fn projected_owners_move_between_independent_lanes() {
    program::returned(execute(
        r#"
        import /mem as mem;
        fn main() -> void {
            let @a = [boxed(1), boxed(2), boxed(3), boxed(4)];
            {
                let (even, rest) = __split_lane(__lanes_mut(&mut a[..], 2));
                let (odd, _) = __split_lane(move rest);
                let first = __strided_slice_mut(move even, 1, 1);
                let second = __strided_slice_mut(move odd, 1, 1);
                let tmp = mem::replace(&mut first[0], boxed(5));
                let other = mem::replace(&mut second[0], move tmp);
                first[0] = move other;
            }
            #result assert *a[2] == 4 && *a[3] == 3 && *a[0] == 1 && *a[1] == 2;
        }
        "#,
    ));
}

#[test]
fn a_logical_split_keeps_physical_coordinates_for_contiguous_conversions() {
    program::returned(execute(
        r#"
        fn main() -> void {
            let @a = [0, 1, 2, 3, 4, 5];
            let view = __strided_mut(&mut a[1..], 0, 2);
            let selected = __strided_select_mut(move view, 1, 3, 1);
            let (x, y) = __split_strided(move selected, 1);
            let left = __strided_slice_mut(move x, 0, 1);
            let right = __strided_slice_mut(move y, 0, 1);
            match (recombine_slices(move left, move right)) {
                Result::Ok(_) => { abort(); },
                Result::Err((l,r)) => { #gap assert l[0] == 3 && r[0] == 5; },
            }
            let (u, v) = __split_strided(__strided_mut(&mut a[2..], 0, 1), 3);
            let prefix = __strided_slice_mut(move u, 0, 3);
            let suffix = __strided_slice_mut(move v, 0, 1);
            match (recombine_slices(move prefix, move suffix)) {
                Result::Ok(all) => { #whole assert len(&*all) == 4 && all[3] == 5; },
                Result::Err(_) => { abort(); },
            }
        }
        "#,
    ));
}

#[test]
fn empty_views_and_maximum_strides_do_not_compute_out_of_range_pointers() {
    program::returned(execute(
        r#"
        fn main() -> void {
            let @a = [41];
            let max: usize = 18446744073709551615;
            let (a0, lanes) = __split_lane(__lanes_mut(&mut a[..], max));
            let (a1, lanes2) = __split_lane(move lanes);
            #remaining assert __lane_count(&*lanes2) == max - 2;
            #empty assert __strided_len(&*a1) == 0 && __strided_stride(&*a1) == max;
            let (only, end) = __split_strided(move a0, 1);
            let first = __strided_slice_mut(move only, 0, 1);
            let tail = __strided_slice_mut(move end, 0, 0);
            match (recombine_slices(move first, move tail)) {
                Result::Ok(all) => { #one assert len(&*all) == 1 && all[0] == 41; },
                Result::Err(_) => { abort(); },
            }
        }
        "#,
    ));
}

#[test]
fn invalid_layouts_abort_before_selecting_any_element() {
    use AbortReasonKind::*;
    for (expr, expected) in [
        ("__strided(&a[..], 0, 0)", BoundsFailure),
        ("__strided(&a[..], max, 1)", BoundsFailure),
        ("__strided_mut(&mut a[..], max, 2)", BoundsFailure),
        ("__lanes_mut(&mut a[..], 0)", BoundsFailure),
        (
            "__strided_select(__strided(&a[..], 0, 2), 0, 3, 1)",
            BoundsFailure,
        ),
        (
            "__strided_select(__strided(&a[..], 0, 1), 2, 1, 1)",
            BoundsFailure,
        ),
        (
            "__strided_select(__strided(&a[..], 0, 1), 0, 0, 0)",
            BoundsFailure,
        ),
        (
            "__strided_select(__strided(&a[..], 0, 2), 0, 0, max)",
            ArithmeticOverflow,
        ),
        (
            "__strided_slice(__strided(&a[..], 0, 2), 0, 2)",
            BoundsFailure,
        ),
        (
            "__strided_slice(__strided(&a[..], 0, 1), 1, max)",
            BoundsFailure,
        ),
        (
            "__split_strided(__strided_mut(&mut a[..], 0, 2), 3)",
            BoundsFailure,
        ),
        (
            "{ let (_, rest) = __split_lane(__lanes_mut(&mut a[..], 1)); __split_lane(move rest) }",
            BoundsFailure,
        ),
    ] {
        let source = format!(
            "fn main() -> void {{ let @a = [1, 2, 3]; let max: usize = 18446744073709551615; let _ = {expr}; }}"
        );
        let result = execute(&source);
        assert!(
            matches!(&result, ExecutionOutcome::Aborted { reason, .. } if reason.kind == expected),
            "{expr}: {result:?}"
        );
    }
}

#[test]
fn a_live_lane_blocks_direct_access_to_its_elements() {
    let result = execute(
        r#"
        fn main() -> void {
            let @a = [1, 2, 3];
            let (lane, rest) = __split_lane(__lanes_mut(&mut a[..], 2));
            drop rest;
            a[2] = 0;
            drop lane;
        }
        "#,
    );
    assert!(
        matches!(
            &result,
            ExecutionOutcome::ResourceViolation { violation, .. }
                if matches!(violation.kind, ResourceErrorKind::ExclusiveConflict | ResourceErrorKind::ExternalSurvivor)
        ),
        "{result:?}"
    );
}

#[test]
fn retiring_a_lane_narrows_its_ancestors_to_the_last_sample() {
    let source = r#"
        fn main() -> void {
            let @a = [0, 1, 2, 3, 4, 5];
            let (first, rest) = __split_lane(__lanes_mut(&mut a[..], 3));
            let (middle, last) = __split_lane(move rest);
            let sample = &mut __strided_slice_mut(&mut *middle, 1, 1)[0];
            drop middle;
            drop first;
            drop last;
            a[0] = 11;
            a[1] = 12;
            a[2] = 13;
            *sample += 4;
            drop sample;
            #retained assert a[4] == 8;
        }
    "#;
    program::returned(execute(source));
    let invalid = source.replace("a[1] = 12", "a[4] = 12");
    assert!(matches!(
        execute(&invalid),
        ExecutionOutcome::ResourceViolation { .. }
    ));
}
