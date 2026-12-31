//! Exercise the public /slice API through the checker and the interpreter.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode, TypeCode};
use some_lang::driver::compile_source;

#[test]
fn shared_views_compose_logical_bounds_and_create_fresh_cursors() {
    program::run(
        "readers.lang",
        r#"
        import /slice;
        import /iter;
        import /unwrap;

        fn main() -> void {
            let xs: [i64; 7] = [90, 0, 1, 2, 3, 4, 5];
            let input = &xs[1..];
            let left = input.strided(0, 2);
            let right = input.strided(1, 2);
            #layout assert right.len() == 3 && right.stride() == 2;
            #value assert *right.get(2).unwrap() == 5;
            match (right.get(3)) { Option::Some(_) => abort(), Option::None => {}, }
            match (right.as_slice()) { Option::Some(_) => abort(), Option::None => {}, }
            let sub = right.subview(1, 3).step_by(2);
            #single assert sub.stride() == 4 && sub.as_slice().unwrap()[0] == 3;
            #empty assert len(right.subview(3, 3).as_slice().unwrap()) == 0;
            #empty2 assert input.strided(6, 9).len() == 0;
            #unit assert input.strided(1, 1).as_slice().unwrap()[2] == 3;
            let @a = left.items();
            let @b = left.items();
            #one assert *a.next().unwrap() == 0 && *a.next().unwrap() == 2;
            #two assert *b.next().unwrap() == 0 && *left.at(0) == 0;
            #total assert left.items().fold(0, |n, v| n + *v) == 6;
        }
        "#,
    );
}

#[test]
fn exclusive_subviews_return_access_and_never_expose_skipped_elements() {
    program::run(
        "writers.lang",
        r#"
        import /slice;
        import /unwrap;

        fn main() -> void {
            let @samples = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
            {
                let @lane = samples[..].strided_mut(1, 2);
                #layout assert lane.len() == 5 && lane.stride() == 2;
                match (lane.get_mut(5)) { Option::None => {}, _ => abort(), }
                match (lane.as_mut_slice()) { Option::None => {}, _ => abort(), }
                {
                    let @segment = lane.subview_mut(1, 5);
                    let @sparse = segment.step_by_mut(2);
                    #stride assert sparse.stride() == 4;
                    #read assert *sparse.as_view().at(1) == 7;
                    let (@a, @b) = (move sparse).split_at(1);
                    let first = a.as_mut_slice().unwrap();
                    let last = b.as_mut_slice().unwrap();
                    match (recombine_slices(move first, move last)) {
                        Result::Ok(_) => abort(),
                        Result::Err((x, y)) => { x[0] += y[0]; y[0] = 0; },
                    }
                }
                *lane.get_mut(0).unwrap() += 1;
                #updated assert *lane.as_view().at(0) == 2;
            }
            #write assert samples[1] == 2 && samples[3] == 10 && samples[7] == 0 && samples[5] == 5;
        }
        "#,
    );
}

#[test]
fn recombination_preserves_separation_from_a_third_lane_on_both_edges() {
    let source = r#"
        import /slice;
        import /unwrap;

        fn main() -> void {
            let @xs = [1, 2, 3];
            {
                let @lanes = split_lanes_mut(&mut xs[..], 3);
                let @a = lanes.take_lane().unwrap();
                let @b = lanes.take_lane().unwrap();
                let @c = lanes.take_lane().unwrap();
                let first = a.as_mut_slice().unwrap();
                let third = c.as_mut_slice().unwrap();
                match (recombine_slices(move first, move third)) {
                    Result::Ok(_) => abort(),
                    Result::Err((x, z)) => {
                        let y = b.at_mut(0);
                        x[0] += *y;
                        z[0] *= *y;
                        *y = 0;
                    },
                }
                let one = a.as_mut_slice().unwrap();
                let two = b.as_mut_slice().unwrap();
                let merged = recombine_slices(move one, move two).unwrap();
                let other = c.at_mut(0);
                merged[1] = *other;
                *other = 1;
            }
            #ok assert xs[0] == 3 && xs[1] == 6 && xs[2] == 1;
        }
    "#;
    program::run("recombine_lanes.lang", source);
    for lane in ["a", "b"] {
        let overlap = source.replace("other = c.at_mut", &format!("other = {lane}.at_mut"));
        program::capability_rejection("merged_overlap.lang", &overlap);
    }
}

#[test]
fn several_readers_can_borrow_a_downgraded_view() {
    program::run(
        "shared_view.lang",
        r#"
        import /slice;

        fn main() -> void {
            let @xs = [1, 10, 2, 20];
            let @lane = xs[..].strided_mut(1, 2);
            let read = lane.as_view();
            let a = read.at(0);
            let b = read.at(1);
            #values assert *a == 10 && *b == 20;
            *lane.at_mut(1) = 30;
        }
        "#,
    );
}

#[test]
fn a_reference_read_through_a_view_keeps_the_selected_lender_alive() {
    let source = r#"
        import /slice;

        fn main() -> void {
            let a = 1;
            let @b = 2;
            let @p: &i64;
            {
                let values = [&a, &b];
                let view = values[..].strided(1, 2);
                p = *view.at(0);
            }
            #check assert *p == 2;
        }
    "#;
    program::run("selected_reference.lang", source);
    program::capability_rejection(
        "borrowed_reference.lang",
        &source.replace("#check", "b = 8; #check"),
    );
}

#[test]
fn disjoint_elements_can_remain_live_across_later_lane_extractions() {
    program::run(
        "simultaneous_lanes.lang",
        r#"
        import /slice;
        import /unwrap;

        fn main() -> void {
            let @xs = [1, 2, 3, 4, 5, 6];
            let @lanes = split_lanes_mut(&mut xs[..], 3);
            let @a = lanes.take_lane().unwrap();
            let first = a.at_mut(0);
            let @b = lanes.take_lane().unwrap();
            let second = b.at_mut(1);
            let @c = lanes.take_lane().unwrap();
            let third = c.at_mut(0);
            *first += *second;
            *second += *third;
            *third *= *first;
            drop a; drop b; drop c; drop lanes;
            #result assert xs[0] == 6 && xs[4] == 8 && xs[2] == 18;
        }
        "#,
    );
}

#[test]
fn splitting_one_lane_does_not_revoke_the_other_lane() {
    program::run(
        "halves.lang",
        r#"
        import /slice;
        import /unwrap;

        fn main() -> void {
            let @xs = [1, 2, 3, 4, 5, 6];
            {
                let @lanes = split_lanes_mut(&mut xs[..], 2);
                let @l = lanes.take_lane().unwrap();
                let @r = lanes.take_lane().unwrap();
                let (@x, @y) = (move l).split_at(1);
                let first = x.at_mut(0);
                let other = r.at_mut(0);
                let last = y.at_mut(1);
                *first += *other;
                *other = *last;
                *last = 0;
            }
            #result assert xs[0] == 3 && xs[1] == 5 && xs[4] == 0;
        }
        "#,
    );
}

#[test]
fn lane_iteration_visits_every_cell_once_even_with_partial_frames() {
    program::run(
        "iterate.lang",
        r#"
        import /slice;

        fn mark(xs: &mut [i64], width: usize) -> usize {
            let @lanes = split_lanes_mut(move xs, width);
            let @c: usize = 0;
            for (@lane in &mut lanes) {
                #stride assert lane.stride() == width;
                let @items = lane.items_mut();
                for (x in &mut items) { *x += (1 + c) as i64; }
                c += 1;
            }
            #end assert lanes.len() == 0;
            c
        }

        fn main() -> void {
            for (width in 1..6) {
                for (n in 0..9) {
                    let @xs = [0, 0, 0, 0, 0, 0, 0, 0, 0];
                    #count assert mark(&mut xs[..n], width) == width;
                    for (i in 0..n) { #value assert xs[i] == (i % width + 1) as i64; }
                    #end assert xs[n] == 0;
                }
            }
        }
        "#,
    );
}

#[test]
fn different_buffers_keep_their_own_grants_through_identical_call_sites() {
    program::run(
        "independent_buffers.lang",
        r#"
        import /slice;
        import /unwrap;

        fn main() -> void {
            let @xs = [1, 2, 3, 4];
            let @ys = [5, 6, 7, 8];
            {
                let @lx = split_lanes_mut(&mut xs[..], 2);
                let @ly = split_lanes_mut(&mut ys[..], 2);
                let @x = lx.take_lane().unwrap();
                let @y = ly.take_lane().unwrap();
                let first = x.at_mut(0);
                let other = y.at_mut(0);
                *first += *other;
                *other = 0;
            }
            #result assert xs[0] == 6 && ys[0] == 0;
        }
        "#,
    );
}

#[test]
fn dropping_a_view_releases_just_its_source() {
    program::run(
        "release_one_view.lang",
        r#"
        import /slice;

        fn main() -> void {
            let @xs = [1, 2, 3, 4];
            let @ys = [5, 6, 7, 8];
            {
                let @x = strided_mut(&mut xs[..], 0, 2);
                let @y = strided_mut(&mut ys[..], 0, 2);
                drop x;
                xs[0] += *y.at_mut(0);
                *y.at_mut(0) = 0;
            }
            #result assert xs[0] == 6 && ys[0] == 0;
        }
        "#,
    );
}

#[test]
fn two_lanes_can_exchange_owned_elements_by_replacement() {
    program::run(
        "exchange.lang",
        r#"
        import /mem as mem;
        import /slice;
        import /unwrap;

        fn main() -> void {
            let @a = [boxed(1), boxed(2), boxed(3), boxed(4)];
            {
                let @lanes = split_lanes_mut(&mut a[..], 2);
                let @even = lanes.take_lane().unwrap();
                let @odd = lanes.take_lane().unwrap();
                let x = even.at_mut(1);
                let y = odd.at_mut(0);
                let tmp = mem::replace(move x, boxed(5));
                let other = mem::replace(move y, move tmp);
                *even.at_mut(1) = move other;
            }
            #result assert *a[2] == 2 && *a[1] == 3 && *a[0] == 1 && *a[3] == 4;
        }
        "#,
    );
}

#[test]
fn workers_can_own_different_lanes_until_join() {
    program::run(
        "worker.lang",
        r#"
        import /slice;
        import /unwrap;

        fn adjust(@lane: StridedViewMut<i64>, by: i64) -> void {
            let @items = lane.items_mut();
            for (sample in &mut items) { *sample += by; }
        }

        fn main() -> void {
            let @pcm = [1, 10, 2, 20, 3, 30];
            {
                let @channels = split_lanes_mut(&mut pcm[..], 2);
                let left = channels.take_lane().unwrap();
                let right = channels.take_lane().unwrap();
                let l = spawn(|| with (part = move left) adjust(move part, 2));
                let r = spawn(|| with (part = move right) adjust(move part, 5));
                join(move l);
                join(move r);
            }
            #left assert pcm[0] == 3 && pcm[2] == 4 && pcm[4] == 5;
            #right assert pcm[1] == 15 && pcm[3] == 25 && pcm[5] == 35;
        }
        "#,
    );
}

#[test]
fn sending_a_view_obeys_the_element_thread_contract() {
    for (bound, view) in [
        (
            "Send",
            "let @lanes = xs[..].split_lanes_mut(2); let x = lanes.take_lane().unwrap();",
        ),
        ("Send", "let x = xs[..].split_lanes_mut(2);"),
        ("Sync", "let x = xs[..].strided(1, 2);"),
    ] {
        let source = format!(
            r#"
            import /slice;
            import /unwrap;

            struct Local {{ value: i64; }}
            impl !{bound} for Local;

            fn main() -> void {{
                let @xs = [Local {{ value: 1 }}, Local {{ value: 2 }}];
                {view}
                let t = spawn(|| with (v = move x) v.len());
                let _ = join(move t);
            }}
            "#
        );
        let ds = program::capability_rejection("thread_bound.lang", &source);
        assert!(ds
            .iter()
            .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::ThreadSafety)));
    }
}

#[test]
fn the_parent_must_avoid_every_lane_captured_by_a_worker() {
    let source = r#"
        import /slice;
        import /unwrap;

        fn main() -> void {
            let @a = [1, 10, 100, 2, 20, 200];
            {
                let @lanes = split_lanes_mut(&mut a[..], 3);
                let @first = lanes.take_lane().unwrap();
                let @second = lanes.take_lane().unwrap();
                let @third = lanes.take_lane().unwrap();
                let t = spawn(|| with (x = first.at_mut(0), y = second.at_mut(0)) {
                    *x += *y;
                    *y = 0;
                });
                *third.at_mut(0) += 1;
                join(move t);
            }
            #result assert a[0] == 11 && a[1] == 0 && a[2] == 101;
        }
    "#;
    program::run("separate_worker.lang", source);
    for channel in ["first", "second"] {
        let overlap = source.replace("*third.at_mut", &format!("*{channel}.at_mut"));
        let ds = program::capability_rejection("overlap.lang", &overlap);
        assert!(ds
            .iter()
            .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)));
    }
}

#[test]
fn separation_never_authorizes_access_through_the_wrong_holder() {
    let prefix = r#"
        import /slice;
        import /unwrap;

        fn main() -> void {
            let @xs = [1, 2, 3, 4];
            let @lanes = split_lanes_mut(&mut xs[..], 2);
            let @a = lanes.take_lane().unwrap();
            let @b = lanes.take_lane().unwrap();
    "#;
    for body in [
        "let x = a.at_mut(0); let y = a.at_mut(0); *x += *y;",
        "let @p = a.items_mut(); let @q = a.items_mut(); *p.next().unwrap() = *q.next().unwrap();",
        "let @it = a.items_mut(); let x = it.next().unwrap(); let y = it.next().unwrap(); *x += *y;",
        "let x = a.as_view(); *a.at_mut(0) = 0; let val = *x.at(0);",
        "let @sub = a.subview_mut(0, 2); *a.at_mut(0) = 3; *sub.at_mut(0) = 0;",
        "let x = a.at_mut(0); let y = b.at_mut(0); *x += *y; let z = b.at_mut(0); *y = *z;",
        "let x = a.at_mut(0); b = move a; *b.at_mut(0) = *x;",
        "drop lanes; drop b; xs[0] = 0; *a.at_mut(0) = 1;",
        "push(&mut xs, 7); *a.at_mut(0) = 7;",
        "let t = spawn(|| with (x = move a) { let @v = move x; *v.at_mut(0) = 0; }); xs[0] = 21; join(move t);",
    ] {
        let ds = program::capability_rejection("conflict.lang", &format!("{prefix}{body} }}"));
        assert!(
            ds.iter().any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)),
            "{body}: {ds:?}"
        );
    }
}

#[test]
fn a_view_cannot_outlive_its_owner() {
    let ds = program::capability_rejection(
        "escape.lang",
        r#"
        import /slice;

        fn invalid() -> StridedViewMut<i64> {
            let @xs = [1, 2, 3];
            strided_mut(&mut xs[..], 0, 2)
        }

        fn main() -> void { let @v = invalid(); *v.at_mut(0) = 3; }
    "#,
    );
    assert!(ds
        .iter()
        .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::SurvivingDependency)));
}

#[test]
fn only_references_can_carry_an_opaque_sequence_target() {
    for source in [
        "fn f(x: __Strided<i64>) -> void {}",
        "fn f(x: &(__Lanes<i64>, i64)) -> void {}",
        "fn f(x: &Option<__Strided<i64>>) -> void {}",
        r#"extern "C" fn access(x: &__Strided<i64>) -> void;"#,
        r#"extern "C" fn access(x: &mut __Lanes<i64>) -> void;"#,
        "fn f(x: &mut __Strided<i64>) -> void { drop *x; }",
        "fn f(x: &mut __Lanes<i64>) -> void { let v = move *x; *x = move v; }",
        "fn f(x: &mut __Strided<i64>) -> &mut [i64] { move x }",
        "fn take<T>(v: &mut T) -> void { let x = move *v; *v = move x; }
         fn f(x: &mut __Strided<i64>) -> void { take(move x); }",
        "import /slice; fn f(x: StridedViewMut<i64>) -> void { let y = x; }",
        "import /slice; fn f(x: LanesMut<i64>) -> void { let y = x; }",
        "import /slice; fn f(x: StridedViewMut<i64>) -> void { let y = move x.data; }",
    ] {
        let ds = compile_source("opaque.lang", &format!("{source}\nfn main() -> void {{}}"))
            .err()
            .unwrap_or_else(|| panic!("unexpectedly typed {source}"));
        assert!(
            ds.iter()
                .any(|d| d.code == DiagnosticCode::Type(TypeCode::Mismatch)),
            "{source}: {ds:?}"
        );
    }
}
