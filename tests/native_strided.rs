#![cfg(feature = "native")]

use some_lang::driver::{check_main, compile_source, CheckedProgram};
use some_lang::native::{build, build_with_inputs, BuildOptions, LinkInputs};
#[path = "support/native.rs"]
mod native;

fn checked(source: &str) -> CheckedProgram {
    let program = compile_source("strided.lang", source).unwrap();
    check_main(program, &Default::default()).unwrap()
}

#[test]
fn splitting_and_reborrowing_lanes_needs_no_allocation() {
    let program = checked(
        r#"
        import /os as os;

        fn mix(i: usize, a: &mut __Strided<f32>, b: &mut __Strided<f32>) -> void {
            let left = __strided_slice_mut(&mut *a, i, 1);
            let right = __strided_slice_mut(&mut *b, i, 1);
            left[0] += right[0];
            right[0] = 0.0;
        }

        fn main() -> void {
            // Keep the frame index unknown to the optimizer.
            let i = os::cpu_count() % 3;
            let @pcm: [f32; 9] = [0.0, 1.0, 10.0, 100.0, 2.0, 20.0, 200.0, 3.0, 30.0];
            {
                let channels = __lanes_mut(&mut pcm[1..], 3);
                let (a, rest) = __split_lane(move channels);
                let (b, rest2) = __split_lane(move rest);
                #remaining assert __lane_count(&*rest2) == 1;
                #stride assert __strided_stride(&*a) == 3;
                #length assert __strided_len(&*b) == 3;
                mix(i, move a, move b);
            }
            #sum assert pcm[1 + i * 3] == ((i + 1) * 11) as f32;
            #other assert pcm[2 + i * 3] == 0.0 && pcm[6] == 200.0;
        }
        "#,
    );
    native::expect(&program, &[false, true], 0, b"");
    assert_in_place_mix(&program);
}

fn assert_in_place_mix(program: &CheckedProgram) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("strided.ll");
    build(
        program,
        &path,
        BuildOptions {
            optimize: true,
            emit_llvm: true,
            ..Default::default()
        },
    )
    .unwrap();
    let ir = std::fs::read_to_string(path).unwrap();
    assert!(
        ir.contains("fadd "),
        "the sample update must remain observable"
    );
    for call in [
        "@malloc(",
        "@calloc(",
        "@realloc(",
        "@rt_borrow_loan(",
        "@rt_split_loans(",
        "@sl_generator(",
    ] {
        assert!(
            !ir.contains(call),
            "unexpected allocation in the isolated test: {call}"
        );
    }
}

#[test]
fn empty_suffixes_keep_physical_adjacency_at_maximum_stride() {
    let program = checked(
        r#"
        import /unwrap;

        fn split<T>(s: &mut __Strided<T>) -> &mut [T] {
            let (one, empty) = __split_strided(move s, 1);
            let head = __strided_slice_mut(move one, 0, 1);
            let tail = __strided_slice_mut(move empty, 0, 0);
            recombine_slices(move head, move tail).unwrap()
        }

        fn main() -> void {
            let max: usize = 18446744073709551615;
            let @xs = [1, 2, 3];
            let view = __strided_mut(&mut xs[1..], 0, max);
            let first = split(move view);
            first[0] = 9;
            drop first;
            #one assert xs[1] == 9 && xs[2] == 3;
            let lanes = __lanes_mut(&mut xs[1..2], max);
            let (lane, rest) = __split_lane(move lanes);
            let (empty, rest2) = __split_lane(move rest);
            #count assert __lane_count(&*rest2) == max - 2;
            let a = __strided_slice_mut(move lane, 0, 1);
            let b = __strided_slice_mut(move empty, 0, 0);
            let joined = recombine_slices(move a, move b).unwrap();
            #joined assert len(&*joined) == 1 && joined[0] == 9;
        }
        "#,
    );
    native::expect(&program, &[false, true], 0, b"");
}

#[test]
fn a_split_after_two_selections_preserves_physical_gaps() {
    let program = checked(
        r#"
        fn main() -> void {
            let @a: [i64; 10] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
            {
                let odd = __strided_mut(&mut a[1..], 0, 2);
                let sparse = __strided_select_mut(move odd, 1, 5, 2);
                #stride assert __strided_stride(&*sparse) == 4;
                let (first, last) = __split_strided(move sparse, 1);
                let x = __strided_slice_mut(move first, 0, 1);
                let y = __strided_slice_mut(move last, 0, 1);
                match (recombine_slices(move x, move y)) {
                    Result::Ok(_) => { abort(); },
                    Result::Err((left, right)) => {
                        left[0] += right[0];
                        right[0] = 0;
                    },
                }
            }
            #write assert a[3] == 10 && a[7] == 0 && a[5] == 5;
        }
        "#,
    );
    native::expect(&program, &[false, true], 0, b"");
}

#[test]
fn strided_views_retain_the_original_sample_addresses() {
    let program = checked(include_str!("support/native/strided_addresses.lang"));
    run_with_sample_addresses(&program);
}

#[test]
fn zipped_channels_mix_mid_and_side_without_copying_or_allocating() {
    let program = checked(
        r#"
        import /iter;
        import /os as os;
        import /slice;
        import /unwrap;

        extern "C" fn sample_address(sample: &f32) -> usize no_park;

        fn main() -> void {
            let x = (os::cpu_count() % 100 + 1) as f32;
            let @pcm: [f32; 6] = [x, 10.0, 2.0, x, 3.0, 30.0];
            let base = unsafe { sample_address(&pcm[0]) };
            let @i: usize = 0;
            {
                let @channels = split_lanes_mut(&mut pcm[..], 2);
                let @left = channels.take_lane().unwrap();
                let @right = channels.take_lane().unwrap();
                let @pairs = zip(left.items_mut(), right.items_mut());
                for ((a, b) in &mut pairs) {
                    let l = unsafe { sample_address(&*a) };
                    let r = unsafe { sample_address(&*b) };
                    #addresses assert l == base + i * 8 && r == l + 4;
                    let mid = (*a + *b) * 0.5;
                    let side = (*a - *b) * 0.5;
                    *a = mid;
                    *b = side;
                    i += 1;
                }
            }
            #count assert i == 3;
            #first assert pcm[0] == (x + 10.0) * 0.5 && pcm[1] == (x - 10.0) * 0.5;
            #second assert pcm[2] == (2.0 + x) * 0.5 && pcm[3] == (2.0 - x) * 0.5;
            #last assert pcm[4] == 16.5 && pcm[5] == -13.5;
        }
        "#,
    );
    run_with_sample_addresses(&program);
    assert_in_place_mix(&program);
}

fn run_with_sample_addresses(program: &CheckedProgram) {
    let dir = tempfile::tempdir().unwrap();
    let shim = dir.path().join("address.c");
    std::fs::write(
        &shim,
        r#"
        #include <stddef.h>
        #include <stdint.h>
        size_t sample_address(const float *sample) { return (uintptr_t)sample; }
        "#,
    )
    .unwrap();
    let inputs = LinkInputs {
        c_shims: vec![shim],
        ..Default::default()
    };
    // Only native calls pass the sample address directly to the C shim.
    for optimize in [false, true] {
        let output = dir.path().join("addresses");
        build_with_inputs(
            program,
            &output,
            BuildOptions {
                optimize,
                ..Default::default()
            },
            &inputs,
        )
        .unwrap();
        let result = native::run_binary(&output).unwrap();
        assert!(
            result.status.success(),
            "native optimize={optimize}: {result:?}"
        );
    }
}

#[test]
fn non_contiguous_runs_and_stride_overflow_abort() {
    for body in [
        "let _ = __strided(&data[..], 4, 2);",
        "let _ = __strided(&data[..], 0, 0);",
        "let _ = __strided_slice(view, 0, 2);",
        "let _ = __strided_slice(view, 1, 18446744073709551615);",
        "let _ = __strided_select(view, 0, 0, 18446744073709551615);",
        "let _ = __strided_select(view, 2, 1, 1);",
        "let _ = __strided_select(view, 0, 1, 0);",
    ] {
        let source = format!(
            "fn main() -> void {{ let data = [1, 2, 3]; let view = __strided(&data[..], 0, 2); {body} }}"
        );
        native::expect(&checked(&source), &[false, true], 3, b"");
    }
}
