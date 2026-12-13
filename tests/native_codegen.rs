#![cfg(feature = "native")]

use some_lang::driver::{check_main, compile_source, CheckedProgram};
use some_lang::native::{build, BuildOptions};
#[path = "support/native.rs"]
mod native;

fn check(source: &str, expected: &[u8]) -> CheckedProgram {
    let program = compile_source("codegen.lang", source).unwrap();
    let checked = check_main(program, &Default::default()).unwrap();
    native::expect(&checked, &[false, true], 0, expected);
    checked
}

fn llvm(checked: &CheckedProgram, optimize: bool) -> String {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("program.ll");
    build(
        checked,
        &path,
        BuildOptions {
            emit_llvm: true,
            optimize,
            ..Default::default()
        },
    )
    .unwrap();
    std::fs::read_to_string(path).unwrap()
}

#[test]
fn products_cross_direct_recursive_and_erased_calls() {
    let source = r#"
        struct Sample { a: i64; b: f64; ok: bool; }
        fn step(s: Sample, delta: i64) -> Sample {
            Sample { a: s.a + delta, b: s.b + 1.5, ok: !s.ok }
        }
        fn repeat(s: Sample, n: i64) -> Sample {
            if (n == 0) { s } else { repeat(step(s, n), n - 1) }
        }
        fn pair(s: Sample) -> (i64, i64) { (s.a, s.b as i64) }
        fn main() -> void {
            let v = repeat(Sample { a: 3, b: 0.0, ok: true }, 4);
            let (a, b) = pair(v);
            if (v.ok) { print_i64(a + b); }
            let f: fn(Sample, i64) -> Sample = step;
            let @p = f(v, 2);
            let x = &mut p.a;
            *x += 1;
            drop x;
            print_i64(step(p, 1).a);
        }
    "#;
    let checked = check(source, b"1917");
    let ir = llvm(&checked, false);
    let repeat = ir
        .split("define internal { i64, double, i1 } @sl_scalar_")
        .filter_map(|f| f.split_once("\n}").map(|(body, _)| body))
        .find(|body| {
            body.contains("call { i64, double, i1 } @sl_scalar_") && body.contains("insertvalue")
        })
        .expect("recursive scalar body");
    assert!(!repeat.contains("%struct.rt_cell"), "{repeat}");
    assert!(!repeat.contains("@rt_agg("), "{repeat}");
}

#[test]
fn packed_elements_support_moves_growth_and_escaping_mutable_references() {
    let source = r#"
        fn replace<T>(p: &mut T, incoming: T) -> T {
            let old = move *p;
            *p = move incoming;
            move old
        }
        fn first(xs: &mut Array<i64>) -> &mut i64 { &mut xs[0] }
        fn main() -> void {
            let @xs = [1, 2, 3];
            let r = first(&mut xs);
            let @a = move xs;
            let old = replace(&mut *r, 20);
            *r += old;
            drop r;
            for (i in 3..200) { push(&mut a, i); }
            let removed = remove(&mut a, 1);
            for (x in &mut a[0..2]) { *x += removed; }
            print_i64(a[0]);
            print_i64(a[1]);
            let x = move a[2];
            a[2] = x + 10;
            print_i64(a[2]);
            clear(&mut a);
            push(&mut a, 7);
            print_i64(a[0]);
        }
    "#;
    let checked = check(source, b"235137");
    let ir = llvm(&checked, false);
    assert!(ir.contains("call ptr @rt_scalar_array("));
    assert!(ir.contains("call void @rt_push_bits("));
    assert!(!ir.contains("call void @prelude_push("));
    assert!(!ir.contains("call void @rt_track_loans("));
}

#[test]
fn generic_push_preserves_nan_payloads_signed_zero_and_boolean_elements() {
    check(
        r#"
        fn append<T>(xs: &mut Array<T>, item: T) -> void { push(xs, move item); }
        fn main() -> void {
            let @floats = array::<f32>();
            let bits: u32 = 2143289345;
            append(&mut floats, bit_cast(bits));
            append(&mut floats, -0.0);
            let nan: u32 = bit_cast(remove(&mut floats, 0));
            let zero: u32 = bit_cast(floats[0]);
            if (nan != bits || zero != 2147483648) { abort(); }
            let @flags = [true, false];
            append(&mut flags, true);
            for (b in &mut flags[..]) { *b = !*b; }
            if (flags[0] || !flags[1] || flags[2]) { abort(); }
            print("ok");
        }
        "#,
        b"ok",
    );
}

#[test]
fn live_slice_tracking_is_preserved_for_recombination() {
    let source = r#"
        fn main() -> void {
            let @a = [1, 2, 3, 4];
            let (left, right) = split_at(&mut a[..], 2);
            for (x in &mut *left) { *x += 1; }
            match (recombine_slices(move left, move right)) {
                Result::Ok(xs) => { print_i64(xs[0] + xs[3]); },
                Result::Err(_) => abort(),
            }
        }
    "#;
    let checked = check(source, b"6");
    assert!(llvm(&checked, false).contains("call void @rt_track_loans("));
}

#[test]
fn removing_clearing_and_reusing_slots_destroys_each_owner_once() {
    check(
        r#"
        struct Token { id: i64; }
        drop(t: &mut Token) { print_i64((*t).id); }
        fn main() -> void {
            let @a = [Token { id: 1 }, Token { id: 2 }];
            push(&mut a, Token { id: 3 });
            let t = remove(&mut a, 0);
            drop t;
            push(&mut a, Token { id: 4 });
            clear(&mut a);
            push(&mut a, Token { id: 5 });
        }
    "#,
        b"12345",
    );
}

#[test]
fn literal_element_references_outlive_the_local_slice() {
    check(
        r#"
        fn letter() -> &u8 { let text = "abcdef"; &text[2] }
        fn main() -> void {
            let x = letter();
            let y = letter();
            print_i64((*x + *y) as i64);
            let tail = &"zzz123!"[3..6];
            print(tail);
        }
    "#,
        b"198123",
    );
}

#[test]
fn a_borrowed_sum_has_no_per_element_heap_allocation() {
    let source = r#"
        fn sum(xs: &[u8]) -> i64 {
            let @total = 0;
            for (x in xs) { total += *x as i64; }
            total
        }
        fn main() -> void { print_i64(sum("abc")); }
    "#;
    let checked = check(source, b"294");
    let ir = llvm(&checked, true);
    // The optimizer may inline the entire sum into the language entry.
    for name in ["main", "sum"] {
        let id = checked.program.body_of[&checked.program.definitions.value(name).unwrap().def_id];
        let symbol = format!("@sl_body_{}_", id.index());
        let function = ir
            .split("\ndefine ")
            .find(|f| f.lines().next().unwrap().contains(&symbol));
        if name == "main" {
            assert!(function.is_some());
        }
        if let Some(function) = function {
            let body = function.split_once("\n}").unwrap().0;
            for call in [
                "@calloc(",
                "@malloc(",
                "@new_loan(",
                "@rt_borrow(",
                "@prelude_len(",
            ] {
                assert!(!body.contains(call), "{body}");
            }
        }
    }
}

#[test]
fn full_width_add_and_subtract_still_abort_on_overflow() {
    for expr in [
        "9223372036854775807 + 1",
        "((-9223372036854775807) - 1) - 1",
        "(~(0 as u64)) + 1",
        "(0 as u64) - 1",
    ] {
        let source = format!(r#"fn main() -> void {{ let x = {expr}; }}"#);
        let program = compile_source("overflow.lang", &source).unwrap();
        let checked = check_main(program, &Default::default()).unwrap();
        native::expect(&checked, &[false, true], 3, b"");
    }
}
