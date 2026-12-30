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
    let ir = std::fs::read_to_string(path).unwrap();
    for legacy in [
        "%struct.rt_cell",
        "@rt_agg(",
        "@rt_field(",
        "@rt_index(",
        "@rt_bits(",
        "@rt_scalar(",
    ] {
        assert!(!ir.contains(legacy), "legacy ABI in generated IR: {legacy}");
    }
    ir
}

fn main_body<'a>(checked: &CheckedProgram, ir: &'a str) -> &'a str {
    let id = checked.program.body_of[&checked.program.entry_value("main").unwrap().def_id];
    let name = format!("@sl_body_{}_", id.index());
    let main = ir
        .split("\ndefine ")
        .find(|f| f.lines().next().unwrap().contains(&name))
        .unwrap();
    main.split_once("\n}").unwrap().0
}

#[test]
fn recursive_shared_links_without_loans_or_hooks_drop_in_place() {
    let checked = check(
        r#"
        import /unwrap;
        struct Node<T> { next: Option<Shared<Node<T>>>; value: T; }
        fn main() -> void {
            {
                let head = shared(Node { next: Option::None, value: 1 });
                let other = retain(&head);
                let @claim = try_claim(&head).unwrap();
                match (try_claim(&other)) {
                    Option::Some(c) => { publish(move c); abort(); },
                    Option::None => {},
                }
                (*claim_mut(&mut claim)).value = 2;
                publish(move claim);
                let @last = try_claim(&other).unwrap();
                if ((*claim_mut(&mut last)).value != 2) { abort(); }
                publish(move last);
            }
        }
        "#,
        b"",
    );
    let ir = llvm(&checked, false);
    let body = main_body(&checked, &ir);
    assert!(!body.contains("@rt_cleanup("), "{body}");
    assert!(!body.contains("@sl_poll("), "{body}");
}

#[test]
fn recursive_shared_links_keep_cleanup_dependencies_of_their_payload() {
    let checked = check(
        r#"
        import /fmt/raw as out;
        struct Reader { data: &i64; }
        drop(r: &mut Reader) { out::write_i64(*(*r).data); }
        struct Node<T> { next: Option<Shared<Node<T>>>; value: T; }
        fn main() -> void {
            {
                let owner = [9];
                let head = shared(Node { next: Option::None, value: Reader { data: &owner[0] } });
            }
        }
        "#,
        b"9",
    );
    let ir = llvm(&checked, false);
    let body = main_body(&checked, &ir);
    assert!(body.contains("@rt_cleanup("), "{body}");
}

#[test]
fn shared_enum_cleanup_keeps_variant_fields_and_user_destructors() {
    check(
        r#"
        import /fmt/raw as out;
        struct Token { id: i64; }
        drop(t: &mut Token) { out::write_i64((*t).id); }
        enum Slot { Empty, Filled(Token) }
        drop(slot: &mut Slot) { out::write_bytes("D"); }
        fn main() -> void {
            let empty = shared(Slot::Empty);
            drop empty;
            let filled = shared(Slot::Filled(Token { id: 7 }));
            drop filled;
            let owned = shared(Option::Some(Token { id: 8 }));
            drop owned;
        }
        "#,
        b"DD78",
    );
}

#[test]
fn only_the_active_variant_can_release_the_last_handle() {
    check(
        r#"
        import /fmt/raw as out;
        import /unwrap;
        struct Token { value: i64; }
        drop(t: &mut Token) { out::write_i64((*t).value); }
        enum Slot { Handle(Shared<Token>), Number(i64) }
        fn main() -> void {
            let handle = shared(Token { value: 7 });
            let claim = try_claim(&handle).unwrap();
            let @slot = Slot::Handle(move handle);
            slot = Slot::Number(42);
            drop slot;
            out::write_bytes("|");
            publish(move claim);
        }
        "#,
        b"|7",
    );
}

#[test]
fn recursive_array_element_layout_is_resolved_at_allocation() {
    check(
        r#"
        import /fmt/raw as out;
        struct Branch<T> { children: Array<Branch<Array<T>>>; value: T; }
        fn main() -> void {
            let leaf: Branch<Array<i64>> = Branch {
                children: array::<Branch<Array<Array<i64>>>>(), value: [7, 8]
            };
            let @tree: Branch<i64> = Branch {
                children: array::<Branch<Array<i64>>>(), value: 3
            };
            push(&mut tree.children, move leaf);
            out::write_i64(tree.children[0].value[1] + tree.value);
        }
        "#,
        b"11",
    );
}

#[test]
fn a_slice_leaf_receives_a_pointer_and_length_and_loads_bytes_directly() {
    let checked = check(
        r#"
        import /fmt/raw as out;
        fn first(xs: &[u8]) -> u8 { xs[0] }
        fn main() -> void {
            let bytes: Array<u8> = [65, 66];
            out::write_i64(first(&bytes[1..]) as i64);
        }
        "#,
        b"66",
    );
    let ir = llvm(&checked, false);
    let id = checked.program.body_of[&checked.program.entry_value("first").unwrap().def_id];
    let name = format!("define internal i8 @sl_native_{}_", id.index());
    let function = ir.split_once(&name).unwrap().1.split_once("\n}").unwrap().0;
    assert!(
        function
            .lines()
            .next()
            .unwrap()
            .contains("(ptr %0, i64 %1)"),
        "{function}"
    );
    assert!(function.contains("load i8, ptr"), "{function}");
    assert!(!function.contains("call void @rt_drop("), "{function}");
    assert!(!function.contains("@rt_borrow_loan("), "{function}");
    assert!(ir.contains("icmp ult i64"), "missing bounds check");
}

#[test]
fn products_cross_direct_recursive_and_erased_calls() {
    let source = r#"
        import /fmt/raw as out;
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
            if (v.ok) { out::write_i64(a + b); }
            let f: fn(Sample, i64) -> Sample = step;
            let @p = f(v, 2);
            let x = &mut p.a;
            *x += 1;
            drop x;
            out::write_i64(step(p, 1).a);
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
    assert!(!repeat.contains("@rt_copy("), "{repeat}");
}

#[test]
fn packed_elements_support_moves_growth_and_escaping_mutable_references() {
    let source = r#"
        import /fmt/raw as out;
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
            out::write_i64(a[0]);
            out::write_i64(a[1]);
            let x = move a[2];
            a[2] = x + 10;
            out::write_i64(a[2]);
            clear(&mut a);
            push(&mut a, 7);
            out::write_i64(a[0]);
        }
    "#;
    let checked = check(source, b"235137");
    let ir = llvm(&checked, false);
    assert!(ir.contains("call void @rt_array_init("));
    assert!(ir.contains("call ptr @rt_array_append("));
    assert!(!ir.contains("call void @prelude_push("));
    assert!(!ir.contains("call ptr @rt_borrow_loan("));
}

#[test]
fn generic_push_preserves_nan_payloads_signed_zero_and_boolean_elements() {
    check(
        r#"
        import /fmt/raw as out;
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
            out::write_bytes("ok");
        }
        "#,
        b"ok",
    );
}

#[test]
fn live_slice_tracking_is_preserved_for_recombination() {
    let source = r#"
        import /fmt/raw as out;
        import /unwrap;
        fn main() -> void {
            let @a = [1, 2, 3, 4];
            let (left, right) = split_at(&mut a[..], 2);
            for (x in &mut *left) { *x += 1; }
            let xs = recombine_slices(move left, move right).unwrap();
            out::write_i64(xs[0] + xs[3]);
        }
    "#;
    let checked = check(source, b"6");
    assert!(llvm(&checked, false).contains("call ptr @rt_borrow_loan("));
}

#[test]
fn removing_clearing_and_reusing_slots_destroys_each_owner_once() {
    check(
        r#"
        import /fmt/raw as out;
        struct Token { id: i64; }
        drop(t: &mut Token) { out::write_i64((*t).id); }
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
        import /fmt/raw as out;
        fn letter() -> &u8 { let text = "abcdef"; &text[2] }
        fn main() -> void {
            let x = letter();
            let y = letter();
            out::write_i64((*x + *y) as i64);
            let tail = &"zzz123!"[3..6];
            out::write_bytes(tail);
        }
    "#,
        b"198123",
    );
}

#[test]
fn a_borrowed_sum_has_no_per_element_heap_allocation() {
    let source = r#"
        import /fmt/raw as out;
        fn sum(xs: &[u8]) -> i64 {
            let @total = 0;
            for (x in xs) { total += *x as i64; }
            total
        }
        fn main() -> void { out::write_i64(sum("abc")); }
    "#;
    let checked = check(source, b"294");
    let ir = llvm(&checked, true);
    // The optimizer may inline the entire sum into the language entry.
    for name in ["main", "sum"] {
        let id = checked.program.body_of[&checked.program.entry_value(name).unwrap().def_id];
        let prefix = if name == "sum" {
            "sl_native"
        } else {
            "sl_body"
        };
        let symbol = format!("@{prefix}_{}_", id.index());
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
