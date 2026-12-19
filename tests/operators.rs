//! Operator syntax must have the same type, ownership and evaluation behavior
//! as the selected operation. Primitive expressions keep their MIR semantics.
#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

fn expect(source: &str, output: &[u8]) {
    let checked = program::checked("operators.lang", source);
    native::expect(&checked, &[false, true], 0, output);
}

fn reject(source: &str, message: &str) {
    let errors = some_lang::compile_source("invalid.lang", source).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(message)),
        "{errors:?}"
    );
}

#[test]
fn heterogeneous_results_and_reversed_operands_use_the_same_open_operation() {
    expect(
        r#"
        import /ops as ops;
        struct Distance { n: i32; }
        fn add(n: i64) -> i64 { n + 1 }
        impl ops::add(a: Distance, b: Distance) -> Distance { Distance { n: a.n + b.n } }
        impl mul(a: Distance, b: i32) -> Distance { Distance { n: a.n * b } }
        impl mul(a: i32, b: Distance) -> Distance { b * a }
        impl mul(a: Distance, b: Distance) -> i32 { a.n * b.n }
        impl neg(a: Distance) -> Distance { Distance { n: -a.n } }
        impl pos(a: Distance) -> i32 { a.n }
        fn product<L: mul<R, O = _>, R>(a: L, b: R) -> O { move a * move b }
        fn main() -> void {
            let d = Distance { n: 3 };
            let sum = 2*d + d*4;
            if (+sum != 18 || (-sum).n != -18 || sum*d != 54) { abort(); }
            if (product(2, d).n != 6 || product(d, d) != 9) { abort(); }
            if (ops::add(d, d).n != 6 || add(1) != 2) { abort(); }
        }
        "#,
        b"",
    );
}

#[test]
fn literal_widths_flow_through_calls_bounds_and_symbols() {
    expect(
        r#"
        struct Offset { n: i32; }
        impl add(a: Offset, b: i32) -> i32 { a.n + b }
        impl add(a: Offset, b: f32) -> f32 { a.n as f32 + b }
        impl lt(a: &Offset, b: &i32) -> bool { (*a).n < *b }
        fn plus<L: add<R, O = _>, R>(a: L, b: R) -> O { move a + move b }
        fn main() -> void {
            let point = Offset { n: 1 };
            let offset = 2;
            if (point + offset != 3 || !lt(&point, &offset)) { abort(); }
            let amount = if (true) { 2 } else { 3 };
            if (!(point < amount)) { abort(); }
            if (point+2 != 3 || point+2.0 != 3.0) { abort(); }
            if (add(point, -2) != -1 || plus(point, 0.5) != 1.5) { abort(); }
            let x: u8 = 2;
            let @y: u8 = plus(1, 2);
            add_assign(&mut y, 3);
            if (x+1 != 3 || 1+x != 3 || add(x, 1) != 3 || add(1, x) != 3 || y != 6) { abort(); }
            let unit = 1;
            let narrow: u8 = unit;
            if (add(unit, unit) != x || narrow != 1) { abort(); }
            let end: usize = 3;
            for (i in 0..end) { if (i + end < 3) { abort(); } }
            for (i in 0..3) { if (i + end < 3) { abort(); } }
            let f: fn(i8, i8) -> i8 = add;
            if (f(-128, 127) != -1 || x`add`3 != 5 || 2`f`3 != 5) { abort(); }
        }
        "#,
        b"",
    );
}

#[test]
fn compound_assignment_evaluates_the_place_once_before_the_value() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Count { value: Box<i64>; }
        impl add_assign(a: &mut Count, b: i64) { *(*a).value += b; }
        fn index() -> usize { out::write_i64(1); 0 }
        fn increment() -> i64 { out::write_i64(2); 3 }
        fn main() -> void {
            let @counts = [Count { value: boxed(10) }];
            counts[index()] += increment();
            out::write_i64(*counts[0].value);
        }
        "#,
        b"1213",
    );
}

#[test]
fn comparisons_borrow_places_and_clean_up_fresh_operands() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Key { id: i64; }
        drop(key: &mut Key) { out::write_i64((*key).id); }
        impl cmp(a: &Key, b: &Key) { cmp(&(*a).id, &(*b).id) }
        fn make(id: i64) -> Key { out::write_i64(id); Key { id: id } }
        fn index() -> usize { out::write_i64(6); 0 }
        fn main() -> void {
            let keys = [Key { id: 1 }];
            if (!(keys[index()] < make(2))) { abort(); }
            if (!(make(3) <= make(4))) { abort(); }
            out::write_i64(keys[0].id);
        }
        "#,
        b"622344311",
    );
}

#[test]
fn total_order_provides_equality_and_partial_order_keeps_unordered_values() {
    expect(
        r#"
        struct Counter { x: i64; }
        impl cmp(a: &Counter, b: &Counter) { cmp(&(*a).x, &(*b).x) }
        struct Missing {}
        impl partial_cmp(a: &Missing, b: &Missing) { Option::None }
        fn same<T: Eq>(a: &T, b: &T) -> bool { *a == *b && !(*a != *b) }
        fn ordered<T: Ord>(a: T, b: T) -> void {
            if (cmp(&a, &b) != Ordering::Less || cmp(&b, &a) != Ordering::Greater) { abort(); }
            if (cmp(&a, &a) != Ordering::Equal) { abort(); }
            if (!(a < b) || !(a <= b) || !(b > a) || !(b >= a)) { abort(); }
            if (a == b || !(a != b) || !same(&a, &a)) { abort(); }
        }
        fn unordered<T: PartialOrd>(v: T) -> void {
            if (v < v || v <= v || v > v || v >= v || v == v || !(v != v)) { abort(); }
            if (lt(&v, &v) || le(&v, &v) || gt(&v, &v) || ge(&v, &v)) { abort(); }
        }
        fn main() -> void {
            ordered(1, 2);
            ordered(Ordering::Less, Ordering::Equal);
            ordered(Ordering::Equal, Ordering::Greater);
            ordered(Counter { x: 2 }, Counter { x: 3 });
            unordered(Missing {});
            unordered(bit_cast::<u64, f64>(0x7ff8000000000042));
        }
        "#,
        b"",
    );
    reject(
        "fn total<T: Ord>(x: T) -> void {} fn main() -> void { total(1.0); }",
        "cmp",
    );
}

#[test]
fn boolean_syntax_short_circuits_and_other_calls_are_eager() {
    expect(
        r#"
        import /fmt/raw as out;
        struct Test { v: bool; }
        impl logical_and(a: Test, b: Test) -> Test { Test { v: a.v && b.v } }
        impl logical_or(a: Test, b: Test) -> Test { Test { v: a.v || b.v } }
        impl not(a: Test) -> Test { Test { v: !a.v } }
        fn emit(n: i64, v: bool) -> Test { out::write_i64(n); Test { v: v } }
        fn right<T>(v: T) -> T { out::write_i64(6); move v }
        fn both<T: logical_and<T, T>>(a: T, b: T) -> T { move a && right(move b) }
        fn main() -> void {
            let _ = false && emit(0, true).v;
            let _ = true || emit(0, false).v;
            let _ = logical_and(false, emit(1, true).v);
            let _ = logical_or(true, emit(5, false).v);
            let x = emit(2, false) && emit(3, true);
            let y = !x || emit(4, false);
            if (!y.v || both(false, true)) { abort(); }
            let _ = both(x, y);
        }
        "#,
        b"152346",
    );
}

#[test]
fn primitive_operators_retain_checked_arithmetic_and_path_proofs() {
    let direct = program::checked(
        "direct.lang",
        r#"
        import /ops;
        fn choose(i: i64, j: i64) -> i64 {
            let @x: i64;
            if (i + 1 <= j) { x = 3; }
            if (j <= i) { x = 5; }
            x
        }
        fn named(i: i64, j: i64) -> i64 {
            let @x: i64;
            if (add(i, 1) <= j) { x = 3; }
            if (j <= i) { x = 5; }
            x
        }
        fn main() -> void {
            if (choose(0, 1) != 3 || choose(1, 1) != 5) { abort(); }
            if (named(0, 1) != 3 || named(1, 1) != 5) { abort(); }
        }
        "#,
    );
    assert!(!direct
        .program
        .def_name
        .values()
        .any(|n| n.starts_with("<builtin:")));
    native::expect(&direct, &[false, true], 0, b"");
    let checked = program::checked(
        "overflow.lang",
        "fn plus<T: add<T,T>>(x:T,y:T)->T { move x + move y }
         fn main()->void { let _ = plus::<i8>(127, 1); }",
    );
    native::expect(
        &checked,
        &[false, true],
        some_lang::driver::EXIT_SOURCE_ABORT,
        b"",
    );
}

#[test]
fn overloads_cannot_bypass_ownership() {
    reject(
        "struct Item { n: Box<i64>; }
         impl add(a: Item, b: i64) -> Item { Item { n: boxed(*a.n + b) } }
         fn main() -> void { let a = Item { n: boxed(2) }; let _ = a + 1; }",
        "move required",
    );
    program::capability_rejection(
        "escape.lang",
        "struct Item { n: i64; }
         impl eq(a: &Item, b: &i64) -> &i64 { &(*a).n }
         fn main() -> void { let view = Item { n: 1 } == 1; let _ = *view; }",
    );
    program::capability_rejection(
        "loan.lang",
        "struct Item { n: i64; }
         impl eq(a: &Item, b: &i64) -> bool { (*a).n == *b }
         fn bump(s: &mut Item) -> i64 { (*s).n += 1; (*s).n }
         fn main() -> void { let @v = Item { n: 2 }; let _ = v == bump(&mut v); }",
    );
}

#[test]
fn operator_slots_and_primitive_pairs_have_one_definition() {
    for body in ["", "let _ = add(2, 3);"] {
        reject(
            &format!(
                "interface<L, R -> O> fn sum(a: L, b: R) -> O = +; fn main() -> void {{ {body} }}"
            ),
            "duplicate operator selector",
        );
    }
    reject(
        "impl add(x: i64, y: i64) -> i64 { x } fn main() -> void {}",
        "duplicate impl",
    );
    reject(
        "impl eq(a: &i64, b: &i64) -> bool { false } fn main() -> void {}",
        "duplicate impl",
    );
    reject(
        "impl<T: Copy> add(a: T, b: T) -> T { a } fn main() -> void { let _ = 1 + 2; }",
        "ambiguous impl",
    );
}

#[test]
fn borrowed_operations_dispatch_through_erased_views() {
    expect(
        r#"
        struct Counter { value: i64; }
        impl lt(a: &Counter, b: &i64) -> bool { (*a).value < *b }
        impl add_assign(a: &mut Counter, b: i64) { (*a).value += b; }
        fn below(x: &dyn lt<i64, bool>) -> bool { *x < 3 && *x < 5 }
        fn bump(x: &mut dyn add_assign<i64>) -> void { *x += 1; *x += 2; }
        fn main() -> void {
            let @a = Counter { value: 1 };
            if (!below(&a)) { abort(); }
            bump(&mut a);
            if (a.value != 4 || below(&a)) { abort(); }
        }
        "#,
        b"",
    );
}

#[test]
fn annotations_choose_literal_widths_and_mixed_pairs_remain_open() {
    let declarations = r#"
        struct Flag {}
        impl add(a: Flag, b: i32) -> i32 { b }
        impl add(a: Flag, b: i16) -> i16 { b + 1 }
        impl add(a: i32, b: u8) -> u16 { (a as u16) + (b as u16) }
        impl add(a: i32, b: i64) -> i64 { 42 }
    "#;
    let check = r#"
        fn main() -> void {
            let x: i16 = Flag {} + 1;
            let y: i32 = add(Flag {}, 1);
            let z: u8 = 3;
            let symbolic: u16 = y + 2;
            let named: u16 = add(y, 2);
            if (symbolic != 3 || named != 3 || x != 2 || y != 1 || y+z != 4) { abort(); }
            if (add(y, 2) != 3 || y + 2 != 3) { abort(); }
            let raw = 2;
            let copy: i16 = raw;
            let answer = Flag {} + raw;
            if (answer != copy + 1) { abort(); }
        }
    "#;
    expect(&[declarations, check].concat(), b"");
    reject(
        &[declarations, "fn main() -> void { let _ = Flag {} + 1; }"].concat(),
        "ambiguous numeric operands",
    );
}

#[test]
fn arithmetic_and_bit_operators_match_their_assignment_forms() {
    use std::fmt::Write;
    let mut declarations = String::from(
        "struct Word { n: i64; }
         impl bit_not(a: Word) -> Word { Word { n: ~a.n } }",
    );
    let mut main = String::from(
        "fn main() -> void {
             let w = Word { n: 11 };
             if ((~w).n != -12 || bit_not(11) != -12) { abort(); }",
    );
    for (name, symbol, expected) in [
        ("add", "+", 14),
        ("sub", "-", 8),
        ("mul", "*", 33),
        ("div", "/", 3),
        ("rem", "%", 2),
        ("bit_and", "&", 3),
        ("bit_or", "|", 11),
        ("bit_xor", "^", 8),
        ("shl", "<<", 88),
        ("shr", ">>", 1),
    ] {
        writeln!(
            declarations,
            "
            impl {name}(a: Word, b: i64) -> Word {{ Word {{ n: a.n{symbol}b }} }}
            impl {name}_assign(a: &mut Word, b: i64) {{ (*a).n{symbol}=b; }}"
        )
        .unwrap();
        writeln!(
            main,
            "
            let @w_{name} = w;
            w_{name}{symbol}=3;
            if ((w{symbol}3).n != {expected} || w_{name}.n != {expected}
                || {name}(11, 3) != {expected}) {{ abort(); }}"
        )
        .unwrap();
    }
    expect(&format!("{declarations}\n{main}\n}}"), b"");
}
