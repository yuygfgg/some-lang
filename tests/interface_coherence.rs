//! A functional dependency constrains the outputs of simultaneously applicable impls.
#[path = "support/program.rs"]
pub mod program;

fn conflict(source: &str) {
    let errors = some_lang::compile_source("conflict.lang", source)
        .expect_err("overlapping impls must fail without a call");
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("conflicting determined parameters")),
        "{errors:?}"
    );
}

#[test]
fn comparison_checks_the_entire_program_in_either_order() {
    let source = r#"
        struct Column<T> { value: T; }
        struct Predicate { code: i64; }
        interface<L, R -> O> fn before(a: &L, b: &R) -> O;
        interface<T> fn ordered(a: &T, b: &T) -> bool;
        interface<T> fn ranked(a: &T, b: &T) -> bool;

        impl<T: ordered> before(a: &T, b: &T) -> bool { ordered(a, b) }
        impl<T, A> before(a: &Column<T>, b: &A) -> Predicate { Predicate { code: 7 } }
        impl<T: ranked> ordered(a: &T, b: &T) { ranked(a, b) }
        impl ranked(a: &i64, b: &i64) { *a < *b }
    "#;
    let main = r#"
        fn main() -> void {
            let a = 1;
            let b = 2;
            let col = Column { value: a };
            let p = before(&col, &col);
            if (!before(&a, &b) || p.code != 7) { abort(); }
        }
    "#;
    program::run("columns.lang", &format!("{source}{main}"));
    // Even one concrete substitution invalidates the dependency.
    let witness = "impl ranked(a: &Column<bool>, b: &Column<bool>) { false }";
    conflict(&format!("{source}{witness}"));
    conflict(&format!("{witness}{source}"));
}

#[test]
fn conjunctive_evidence_shares_the_same_type_variables() {
    let source = r#"
        interface<T> fn first(x: &T) -> void;
        interface<T> fn second(x: &T) -> void;
        interface<T -> O> fn choose(x: &T) -> O;
        impl first(x: &u8) {}
        impl second(x: &i64) {}
        impl<T: first> choose(x: &T) -> i64 { 0 }
        impl<T: second> choose(x: &T) -> bool { false }
        fn main() -> void {
            let n = 1;
            if (choose(&n)) { abort(); }
        }
    "#;
    program::run("conjunction.lang", source);
    conflict(&format!("{source} impl first(x: &i64) {{}}"));
}

#[test]
fn unit_and_void_have_one_receiver_identity() {
    let source = r#"
        interface<T -> O> fn choose(x: &T) -> O;
        impl choose(x: &()) -> i64 { 2 }
        fn main() -> void {
            let x = ();
            if (choose(&x) != 2) { abort(); }
        }
    "#;
    program::run("unit.lang", source);
    conflict(&format!(
        "{source} impl choose(x: &void) -> bool {{ true }}"
    ));
}

#[test]
fn a_recursive_input_equation_has_no_finite_solution() {
    program::run(
        "occurs.lang",
        r#"
        struct Cell<T> { value: T; }
        interface<L, R -> O> fn choose(x: &L, y: &R) -> O;
        impl<T> choose(x: &T, y: &Cell<T>) -> bool { true }
        impl<T> choose(x: &Cell<T>, y: &T) -> i64 { 2 }
        fn main() -> void {
            let x = 1;
            let cell = Cell { value: x };
            if (!choose(&x, &cell) || choose(&cell, &x) != 2) { abort(); }
        }
    "#,
    );
}

#[test]
fn hidden_associated_outputs_restrict_other_obligations() {
    let source = r#"
        interface<T -> O> fn payload(x: &T) -> O;
        interface<T> fn allowed(x: &T) -> void;
        interface Source<V> = payload<V>;
        interface<T -> O> fn choose(x: &T) -> O;
        impl payload(x: &i64) -> u8 { 1 }
        impl payload(x: &bool) -> u16 { 2 }
        impl allowed(x: &u16) {}
        impl<T: Source<V = _: allowed>> choose(x: &T) -> bool { true }
        impl choose(x: &i64) -> i64 { 4 }
        fn main() -> void {
            let n = 1;
            let b = false;
            if (choose(&n) != 4 || !choose(&b)) { abort(); }
        }
    "#;
    program::run("hidden.lang", source);
    conflict(&format!("{source} impl allowed(x: &u8) {{}}"));
}

#[test]
fn a_bound_that_fixes_the_output_preserves_call_site_ambiguity() {
    let definitions = r#"
        interface<T -> V> fn payload(x: &T) -> V;
        interface<T -> O> fn choose(x: &T) -> O;
        impl payload(x: &i64) -> u8 { 1 }
        impl<T: payload<V = _>> choose(x: &T) -> V { payload(x) }
        impl choose(x: &i64) -> u8 { 2 }
    "#;
    program::compile("agreement.lang", definitions);
    let source = format!("{definitions} fn main() -> void {{ let n = 1; let _ = choose(&n); }}");
    let errors = some_lang::compile_source("ambiguous.lang", &source)
        .expect_err("two equally applicable impls remain ambiguous");
    assert!(
        errors.iter().any(|e| e.message.contains("ambiguous impl")),
        "{errors:?}"
    );
    conflict(&definitions.replace("u8 { 2 }", "u16 { 2 }"));
}

#[test]
fn the_builtin_frame_step_is_evidence_only_for_generator_frames() {
    let definitions = r#"
        gen counter() -> i64 { yield 7; }
        interface<T -> O> fn choose(x: &T) -> O;
        impl<T: Iterator<Value = _>> choose(x: &T) -> bool { true }
        impl choose(x: &i64) -> i64 { 2 }
    "#;
    program::compile("frame.lang", definitions);
    conflict(&format!(
        "{definitions} impl choose(x: &Frame<counter>) -> i64 {{ 2 }}"
    ));
}

#[test]
fn marker_evidence_flows_through_the_unified_input() {
    let source = r#"
        struct Cell<T> { v: T; }
        interface<T -> O> fn choose(x: &T) -> O;
        impl<T: Copy> choose(x: &T) -> bool { true }
        impl<T: !Copy> choose(x: &Cell<T>) -> i64 { 1 }
        fn main() -> void {
            let owned = Cell { v: boxed(1) };
            let small = Cell { v: 1 };
            if (choose(&owned) != 1 || !choose(&small)) { abort(); }
        }
    "#;
    program::run("structural.lang", source);
    conflict(&source.replace("T: !Copy", "T"));
}

#[test]
fn positive_nominal_markers_need_a_common_receiver() {
    let source = r#"
        interface Red;
        interface Green;
        struct A {}
        struct B {}
        impl Red for A;
        impl Green for B;
        interface<T -> O> fn pick(x: &T) -> O;
        impl<T: Red> pick(x: &T) -> bool { true }
        impl<T: Green> pick(x: &T) -> i64 { 1 }
        fn main() -> void {
            let a = A {};
            let b = B {};
            if (!pick(&a) || pick(&b) != 1) { abort(); }
        }
    "#;
    program::run("markers.lang", source);
    conflict(&format!("{source} impl Green for A;"));
}

#[test]
fn nominal_marker_witnesses_must_meet_structural_bounds() {
    let source = r#"
        interface Owns;
        struct Owner<T> { data: Box<T>; }
        impl<T> Owns for Owner<T>;
        interface<T -> O> fn pick(x: &T) -> O;
        impl<T: Copy> pick(x: &T) -> bool { true }
        impl<T: Owns> pick(x: &T) -> i64 { 1 }
        fn main() -> void {
            let n = 1;
            let a = Owner { data: boxed(n) };
            if (!pick(&n) || pick(&a) != 1) { abort(); }
        }
    "#;
    program::run("owners.lang", source);
    conflict(&format!("{source} struct Both {{}} impl Owns for Both;"));
}

#[test]
fn negative_bounds_require_absence_for_the_whole_overlap() {
    let source = r#"
        struct Cell<T> { v: T; }
        interface<T> fn tagged(x: &T) -> void;
        interface<T -> O> fn choose(x: &T) -> O;
        impl<T> tagged(x: &Cell<T>) {}
        impl<T: !tagged> choose(x: &T) -> bool { true }
        impl<T> choose(x: &Cell<T>) -> i64 { 1 }
        fn main() -> void {
            let n = 2;
            let c = Cell { v: n };
            if (choose(&c) != 1 || !choose(&n)) { abort(); }
        }
    "#;
    program::run("exclusion.lang", source);
    // A single implementation leaves every other Cell<T> in the overlap.
    conflict(&source.replace("impl<T> tagged(x: &Cell<T>)", "impl tagged(x: &Cell<u8>)"));
}

#[test]
fn an_unknown_or_recursive_obligation_does_not_prove_disjointness() {
    conflict(
        r#"
        interface<T> fn recursive(x: &T) -> void;
        impl<T: recursive> recursive(x: &T) {}
        interface<T -> O> fn choose(x: &T) -> O;
        impl<T: recursive> choose(x: &T) -> bool { true }
        impl choose(x: &i64) -> i64 { 1 }
    "#,
    );
    // With each step, an expanded tree would double in size.
    let growing = r#"
        interface<L, R> fn grows(a: &L, b: &R) -> void;
        impl<T: grows<(V, V)>, V> grows(a: &T, b: &V) {}
        interface<L, R -> O> fn choose(a: &L, b: &R) -> O;
        impl<T: grows<V>, V> choose(a: &T, b: &V) -> bool { true }
        impl choose(a: &i64, b: &i64) -> i64 { 1 }
    "#;
    conflict(growing);
    conflict(&growing.replace("T: grows<V>", "T: !grows<V>"));
}

#[test]
fn generic_exclusions_distinguish_unrelated_heads_from_possible_specializations() {
    let source = r#"
        interface<T> fn flag(x: &T) -> void;
        impl flag(x: &i64) {}
        struct Cell<T> { v: T; }
        fn unflagged<T: !flag>(x: &T) -> void {}
        fn forward<U>(item: &Cell<U>) -> void { unflagged(item); }
        fn main() -> void {
            let cell = Cell { v: 7 };
            forward(&cell);
        }
    "#;
    program::run("rigid.lang", source);
    // The call above uses i64, but the declaration must also hold for Cell<u8>.
    let source = format!("{source} impl flag(x: &Cell<u8>) {{}}");
    let errors = some_lang::compile_source("specialization.lang", &source)
        .expect_err("a possible specialization cannot prove absence");
    assert!(
        errors.iter().any(|e| e.message.contains("flag")),
        "{errors:?}"
    );
}

#[test]
fn a_positive_bound_rules_out_an_impl_with_the_opposite_requirement() {
    program::run(
        "opposite.lang",
        r#"
        interface<T> fn enabled(x: &T) -> void;
        interface<T> fn disabled(x: &T) -> void;
        impl enabled(x: &i64) {}
        impl<T: !enabled> disabled(x: &T) {}
        fn active<T: !disabled>(x: &T) -> void {}
        fn forward<U: enabled>(x: &U) -> void { active(x); }
        fn main() -> void {
            let n = 7;
            forward(&n);
        }
    "#,
    );
}
