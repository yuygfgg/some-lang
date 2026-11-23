//! The interface solver and MIR must agree about builtin marker evidence.
#[path = "support/program.rs"]
pub mod program;

use some_lang::driver::compile_mir_test_source;

fn rejected(source: &str, message: &str) {
    let diagnostics =
        compile_mir_test_source("markers.lang", source).expect_err("expected rejection");
    assert!(
        diagnostics.iter().any(|d| d.message.contains(message)),
        "{diagnostics:?}"
    );
}

#[test]
fn copy_evidence_reaches_generic_reads_and_aggregate_construction() {
    let source = r#"
        interface Both = Copy + Send;
        interface OnlyCopy = Both - Send;
        fn twice<T: OnlyCopy>(x: &T) -> (T, T) { (*x, *x) }
        fn project<T: Copy>(x: &Option<T>) -> Option<T> { *x }
        fn main() -> void {
            let x = 7;
            let result = twice(&x);
            print_i64(result.0); print_i64(result.1); print_i64(x);
            let y = Option::Some(x);
            let z = project(&y);
            drop z;
        }
    "#;
    assert_eq!(program::run("twice.lang", source), b"777");
    rejected(
        "fn twice<T>(x: &T) -> (T, T) { (*x, *x) } fn main() -> void {}",
        "move required",
    );
    rejected("fn twice<T: Copy>(x: &T) -> (T, T) { (*x, *x) } fn main() -> void { let owner = boxed(7); let pair = twice(&owner); }", "Copy");
}

#[test]
fn negative_copy_changes_value_semantics_without_creating_a_destructor() {
    let header = "struct Permit { id: i64; } impl !Copy for Permit;";
    let source = format!("{header} fn main() -> void {{ let p = Permit {{ id: 7 }}; let view = &p; let second = view; print_i64((*second).id); drop second; drop view; let q = move p; print_i64(q.id); }}");
    assert_eq!(program::run("permit.lang", &source), b"77");
    rejected(
        &format!(
            "{header} fn main() -> void {{ let p = Option::Some(Permit {{ id: 7 }}); let q = p; }}"
        ),
        "move required",
    );
    rejected(
        "struct Buffer { data: Box<i64>; } impl Copy for Buffer; fn main() -> void {}",
        "Copy",
    );
    rejected("struct Token { id: i64; } impl Copy for Token; drop(t: &mut Token) {} fn main() -> void {}", "Copy");
}

#[test]
fn a_move_only_owner_can_exclude_both_forms_of_duplication() {
    let header = "struct Token { id: i64; } impl !Copy for Token;";
    let source = format!(
        "{header} fn consume<T: !Copy + !Clone>(value: T) -> void {{ drop value; }}
        fn main() -> void {{ let token = Token {{ id: 1 }}; consume(move token); }}"
    );
    program::checked("move_only.lang", &source);
    rejected(
        &format!("{header} fn main() -> void {{ let token = Token {{ id: 1 }}; let duplicate = token.clone(); }}"),
        "clone",
    );
}

#[test]
fn transfer_rules_follow_stored_parameters_and_reference_mode() {
    let header = r#"
        struct Decoder { id: i64; }
        impl !Sync for Decoder;
        unsafe impl Send for Decoder;
        struct Reader<T> { data: &T; }
        struct Writer<T> { data: &mut T; }
        struct List<T> { next: Option<Box<List<T>>>; value: T; }
        fn send<T: Send>(v: &T) -> void {}
        fn sync<T: Sync>(v: &T) -> void {}
        fn transfer_writer<T: Send>(v: &Writer<T>) -> void { send(v); }
        fn transfer_list<T: Send>(v: &List<T>) -> void { send(v); }
        fn transfer_reader<T: Sync>(v: &Reader<T>) -> void { send(v); }
    "#;
    program::checked("generic_send.lang", &format!("{header} fn main() -> void {{ let @d = Decoder {{ id: 1 }}; send(&d); let writer = Writer {{ data: &mut d }}; transfer_writer(&writer); }}"));
    rejected(&format!("{header} fn main() -> void {{ let d = Decoder {{ id: 1 }}; let v = Reader {{ data: &d }}; send(&v); }}"), "Send");
    rejected(
        &format!("{header} fn main() -> void {{ let d = Decoder {{ id: 1 }}; sync(&d); }}"),
        "Sync",
    );
}

#[test]
fn owned_impls_resolve_generic_parameters_before_nominal_declarations() {
    rejected(
        "struct Foo {} impl<Foo: !Copy> clone(value: &Foo) -> Foo { abort() } fn main() -> void {}",
        "receiver's package",
    );
}

#[test]
fn generator_frames_and_their_shared_references_have_distinct_copy_evidence() {
    let source = r#"
        gen numbers() -> i64 { yield 1; }
        gen once<T: Copy>(x: T) -> T { yield x; }
        fn unique<T: !Copy>(x: &T) -> void {}
        fn copyable<T: Copy>(x: &T) -> void {}
        fn main() -> void {
            let f = numbers();
            unique(&f);
            let r = &f;
            copyable(&r);
            let g = once(3);
            unique(&g);
            let s = &g;
            copyable(&s);
        }
    "#;
    program::checked("frame_markers.lang", source);
}

#[test]
fn complementary_structural_bounds_do_not_cover_an_unconstrained_parameter() {
    rejected(
        r#"
            interface<T> fn probe(value: &T) -> i64;
            impl<T: Copy> probe(value: &T) -> i64 { 1 }
            impl<T: !Copy> probe(value: &T) -> i64 { 2 }
            fn generic<T>(value: &T) -> i64 { probe(value) }
            fn main() -> void {}
        "#,
        "no matching impl",
    );
}

#[test]
fn cloneable_payloads_with_erased_callbacks_clone_through_generic_enums() {
    let source = r#"
        struct Callback { call: fn() -> i64; }
        fn answer() -> i64 { 42 }
        impl clone(value: &Callback) -> Callback { Callback { call: answer } }
        fn duplicate<T: Clone>(value: &T) -> T { clone(value) }
        fn option<T: Clone>(value: &Option<T>) -> Option<T> { duplicate(value) }
        fn result<T: Clone, E: Clone>(value: &Result<T, E>) -> Result<T, E> { duplicate(value) }
        fn main() -> void {
            let a = Option::Some(Callback { call: answer });
            match (option(&a)) {
                Option::Some(cb) => { print_i64((cb.call)()); },
                Option::None => { abort(); },
            }
            let b: Result<i64, Callback> = Result::Err(Callback { call: answer });
            match (result(&b)) {
                Result::Ok(_) => { abort(); },
                Result::Err(cb) => { print_i64((cb.call)()); },
            }
        }
    "#;
    assert_eq!(program::run("clone_callback.lang", source), b"4242");
}
