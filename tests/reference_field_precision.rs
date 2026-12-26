//! Per-field precision through references.
//!
//! A projected place that starts with a dereference names the unique loan
//! target and then selects declared fields on that target. Moving or dropping
//! one such field transfers only its child subtree; sibling fields remain
//! available, repeated dereferenced moves are rejected, and an ordinary
//! exclusive reference still keeps its whole-target restoration contract.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejected, checked as accepted};

const RECORD: &str = "struct R { a: i64; b: i64; }\n";

#[test]
fn a_surviving_loan_does_not_reinitialize_a_dropped_descriptor() {
    let source = r#"
        fn main() -> void {
            let @n = 1;
            let p = &mut n;
            if (*p > 0) { drop p; }
            let _ = *p;
        }
    "#;
    rejected("dropped_reference.lang", source);
    accepted("live_reference.lang", &source.replace("drop p;", "*p = 2;"));
}

#[test]
fn subslices_of_stored_references_borrow_the_underlying_data() {
    let source = r#"
        import /fmt/raw as out;
        import /unwrap;
        struct Cursor { data: &[u8]; pos: usize; }
        fn suffix(c: &mut Cursor) -> &[u8] { &(*c).data[(*c).pos..] }
        fn first(c: &Cursor) -> Option<&[u8]> { Option::Some(&(*c).data[..1]) }
        fn collect(s: &[u8]) -> Array<Option<&[u8]>> {
            let @out = array::<Option<&[u8]>>();
            let @c = Cursor { data: s, pos: 1 };
            let tail = suffix(&mut c);
            out::write_i64(c.pos as i64);
            push(&mut out, first(&c));
            push(&mut out, Option::Some(tail));
            move out
        }
        fn main() -> void {
            let bytes: Array<u8> = [97, 98, 99];
            for (item in collect(&bytes[..])) {
                out::write_bytes(item.unwrap());
            }
        }
    "#;
    assert_eq!(program::run("stored_slice.lang", source), b"1abc");
}

#[test]
fn stored_reference_views_outlive_the_descriptor_but_not_the_owner() {
    let view = |action| {
        format!(
            r#"
            import /fmt/raw as out;
            struct View {{ data: &[u8]; }}
            fn main() -> void {{
                let @bytes: Array<u8> = [97, 98, 99];
                let @v = View {{ data: &bytes[..] }};
                let r = &mut v;
                let suffix = &(*r).data[1..];
                drop r;
                drop v;
                {action}
                out::write_bytes(suffix);
            }}
            "#
        )
    };
    assert_eq!(program::run("descriptor.lang", &view("")), b"bc");
    for action in ["drop bytes;", "bytes[1] = 42;", "push(&mut bytes, 42);"] {
        rejected("owner.lang", &view(action));
    }
    rejected(
        "owned_field.lang",
        r#"
        import /fmt/raw as out;
        struct Owner { data: Array<u8>; }
        fn part(s: &Owner) -> &[u8] { &(*s).data[..] }
        fn bad() -> &[u8] {
            let s = Owner { data: [97, 98] };
            part(&s)
        }
        fn main() -> void { out::write_bytes(bad()); }
        "#,
    );
}

#[test]
fn sibling_fields_move_independently_through_a_reference() {
    accepted(
        "deref_fields_siblings.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @value = R {{ a: 1, b: 2 }};\n\
                 let r = &mut value;\n\
                 let a = move (*r).a;\n\
                 let b = move (*r).b;\n\
                 drop a;\n\
                 drop b;\n\
             }}\n"
        ),
    );
}

#[test]
fn repeated_dereferenced_field_move_is_rejected() {
    rejected(
        "deref_fields_double.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @value = R {{ a: 1, b: 2 }};\n\
                 let r = &mut value;\n\
                 let a = move (*r).a;\n\
                 let again = move (*r).a;\n\
             }}\n"
        ),
    );
}

#[test]
fn conditional_dereferenced_field_move_then_use_is_rejected() {
    rejected(
        "deref_fields_conditional.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @value = R {{ a: 1, b: 2 }};\n\
                 let r = &mut value;\n\
                 let c: bool = true;\n\
                 if (c) {{ let a = move (*r).a; drop a; }}\n\
                 let a2 = move (*r).a;\n\
             }}\n"
        ),
    );
}

#[test]
fn sibling_field_stays_full_after_a_dereferenced_move() {
    accepted(
        "deref_fields_sibling_full.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @value = R {{ a: 1, b: 2 }};\n\
                 let r = &mut value;\n\
                 let a = move (*r).a;\n\
                 let b = move (*r).b;\n\
                 expect(b == 2);\n\
                 drop a;\n\
             }}\n\
             fn expect(condition: bool) -> void {{ if (!condition) {{ abort(); }} }}\n"
        ),
    );
}

#[test]
fn nested_dereferenced_fields_move_independently() {
    accepted(
        "deref_fields_nested.lang",
        "struct Inner { x: i64; y: i64; }\n\
         struct Outer { inner: Inner; }\n\
         fn main() -> void {\n\
             let @value = Outer { inner: Inner { x: 1, y: 2 } };\n\
             let r = &mut value;\n\
             let x = move (*r).inner.x;\n\
             let y = move (*r).inner.y;\n\
             drop x;\n\
             drop y;\n\
         }\n",
    );
    rejected(
        "deref_fields_nested_double.lang",
        "struct Inner { x: i64; y: i64; }\n\
         struct Outer { inner: Inner; }\n\
         fn main() -> void {\n\
             let @value = Outer { inner: Inner { x: 1, y: 2 } };\n\
             let r = &mut value;\n\
             let x = move (*r).inner.x;\n\
             let again = move (*r).inner.x;\n\
         }\n",
    );
}

#[test]
fn tuple_fields_move_independently_through_a_reference() {
    accepted(
        "deref_fields_tuple.lang",
        "fn main() -> void {\n\
             let @pair = (1, 2);\n\
             let r = &mut pair;\n\
             let a = move (*r).0;\n\
             let b = move (*r).1;\n\
             drop a;\n\
             drop b;\n\
         }\n",
    );
    rejected(
        "deref_fields_tuple_double.lang",
        "fn main() -> void {\n\
             let @pair = (1, 2);\n\
             let r = &mut pair;\n\
             let a = move (*r).0;\n\
             let again = move (*r).0;\n\
         }\n",
    );
}

#[test]
fn variant_payload_fields_move_through_a_reference() {
    accepted(
        "deref_fields_variant.lang",
        "enum E { Pair(i64, i64), Empty }\n\
         fn main() -> void {\n\
             let @value = E::Pair(1, 2);\n\
             let r = &mut value;\n\
             match (move *r) {\n\
                 E::Pair(a, b) => { let x = move a; let y = move b; drop x; drop y; },\n\
                 E::Empty => { },\n\
             }\n\
         }\n",
    );
}

#[test]
fn borrowed_variant_payload_can_be_passed_to_another_function() {
    accepted(
        "deref_variant_payload_call.lang",
        "import /fmt/raw as out;\n\
         enum Choice { Number(i64), Owned(Box<i64>), Empty }\n\
         fn read(value: &i64) -> i64 { *value }\n\
         fn inspect(value: &Choice) -> i64 {\n\
             match (value) {\n\
                 Choice::Number(n) => read(n),\n\
                 Choice::Owned(n) => read(&**n),\n\
                 Choice::Empty => 0,\n\
             }\n\
         }\n\
         fn main() -> void {\n\
             let owned = Choice::Owned(boxed(7));\n\
             let empty = Choice::Empty;\n\
             out::write_i64(inspect(&owned));\n\
             out::write_i64(inspect(&empty));\n\
         }\n",
    );
}

#[test]
fn self_field_forward_with_repair_keeps_the_sibling_available() {
    accepted(
        "deref_fields_self_forward.lang",
        "enum E { Bad }\n\
         struct State { data: i64; other: i64; }\n\
         fn update_vacant<T, E>(\n\
             vacant slot: &mut T,\n\
             @transform: fn(T) -> Result<T, E>,\n\
         ) -> Result<void, E> {\n\
             let old = move *slot;\n\
             match (transform(move old)) {\n\
                 Result::Ok(value) => { *slot = move value; Result::Ok(()) },\n\
                 Result::Err(error) => Result::Err(move error),\n\
             }\n\
         }\n\
         fn forward(self: &mut State) -> Result<void, E> {\n\
             match (update_vacant(vacant &mut (*self).data, |old: i64| {\n\
                 if (old < 0) { Result::Err(E::Bad) } else { Result::Ok(old + 1) }\n\
             })) {\n\
                 Result::Ok(()) => Result::Ok(()),\n\
                 Result::Err(error) => {\n\
                     (*self).data = 7;\n\
                     let sibling = move (*self).other;\n\
                     (*self).other = move sibling;\n\
                     Result::Err(move error)\n\
                 },\n\
             }\n\
         }\n\
         fn main() -> void {\n\
             let @state = State { data: 1, other: 9 };\n\
             match (forward(&mut state)) {\n\
                 Result::Ok(()) => { abort(); },\n\
                 Result::Err(E::Bad) => {\n\
                     expect(state.data == 7);\n\
                     expect(state.other == 9);\n\
                 },\n\
             }\n\
             let moved = move state;\n\
             drop moved;\n\
         }\n\
         fn expect(condition: bool) -> void { if (!condition) { abort(); } }\n",
    );
}

#[test]
fn self_field_forward_without_repair_is_rejected() {
    rejected(
        "deref_fields_self_try.lang",
        "enum E { Bad }\n\
         struct State { data: i64; other: i64; }\n\
         fn update_vacant<T, E>(\n\
             vacant slot: &mut T,\n\
             @transform: fn(T) -> Result<T, E>,\n\
         ) -> Result<void, E> {\n\
             let old = move *slot;\n\
             match (transform(move old)) {\n\
                 Result::Ok(value) => { *slot = move value; Result::Ok(()) },\n\
                 Result::Err(error) => Result::Err(move error),\n\
             }\n\
         }\n\
         fn forward(self: &mut State) -> Result<void, E> {\n\
             update_vacant(vacant &mut (*self).data, |old: i64| {\n\
                 if (old < 0) { Result::Err(E::Bad) } else { Result::Ok(old + 1) }\n\
             })?;\n\
             Result::Ok(())\n\
         }\n\
         fn main() -> void {\n\
             let @state = State { data: 1, other: 2 };\n\
             match (forward(&mut state)) {\n\
                 Result::Ok(()) => { },\n\
                 Result::Err(E::Bad) => { },\n\
             }\n\
             let moved = move state;\n\
             drop moved;\n\
         }\n",
    );
}

#[test]
fn copying_or_dropping_one_dereferenced_field_preserves_its_sibling() {
    accepted(
        "deref_fields_copy.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @value = R {{ a: 1, b: 2 }};\n\
                 let r = &mut value;\n\
                 let copy = (*r).a;\n\
                 let moved = move (*r).a;\n\
                 drop copy;\n\
                 drop moved;\n\
             }}\n"
        ),
    );
    accepted(
        "deref_fields_drop.lang",
        &format!(
            "{RECORD}\
             fn main() -> void {{\n\
                 let @value = R {{ a: 1, b: 2 }};\n\
                 let r = &mut value;\n\
                 drop (*r).a;\n\
                 let sibling = move (*r).b;\n\
                 drop sibling;\n\
             }}\n"
        ),
    );
}

#[test]
fn boundary_exit_preserves_caller_target_siblings() {
    accepted(
        "deref_fields_boundary_sibling.lang",
        &format!(
            "{RECORD}\
             fn restore_a(r: &mut R) -> void {{\n\
                 let a = move (*r).a;\n\
                 (*r).a = move a;\n\
             }}\n\
             fn main() -> void {{\n\
                 let @value = R {{ a: 1, b: 2 }};\n\
                 restore_a(&mut value);\n\
                 let b = move value.b;\n\
                 drop b;\n\
             }}\n"
        ),
    );
}

#[test]
fn each_dereference_uses_the_reference_that_lends_its_target() {
    let source = r#"
        import /fmt/raw as out;
        struct Pair { left: Box<i64>; right: Box<i64>; }
        fn update(p: &mut &mut Pair) -> void {
            let old = move (**p).left;
            (**p).left = boxed(7);
            out::write_i64(*old);
        }
        fn main() -> void {
            let @pair = Pair { left: boxed(4), right: boxed(2) };
            let @inner = &mut pair;
            update(&mut inner);
            drop inner;
            out::write_i64(*pair.left);
            out::write_i64(*pair.right);
        }
    "#;
    assert_eq!(program::run("nested_ref.lang", source), b"472");
    rejected(
        "unrestored_field.lang",
        &source.replace("(**p).left = boxed(7);", ""),
    );
}

#[test]
fn a_loan_at_either_level_suspends_conflicting_access() {
    let source = |body: &str| {
        format!(
            "import /fmt/raw as out;
        fn main() -> void {{
            let @n: i64 = 41;
            let @inner = &mut n;
            let outer = &mut inner;
            {body}
        }}"
        )
    };
    assert_eq!(
        program::run(
            "reborrow.lang",
            &source("let child = &mut **outer; *child += 1; drop child; out::write_i64(**outer);")
        ),
        b"42"
    );
    for body in [
        "*inner = 0; out::write_i64(**outer);",
        "let child = &mut *outer; out::write_i64(**outer); **child += 1;",
        "let child = &*outer; **outer = 0; out::write_i64(**child);",
        "let child = &mut **outer; **outer = 0; out::write_i64(*child);",
        "let child = &**outer; **outer = 0; out::write_i64(*child);",
    ] {
        rejected("suspended_ref.lang", &source(body));
    }
}
