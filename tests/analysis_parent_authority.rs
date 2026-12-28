//! Final-round analysis regressions: parent-authority suspension, suspended
//! frames stored in owned arrays, and yielded owners with internal element
//! loans.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, compile, run as accepts_and_runs};
use some_lang::driver::build_runtime_program;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};

fn run_without_check(name: &str, source: &str) -> ExecutionOutcome {
    let program = compile(name, source);
    let main = program.entry_main().expect("main").def_id;
    let body = *program.body_of.get(&main).expect("main body");
    let runtime = build_runtime_program(&program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    machine.execute(body)
}

#[test]
fn a_shared_record_cannot_delegate_exclusive_access_to_a_stored_slice() {
    for operation in [
        "(*s).data[0] = 123;",
        "let r = &mut (*s).data[..]; drop r;",
        "let value = move (*s).data[0];",
        "drop (*s).data[0];",
    ] {
        let source = format!(
            "struct S {{ data: &mut [u8]; }}
             fn bad(s: &S) -> void {{ {operation} }}
             fn main() -> void {{
                 let @a: Array<u8> = [97, 98];
                 let s = S {{ data: &mut a[..] }};
                 bad(&s);
             }}"
        );
        rejects("shared_descriptor.lang", &source);
        assert!(
            matches!(
                run_without_check("shared_descriptor.lang", &source),
                ExecutionOutcome::ResourceViolation { .. }
            ),
            "{operation}"
        );
    }
    assert_eq!(
        accepts_and_runs(
            "owned_descriptor.lang",
            r#"
                import /fmt/raw as out;
                struct S { data: &mut [u8]; }
                fn read(s: &S) -> void { out::write_bytes(&(*s).data[..]); }
                fn main() -> void {
                    let @a: Array<u8> = [97, 98];
                    let s = S { data: &mut a[..] };
                    read(&s);
                    s.data[0] = 99;
                    drop s;
                    out::write_bytes(&a[..]);
                }
            "#,
        ),
        b"abcb"
    );
}

#[test]
fn an_exclusive_parent_can_delegate_slices_of_different_owned_fields() {
    let source = r#"
        import /fmt/raw as out;
        struct Record { a: Array<u8>; b: Array<u8>; n: i64; }
        fn update(r: &mut Record) -> void {
            let x = &(*r).a[..];
            let y = &mut (*r).b[..];
            let cell = &mut y[0];
            *cell = 66;
            drop cell;
            out::write_bytes(x);
            out::write_bytes(&y[..]);
        }
        fn main() -> void {
            let @v = Record { a: [88], b: [65], n: 0 };
            update(&mut v);
        }
    "#;
    assert_eq!(accepts_and_runs("field_slices.lang", source), b"XB");
    for operation in ["let z = &mut (*r).a[..];", "(*r).a[0] = 8;", "(*r).n = 8;"] {
        let invalid = source.replace(
            "let y = &mut (*r).b[..];",
            &format!("{operation} let y = &mut (*r).b[..];"),
        );
        rejects("overlapping_slice.lang", &invalid);
        assert!(matches!(
            run_without_check("overlapping_slice.lang", &invalid),
            ExecutionOutcome::ResourceViolation { .. }
        ));
    }
}

#[test]
fn a_write_to_one_array_field_cannot_repair_the_other_fields_hole() {
    let source = r#"
        struct Pair { a: Array<u8>; b: Array<u8>; }
        fn update(p: &mut Pair) -> void {
            let x = &mut (*p).a[..];
            let y = &mut (*p).b[..];
            drop y[0];
            x[0] = 3;
            let n = y[0];
        }
        fn main() -> void {
            let @v = Pair { a: [1], b: [2] };
            update(&mut v);
        }
    "#;
    // The array fields have distinct member keys but both slices still pin
    // the record. A move may conservatively fail at the pin check. A drop
    // leaves a vacancy which only a write to the same field can repair.
    for vacate in ["drop y[0];", "let old = move y[0];"] {
        let invalid = source.replace("drop y[0];", vacate);
        rejects("wrong_field_repair.lang", &invalid);
        assert!(matches!(
            run_without_check("wrong_field_repair.lang", &invalid),
            ExecutionOutcome::ResourceViolation { .. }
        ));
        let repaired = invalid
            .replace(vacate, &format!("drop x; {vacate}"))
            .replace("x[0] = 3;", "y[0] = 3;");
        accepts_and_runs("same_field_repair.lang", &repaired);
    }
    let same_index = source.replace("x[0] = 3;", "y[0] = 3;");
    accepts_and_runs("repair_with_sibling.lang", &same_index);
}

#[test]
fn a_vacancy_created_through_a_field_slice_reaches_the_caller() {
    let source = r#"
        struct Pair { a: Array<u8>; b: Array<u8>; }
        fn remove_first(p: &mut Pair) -> void {
            let view = &mut (*p).b[1..];
            drop view[0];
        }
        fn main() -> void {
            let @v = Pair { a: [1, 2], b: [3, 4] };
            remove_first(&mut v);
            v.a[1] = 9;
            let n = v.b[1];
        }
    "#;
    for remove in ["drop view[0];", "let old = move view[0];"] {
        let invalid = source.replace("drop view[0];", remove);
        rejects("missing_field_element.lang", &invalid);
        assert!(matches!(
            run_without_check("missing_field_element.lang", &invalid),
            ExecutionOutcome::ResourceViolation { .. }
        ));
        accepts_and_runs(
            "restore_field_element.lang",
            &invalid.replace("v.a[1]", "v.b[1]"),
        );
    }
}

#[test]
fn returned_reborrow_suspends_the_surviving_parent() {
    assert_eq!(
        accepts_and_runs(
            "fix3_returned_child_only_write.lang",
            "import /fmt/raw as out;\n\
             fn f(r: &mut i64) -> &mut i64 { &mut *r }\n\
             fn main() -> void {\n\
                 let @x: i64 = 1;\n\
                 let r = &mut x;\n\
                 let c = f(&mut *r);\n\
                 *c = 2;\n\
                 drop c;\n\
                 drop r;\n\
                 out::write_i64(x);\n\
             }\n",
        ),
        b"2"
    );
    let source = "import /fmt/raw as out;\n\
         fn f(r: &mut i64) -> &mut i64 { &mut *r }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             let c = f(&mut *r);\n\
             *r = 2;\n\
             *c = 3;\n\
             drop c;\n\
             drop r;\n\
             out::write_i64(x);\n\
         }\n";
    rejects("fix3_parent_write_with_live_child.lang", source);
    assert!(
        matches!(
            run_without_check("fix3_parent_write_with_live_child.lang", source),
            ExecutionOutcome::ResourceViolation { .. }
        ),
        "the concrete runtime must also reject a parent write while the child loan is live"
    );
}

#[test]
fn a_compound_update_can_delegate_a_disjoint_field() {
    let source = r#"
        struct Pair { left: i64; right: i64; }
        fn update(p: &mut Pair) -> void {
            let left = &mut (*p).left;
            (*p).right += *left;
            *left += 1;
            drop left;
            (*p).right += (*p).left;
        }
        fn main() -> void {
            let @pair = Pair { left: 1, right: 2 };
            update(&mut pair);
            if (pair.right != 5) { abort(); }
        }
    "#;
    accepts_and_runs("compound_sibling.lang", source);
    rejects(
        "compound_overlap.lang",
        &source.replace("right += *left", "left += *left"),
    );
    rejects(
        "compound_vacancy.lang",
        &source.replace("let left =", "let old = move (*p).right; let left ="),
    );
}

#[test]
fn a_field_child_suspends_all_access_through_the_parent_reference() {
    let source = "import /fmt/raw as out;\n\
         struct S { a: i64; b: i64; }\n\
         fn main() -> void {\n\
             let @s = S { a: 1, b: 2 };\n\
             let r = &mut s;\n\
             let ca = &mut (*r).a;\n\
             out::write_i64((*r).b);\n\
             drop ca;\n\
             drop r;\n\
             out::write_bytes(\"\\n\");\n\
         }\n";
    rejects("fix3_field_ref_sibling_read.lang", source);
    assert!(
        matches!(
            run_without_check("fix3_field_ref_sibling_read.lang", source),
            ExecutionOutcome::ResourceViolation { .. }
        ),
        "the concrete runtime must reject a read through a suspended parent reference"
    );
}

#[test]
fn a_frame_stored_in_the_dropped_array_is_an_internal_holder() {
    assert_eq!(
        accepts_and_runs(
            "fix3_array_push_after_resume.lang",
            r#"import /fmt/raw as out;
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }
fn wrap<T>(x: T) -> Array<T> { let @a = array::<T>(); push(&mut a, move x); move a }
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @ys: [i64; 3] = [4, 5, 6];
    let @a = wrap(each_mut(&mut xs));
    let x = next(&mut a[0]);
    drop x;
    push(&mut a, each_mut(&mut ys));
    drop a;
    out::write_i64(1);
}
"#,
        ),
        b"1"
    );
}

#[test]
fn a_yielded_owner_with_an_internal_loan_stays_suspended() {
    let handle = "import /fmt/raw as out;\n\
     gen g() -> Array<i64> {\n\
         let @a: Array<i64> = [1, 2, 3];\n\
         let r = &a[0];\n\
         yield move a;\n\
         drop r;\n\
     }\n\
     fn main() -> void {\n\
         let @it = g();\n\
         let x = next(&mut it);\n\
         match (move x) {\n\
             Option::Some(arr) => {\n\
                 out::write_i64(arr[0]);\n\
                 out::write_i64(arr[1]);\n\
                 out::write_i64(arr[2]);\n\
                 out::write_bytes(\" \");\n\
                 drop arr;\n\
             },\n\
             Option::None => { out::write_i64(-1); },\n\
         }\n\
         let y = next(&mut it);\n\
         match (move y) { Option::Some(z) => { drop z; out::write_i64(9); }, Option::None => { out::write_bytes(\"done\"); } }\n\
         out::write_bytes(\"\\n\");\n\
     }\n";
    rejects("fix3_yield_array_handle.lang", handle);

    assert_eq!(
        accepts_and_runs(
            "fix3_yield_array_ok.lang",
            "import /fmt/raw as out;\n\
             gen g() -> Array<i64> {\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 let r = &a[0];\n\
                 yield move a;\n\
                 drop r;\n\
             }\n\
             fn main() -> void {\n\
                 let @it = g();\n\
                 let x = next(&mut it);\n\
                 match (move x) {\n\
                     Option::Some(@arr) => {\n\
                         out::write_i64(arr[0]);\n\
                         out::write_i64(arr[1]);\n\
                         out::write_i64(arr[2]);\n\
                         out::write_bytes(\" \");\n\
                         let y = next(&mut it);\n\
                         match (move y) { Option::Some(z) => { drop z; out::write_i64(9); }, Option::None => { out::write_bytes(\"done \"); } }\n\
                         out::write_i64(arr[1]);\n\
                         drop arr;\n\
                     },\n\
                     Option::None => { out::write_i64(-1); },\n\
                 }\n\
                 out::write_bytes(\"\\n\");\n\
             }\n",
        ),
        b"123 done 2\n"
    );
}

#[test]
fn shared_borrow_of_a_record_blocks_moving_its_field() {
    rejects(
        "shared_borrow_of_a_record_blocks_moving_its_field.lang",
        r#"struct P { a: i64; b: Array<i64>; }
fn main() -> void {
    let @p: P = P { a: 1, b: [3] };
    let r = &p;
    let q = move p.b;
    drop r;
    drop q;
    drop p;
}"#,
    );
}

#[test]
fn reborrow_returned_through_a_helper_suspends_the_parent() {
    rejects(
        "reborrow_returned_through_a_helper_suspends_the_parent.lang",
        r#"import /fmt/raw as out;
fn f(r: &mut i64) -> &mut i64 { &mut *r }
fn g(r: &mut i64) -> &mut i64 { f(r) }
fn main() -> void {
    let @x: i64 = 1;
    let r = &mut x;
    let c = g(&mut *r);
    *r = 2;
    drop c;
    drop r;
    out::write_i64(x);
}"#,
    );
}

#[test]
fn a_match_extracted_yielded_reference_blocks_generator_reentry() {
    rejects(
        "a_match_extracted_yielded_reference_blocks_generator_reentry.lang",
        r#"import /fmt/raw as out;
gen g(x: &mut i64) -> &mut i64 {
    yield move x;
}
fn main() -> void {
    let @v: i64 = 5;
    let @g = g(&mut v);
    let item = match (next(&mut g)) { Option::Some(x) => { move x }, Option::None => { abort(); } };
    match (next(&mut g)) { Option::Some(x) => { drop x; out::write_bytes("B"); }, Option::None => { out::write_bytes("N"); } }
    out::write_bytes("\n");
    drop item;
    drop g;
}"#,
    );
}

#[test]
fn an_array_of_initial_generator_frames_can_grow() {
    let output = accepts_and_runs(
        "an_array_of_initial_generator_frames_can_grow.lang",
        r#"import /fmt/raw as out;
fn wrap<T>(x: T) -> Array<T> {
    let @a = array::<T>();
    push(&mut a, move x);
    move a
}
gen g() -> &mut i64 {
    let @s: [i64; 1] = [5];
    let r = &mut s;
    yield &mut (*r)[0];
}
fn main() -> void {
    let @a = wrap(g());
    push(&mut a, g());
    out::write_i64(9);
    out::write_bytes("\n");
    drop a;
}"#,
    );
    assert_eq!(output, b"9\n");
}

#[test]
fn dropping_an_array_of_frames_releases_external_parameter_loans() {
    let output = accepts_and_runs(
        "dropping_an_array_of_frames_releases_external_parameter_loans.lang",
        r#"import /fmt/raw as out;
gen g(xs: &mut i64) -> i64 { yield *xs; }
fn wrap<T>(x: T) -> Array<T> { let @a = array::<T>(); push(&mut a, move x); move a }
fn main() -> void {
    let @x: i64 = 1;
    let @a = wrap(g(&mut x));
    out::write_i64(len(&a[..]) as i64);
}"#,
    );
    assert_eq!(output, b"1");
}

#[test]
fn a_reborrow_can_outlive_the_descriptor_but_keeps_the_referent_alive() {
    let program = |action: &str| {
        format!(
            r#"
            import /fmt/raw as out;
            struct Item {{ text: Array<u8>; }}
            fn names(items: &[Item]) -> Array<&[u8]> {{
                let @out = array::<&[u8]>();
                for (item in items) {{ push(&mut out, &(*item).text[..]); }}
                move out
            }}
            fn main() -> void {{
                let @items = [Item {{ text: [97] }}, Item {{ text: [98] }}];
                let parts = names(&items[..]);
                {action}
                for (s in move parts) {{ out::write_bytes(s); }}
            }}
            "#
        )
    };
    assert_eq!(program::run("fields.lang", &program("")), b"ab");
    for action in ["drop items;", "items[0].text[0] = 7;", "clear(&mut items);"] {
        rejects("drop_referent.lang", &program(action));
    }
    assert_eq!(
        program::run(
            "release_reference.lang",
            "import /fmt/raw as out;
            fn main() -> void {
                let x = 7; let parent = &x; let child = &*parent;
                drop parent; out::write_i64(*child);
            }"
        ),
        b"7"
    );
}

#[test]
fn the_implicit_callable_borrow_excludes_a_live_reader_of_the_enclosing_value() {
    let source = r#"
        import /fmt/raw as out;
        struct Counter { next: fn() -> i64; limit: i64; }
        fn work(c: &mut Counter) -> void {
            let reader = &*c;
            out::write_i64((*c).next());
            out::write_i64((*reader).limit);
        }
        fn main() -> void {
            let @c = Counter { next: || with (n = 0) { n += 1; n }, limit: 5 };
            work(&mut c);
        }
    "#;
    rejects("borrowed_callback.lang", source);
    assert!(matches!(
        run_without_check("borrowed_callback.lang", source),
        ExecutionOutcome::ResourceViolation { .. }
    ));
    let disjoint = source
        .replace("&*c;", "&(*c).limit;")
        .replace("(*reader).limit", "*reader");
    assert_eq!(accepts_and_runs("sibling.lang", &disjoint), b"15");
}

#[test]
fn split_at_on_an_array_field_preserves_disjoint_reborrows() {
    let source = r#"
        import /fmt/raw as out;
        struct Buffer { data: Array<Box<i64>>; }
        fn work(b: &mut Buffer) -> void {
            let (left, right) = split_at(&mut (*b).data[..], 1);
            let x = &mut left[0];
            let y = &mut right[0];
            **x += 1;
            **y += 2;
        }
        fn main() -> void {
            let @b = Buffer { data: [boxed(3), boxed(5)] };
            work(&mut b);
            out::write_i64(*b.data[0]);
            out::write_i64(*b.data[1]);
        }
    "#;
    assert_eq!(accepts_and_runs("split_field.lang", source), b"47");
    rejects("overlap.lang", &source.replace("right[0]", "left[0]"));
}
