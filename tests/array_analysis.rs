//! Abstract-analysis regression coverage for arrays, slices, and the
//! array-related prelude intrinsics.
//!
//! The analysis keeps a coarse element family for dynamic indices and prepares
//! separate child slots for provably constant indices over known-length arrays.
//! These cases pin the resulting contracts:
//!
//! - array construction requires full fields and installs a writable owner;
//! - indexed reads and writes use the base slot's access facts;
//! - exclusive element borrows suspend and then restore base access;
//! - `push`, `remove`, and `clear` require an exclusive array argument;
//! - `len` and `parse_i64` do not retain an input loan;
//! - a statically accepted index access may still abort at runtime.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as check_capability_rejection, checked as check_ok};

#[test]
fn byte_append_rejects_a_source_borrowed_from_the_destination() {
    check_capability_rejection(
        "byte_append.lang",
        r#"
        import /bytes as bytes;
        fn main() -> void {
            let @out: Array<u8> = [1, 2, 3];
            let src = &out[..];
            bytes::append(&mut out, src);
        }
        "#,
    );
}

#[test]
fn array_literal_and_index_reads_check() {
    check_ok(
        "arrays_analysis_reads.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let x: i64 = a[1];\n\
             let y: i64 = a[0];\n\
         }\n",
    );
}

#[test]
fn inline_array_index_reads_and_writes_check() {
    check_ok(
        "arrays_analysis_inline.lang",
        "fn main() -> void {\n\
             let @a: [i64; 3] = [1, 2, 3];\n\
             let x: i64 = a[1];\n\
             a[2] = 4;\n\
         }\n",
    );
}

#[test]
fn indexed_loop_reads_check() {
    check_ok(
        "arrays_analysis_loop.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let @s: i64 = 0;\n\
             for (i in 0..3) {\n\
                 s += a[i];\n\
             }\n\
         }\n",
    );
}

#[test]
fn indexed_array_fields_use_the_borrow_of_the_enclosing_record() {
    let program = r#"
        import /fmt/raw as out;
        struct State { items: Array<i64>; other: i64; }
        fn put(s: &mut State, i: usize) -> void {
            (*s).items[i] = (*s).other;
        }
        fn main() -> void {
            let @s = State { items: [1, 2], other: 7 };
            put(&mut s, 0);
            out::write_i64(s.items[0]); out::write_i64(s.items[1]); out::write_i64(s.other);
        }
    "#;
    assert_eq!(program::run("borrowed_field_write.lang", program), b"727");
    for (before, after) in [
        ("let r = &(*s).items[0];", "out::write_i64(*r);"),
        ("let r = &mut (*s).items[0];", "out::write_i64(*r);"),
        ("let a = move (*s).items;", "(*s).items = move a;"),
    ] {
        check_capability_rejection(
            "unavailable_field_write.lang",
            &program.replace(
                "(*s).items[i] = (*s).other;",
                &format!("{before} (*s).items[i] = 7; {after}"),
            ),
        );
    }
}

#[test]
fn moving_array_elements_initializes_their_record_and_tuple_fields() {
    let source = r#"
        import /fmt/raw as out;
        struct Name { bytes: Array<u8>; }
        fn main() -> void {
            let entries = [(1, Name { bytes: [65] }), (2, Name { bytes: [66] })];
            for (entry in move entries) {
                let name = &entry.1;
                out::write_i64(entry.0);
                out::write_bytes(&(*name).bytes[..]);
            }
        }
    "#;
    assert_eq!(program::run("owned_element_fields.lang", source), b"1A2B");
    for change in ["let bytes = move entry.1.bytes;", "let old = move entry;"] {
        check_capability_rejection(
            "owned_element_borrow.lang",
            &source.replace("out::write_i64(entry.0);", change),
        );
    }
}

#[test]
fn a_slice_through_a_record_reference_preserves_the_array_field() {
    let source = r#"
        import /fmt/raw as out;
        struct Entry { name: Array<u8>; }
        struct Table { entries: Array<Entry>; }
        fn show(table: &Table) -> void {
            for (entry in &(*table).entries[..]) {
                let bytes = &(*entry).name;
                out::write_bytes(&bytes[..]);
            }
        }
        fn main() -> void {
            let t = Table { entries: [Entry { name: [65] }, Entry { name: [66] }] };
            show(&t);
        }
    "#;
    assert_eq!(program::run("borrowed_element_fields.lang", source), b"AB");
    check_capability_rejection(
        "shared_element_reborrow.lang",
        &source.replace("let bytes = &", "let bytes = &mut "),
    );
}

#[test]
fn indexed_repairs_resolve_the_same_family_as_the_move() {
    let program = r#"
        import /fmt/raw as out;
        struct State { items: Array<i64>; }
        fn update(s: &mut State, i: usize) -> i64 {
            let old = move (*s).items[i];
            (*s).items[i] = old + 3;
            (*s).items[i]
        }
        fn main() -> void {
            let @s = State { items: [1, 2] };
            out::write_i64(update(&mut s, 1)); out::write_i64(s.items[1]);
        }
    "#;
    for index in ["i", "1"] {
        let source = program.replace("[i]", &format!("[{index}]"));
        assert_eq!(program::run("borrowed_field_repair.lang", &source), b"55");
        check_capability_rejection(
            "borrowed_field_wrong_repair.lang",
            &source.replace(&format!("[{index}] = old"), "[0] = old"),
        );
    }
    let view = r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @a = [1, 2, 3];
            let view = &mut a[1..];
            let old = move view[0];
            view[0] = old + 3;
            out::write_i64(view[0]);
        }
    "#;
    assert_eq!(program::run("view_member_repair.lang", view), b"5");
    check_capability_rejection(
        "view_wrong_repair.lang",
        &view.replace("view[0] = old", "view[1] = old"),
    );
}

#[test]
fn array_intrinsic_push_and_len_check() {
    check_ok(
        "arrays_analysis_push_len.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = array::<i64>();\n\
             push(&mut a, 4);\n\
             let n = len(&a[..]);\n\
         }\n",
    );
}

#[test]
fn remove_returns_a_usable_element_and_clear_keeps_the_array_full() {
    check_ok(
        "arrays_analysis_remove_clear.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let removed = remove(&mut a, 0);\n\
             let value: i64 = removed;\n\
             clear(&mut a);\n\
         }\n",
    );
}

#[test]
fn removing_a_nested_member_transfers_its_borrow_to_the_result() {
    let source = r#"
        import /fmt/raw as out;
        struct Inner { items: Array<&i64>; }
        struct Record { inner: Inner; }
        fn items(r: &mut Record) -> &mut Array<&i64> { &mut (*r).inner.items }
        fn main() -> void {
            let @x = 1;
            let @r = Record { inner: Inner { items: [&x] } };
            let item = remove(items(&mut r), 0);
            drop r;
            out::write_i64(*item);
        }
    "#;
    assert_eq!(program::run("nested_remove.lang", source), b"1");
    let invalid = source.replace("drop r;", "drop r; x = 2;");
    let errors = check_capability_rejection("nested_remove_lender.lang", &invalid);
    assert!(
        errors
            .iter()
            .any(|e| e.primary.start as usize == invalid.find("x = 2;").unwrap()),
        "{errors:?}"
    );
}

#[test]
fn clearing_a_returned_array_reference_keeps_sibling_loans() {
    let source = r#"
        struct Record { a: Array<&i64>; b: Array<&i64>; }
        fn first(p: &mut Record) -> &mut Array<&i64> { &mut (*p).a }
        fn main() -> void {
            let x = 1;
            let @y = 2;
            let @r = Record { a: [&x], b: [&y] };
            clear(first(&mut r));
            y = 7;
            drop r;
        }
    "#;
    let errors = check_capability_rejection("clear_sibling.lang", source);
    assert!(
        errors
            .iter()
            .any(|e| e.primary.start as usize == source.find("y = 7;").unwrap()),
        "{errors:?}"
    );
}

#[test]
fn boxed_and_unbox_check() {
    check_ok(
        "arrays_analysis_boxed.lang",
        "fn main() -> void {\n\
             let boxed_value = boxed(1);\n\
             let payload: i64 = unbox(move boxed_value);\n\
         }\n",
    );
}

#[test]
fn parse_i64_defined_error_path_is_accepted_without_abort() {
    let simple = check_ok(
        "arrays_analysis_parse_simple.lang",
        "fn main() -> void {\n\
             let r = parse_i64(\"not a number\");\n\
         }\n",
    );
    assert!(
        !simple.report.analysis.may_abort,
        "parse_i64 defines `Err`, so the intrinsic itself must not introduce an abort"
    );

    // Matching a `Result` lowers a structural `Abort` for the unreachable
    // non-selected variant. The defined `Err` arm is still an ordinary exit,
    // so the program must check.
    check_ok(
        "arrays_analysis_parse_match.lang",
        "fn main() -> void {\n\
             let r = parse_i64(\"not a number\");\n\
             match (r) {\n\
                 Result::Ok(value) => { let parsed: i64 = value; },\n\
                 Result::Err(error) => { let failure = error; },\n\
             }\n\
         }\n",
    );
}

#[test]
fn out_of_bounds_index_is_statically_accepted_but_may_abort() {
    let checked = check_ok(
        "arrays_analysis_oob.lang",
        "fn main() -> void {\n\
             let a: Array<i64> = [1, 2, 3];\n\
             let x: i64 = a[5];\n\
         }\n",
    );
    assert!(
        checked.report.analysis.may_abort,
        "an index operation defines a possible bounds abort"
    );
}

#[test]
fn push_without_write_authority_is_rejected() {
    check_capability_rejection(
        "arrays_analysis_push_shared.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let shared = &a;\n\
             push(&mut a, 4);\n\
             drop shared;\n\
         }\n",
    );
}

#[test]
fn moving_an_element_respects_the_borrowed_index() {
    let source = "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let shared = &a[1];\n\
             let x: i64 = move a[0];\n\
             out::write_i64(x + *shared);\n\
             drop shared;\n\
         }\n";
    let checked = check_ok("disjoint_move.lang", source);
    assert!(
        matches!(some_lang::driver::execute_checked(&checked, Default::default()),
        some_lang::runtime::ExecutionOutcome::Returned { output, .. } if output == b"3")
    );
    check_capability_rejection(
        "overlapping_move.lang",
        &source.replace("move a[0]", "move a[1]"),
    );
}

#[test]
fn two_exclusive_element_borrows_require_distinct_indices() {
    let source = "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let first = &mut a[0];\n\
             let second = &mut a[1];\n\
             *first = 7; *second = 8;\n\
             drop first;\n\
             drop second;\n\
             out::write_i64(a[0] + a[1]);\n\
         }\n";
    let checked = check_ok("disjoint_borrow.lang", source);
    assert!(
        matches!(some_lang::driver::execute_checked(&checked, Default::default()),
        some_lang::runtime::ExecutionOutcome::Returned { output, .. } if output == b"15")
    );
    check_capability_rejection(
        "overlapping_borrow.lang",
        &source.replace("&mut a[1]", "&mut a[0]"),
    );
}

#[test]
fn clear_with_an_external_element_loan_is_rejected() {
    check_capability_rejection(
        "arrays_analysis_clear_external.lang",
        "fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let element = &a[0];\n\
             clear(&mut a);\n\
             drop element;\n\
         }\n",
    );
}

#[test]
fn an_appended_subslice_keeps_its_lender_alive_across_a_call() {
    let source = r#"
        import /fmt/raw as out;
        fn append(rows: &mut Array<&[u8]>, key: &[u8]) -> void {
            push(rows, &key[1..]);
        }
        fn main() -> void {
            let @rows = array::<&[u8]>();
            let key: Array<u8> = [65, 66];
            append(&mut rows, &key[..]);
            let s = rows[0];
            out::write_i64(s[0] as i64);
            drop s;
            drop rows;
            drop key;
        }
    "#;
    assert_eq!(program::run("append.lang", source), b"66");
    check_capability_rejection(
        "append_live.lang",
        &source.replace("drop rows;\n            drop key;", "drop key; drop rows;"),
    );
}

#[test]
fn copying_a_plain_member_field_does_not_copy_its_siblings_loan() {
    let source = r#"
        struct Size { width: i64; }
        struct Node { measure: Option<i64>; }
        struct Row { source: &Node; size: Size; }
        fn measure(rows: &[Row], i: usize) -> i64 {
            let row = &rows[i];
            let source = (*row).source;
            match (&(*source).measure) {
                Option::Some(n) => *n + (*row).size.width,
                Option::None => 0,
            }
        }
        fn main() -> void {
            let first = Node { measure: Option::None };
            let @second = Node { measure: Option::Some(40) };
            let @rows = array::<Row>();
            push(&mut rows, Row { source: &first, size: Size { width: 2 } });
            let field = &rows[0].size;
            let size = *field;
            let @other = array::<Row>();
            push(&mut other, Row { source: &second, size: size });
            if (measure(&other[..], 0) != 42) { abort(); }
        }
    "#;
    program::run("plain_member.lang", source);
    let errors = check_capability_rejection(
        "live_member.lang",
        &source.replace("if (measure", "second.measure = Option::None; if (measure"),
    );
    assert_eq!(errors[0].code.code(), "C008", "{errors:?}");
}

#[test]
fn recursive_array_members_retain_loans_when_indices_are_erased() {
    let source = r#"
        enum Tree { Leaf(&[u8]), Branch(Array<Tree>) }
        fn branch(nodes: Array<Tree>) -> Tree { Tree::Branch(move nodes) }
        fn build(data: &[u8]) -> Tree {
            let child = branch([Tree::Leaf(data)]);
            PARENT
        }
        fn main() -> void {
            let @data: Array<u8> = [1, 2];
            let tree = build(&data[..]);
            CHANGE
        }
    "#;
    // Erase the outer index at a call boundary or during a local append.
    for parent in [
        "branch([move child])",
        "let @nodes = array::<Tree>(); push(&mut nodes, move child); Tree::Branch(move nodes)",
    ] {
        let tree = source.replace("PARENT", parent);
        program::run(
            "drop_tree.lang",
            &tree.replace("CHANGE", "drop tree; data = [3];"),
        );
        let errors = check_capability_rejection(
            "live_tree.lang",
            &tree.replace("CHANGE", "data = [3]; drop tree;"),
        );
        assert_eq!(errors[0].code.code(), "C008", "{errors:?}");
    }
}

#[test]
fn storing_a_literal_replaces_the_old_field_loan_in_the_caller() {
    let source = r#"
        import /fmt/raw as out;
        struct Entry { key: &[u8]; }
        fn set(e: &mut Entry) -> void { (*e).key = "A"; }
        fn main() -> void {
            let bytes: Array<u8> = [66];
            let @e = Entry { key: &bytes[..] };
            set(&mut e);
            drop bytes;
            out::write_i64(e.key[0] as i64);
        }
    "#;
    assert_eq!(program::run("store_literal.lang", source), b"65");
    check_capability_rejection("still_borrowed.lang", &source.replace("set(&mut e);", ""));
}
