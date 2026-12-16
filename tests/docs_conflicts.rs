//! Documentation-conflict regressions.
//!
//! These tests pin the sound source rules that resolve the documented
//! spec/implementation conflicts. They are executable assertions for
//! `docs/syntax.md`, `docs/language-guide.md`, `docs/implementation-decisions.md`,
//! and `docs/conformance-map.md`.

#[path = "support/program.rs"]
pub mod program;

use program::run;
use some_lang::driver::compile_source;

#[test]
fn index_and_slice_bases_auto_dereference_one_reference_level() {
    let output = run(
        "docs_index_base.lang",
        "fn main() -> void {\n\
             let @a: [i64; 3] = [10, 20, 30];\n\
             let v = &mut a[..];\n\
             v[1] += 2;\n\
             drop v;\n\
             let s = &a[..];\n\
             print_i64(s[1]);\n\
             let part = &a[1..3];\n\
             print_i64(part[0]);\n\
         }\n",
    );
    assert_eq!(output, b"2222");
}

#[test]
fn exclusive_parameter_reborrow_is_allowed_but_locals_still_need_move() {
    let output = run(
        "docs_parameter_reborrow.lang",
        "fn set(slot: &mut i64, v: i64) -> void { *slot = v; }\n\
         fn wrap(slot: &mut i64) -> void { set(slot, 9); }\n\
         fn main() -> void { let @x: i64 = 1; wrap(&mut x); print_i64(x); }\n",
    );
    assert_eq!(output, b"9");

    let diagnostics = compile_source(
        "docs_local_needs_move.lang",
        "fn set(slot: &mut i64, v: i64) -> void { *slot = v; }\n\
         fn main() -> void { let @x: i64 = 1; let r = &mut x; set(r, 5); }\n",
    )
    .expect_err("a local exclusive reference still needs `move`");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("move required")),
        "expected a move-required diagnostic, got {diagnostics:?}"
    );
}

#[test]
fn expression_statements_require_explicit_discard() {
    let source = r#"
        fn make_array() -> Array<i64> { [1, 2] }
        fn main() -> void {
            make_array();
            parse_i64("bad");
            42;
            1 + 2;
            if (true) { 1 } else { 2 };
            match (true) { true => true, false => false };
            { 3 };
            let f = || { 4; };
        }
    "#;
    let errors = compile_source("unused.lang", source).unwrap_err();
    let discarded = errors
        .iter()
        .map(|error| {
            assert_eq!(error.code.code(), "T001");
            assert!(error.message.contains("discards a value"), "{error:?}");
            assert!(error.notes.iter().any(|note| note.contains("let _ = ")));
            &source[error.primary.start as usize..error.primary.end as usize]
        })
        .collect::<Vec<_>>();
    assert_eq!(
        discarded,
        [
            "make_array()",
            r#"parse_i64("bad")"#,
            "42",
            "1 + 2",
            "if (true) { 1 } else { 2 }",
            "match (true) { true => true, false => false }",
            "{ 3 }",
            "4"
        ]
    );
    assert!(errors[1].message.contains("Result<i64, ParseError>"));
}

#[test]
fn try_propagates_the_error_but_the_success_value_still_needs_a_use() {
    let source = r#"
        fn read() -> Result<void, ParseError> {
            parse_i64("1")?;
            Result::Ok(())
        }
        fn main() -> void { let _ = read(); }
    "#;
    let errors = compile_source("unused_try.lang", source).unwrap_err();
    assert!(
        errors[0].message.contains("discards a value of type `i64`"),
        "{errors:?}"
    );
    let fixed = source.replace("parse_i64", "let _ = parse_i64");
    assert_eq!(run("discard_try.lang", &fixed), b"");
}

#[test]
fn implicit_closure_capture_is_a_value_snapshot() {
    let output = run(
        "docs_capture_snapshot.lang",
        "fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let f = |v: i64| v + x;\n\
             x = 5;\n\
             print_i64(f(1));\n\
         }\n",
    );
    assert_eq!(
        output, b"2",
        "an implicit capture stores the value at creation, not a shared reference"
    );
}

#[test]
fn print_and_parse_accept_array_inline_and_subslice_byte_views() {
    let output = run(
        "docs_byte_views.lang",
        "fn main() -> void {\n\
             let a: Array<u8> = [65, 66, 67];\n\
             print(a);\n\
             print(&a[1..3]);\n\
             let b: [u8; 3] = [45, 52, 50];\n\
             print(b);\n\
             match (parse_i64(b)) {\n\
                 Result::Ok(value) => { print_i64(value); },\n\
                 Result::Err(error) => { drop error; print_i64(-1); },\n\
             }\n\
             let digits: Array<u8> = [49, 50];\n\
             match (parse_i64(digits)) { Result::Ok(v) => print_i64(v), Result::Err(e) => { drop e; } }\n\
             let rows: [[u8; 1]; 1] = [[33]];\n\
             print(rows[index()]); print([63]);\n\
             print(\"\\n\");\n\
         }\nfn index() -> usize { print(\".\"); 0 }\n",
    );
    assert_eq!(output, b"ABCBC-42-4212.!?\n");
}
