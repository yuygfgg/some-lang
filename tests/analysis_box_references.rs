//! A box owns its payload. A reference stored in that payload owns a separate grant.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, run};

#[test]
fn replacing_a_boxed_reference_releases_only_the_old_grant() {
    for (access, destination) in [
        ("", "*x"),
        ("let p = &mut *x;", "*p"),
        ("let p = &mut x;", "**p"),
    ] {
        for borrow in ["&", "&mut "] {
            let source = format!(
                "import /fmt/raw as out;
                 fn main() -> void {{
                     let @a = 1;
                     let @b = 2;
                     let @x = boxed({borrow}a);
                     {access}
                     {destination} = {borrow}b;
                     a = 3;
                     out::write_i64(**x);
                 }}"
            );
            assert_eq!(run("replace_reference.lang", &source), b"2");
            rejects("new_grant.lang", &source.replace("a = 3;", "b = 3;"));
        }
    }
}

#[test]
fn extracted_references_keep_their_lenders_alive() {
    for (borrow, extract) in [("&", "*x"), ("&", "move *x"), ("&mut ", "move *x")] {
        let source = format!(
            "fn main() -> void {{
                 let @a = 1;
                 let @b = 2;
                 let @x = boxed({borrow}a);
                 let old = {extract};
                 *x = {borrow}b;
                 drop x;
                 b = 4;
                 if (*old != 1) {{ abort(); }}
             }}"
        );
        assert_eq!(run("extract.lang", &source), b"");
        rejects("extracted_grant.lang", &source.replace("b = 4;", "a = 4;"));
    }
}

#[test]
fn a_borrow_of_the_descriptor_controls_access_to_the_stored_reference() {
    let source = "fn main() -> void {
        let @a = 1;
        let @x = boxed(&mut a);
        let p = &mut *x;
        **p = 3;
        if (**p != 3) { abort(); }
    }";
    assert_eq!(run("descriptor.lang", source), b"");
    for access in ["**x = 3;", "let _ = **x;", "drop *x;"] {
        rejects(
            "suspended_descriptor.lang",
            &source.replace("**p = 3;", access),
        );
    }
    rejects("shared_descriptor.lang", &source.replace("&mut *x", "&*x"));
}

#[test]
fn capture_and_field_paths_follow_their_own_box_steps() {
    let source = "fn main() -> void {
        let @a = 1;
        let @b = 2;
        let @pair = (boxed(&a), &b);
        *pair.0 = &b;
        a = 4;
        if (**pair.0 + *pair.1 != 4) { abort(); }
        let f = || with (owner = boxed(&a)) { **owner };
        if (f() != 4) { abort(); }
    }";
    assert_eq!(run("box_path.lang", source), b"");
    rejects("capture.lang", &source.replace("if (f()", "a = 5; if (f()"));
}

#[test]
fn callable_replacement_and_task_obligations_survive_box_projection() {
    let source = "fn main() -> void {
        let @a = 1;
        let @b = 2;
        let @x: Box<fn() -> i64> = boxed(|| with (p = &a) { *p });
        *x = || with (q = &b) { *q };
        a = 4;
        if ((*x)() != 2) { abort(); }
    }";
    assert_eq!(run("box_callable.lang", source), b"");
    rejects("new_capture.lang", &source.replace("a = 4;", "b = 4;"));
    let errors = rejects(
        "task_grant.lang",
        "fn main() -> void {
            let a = 1;
            let @x = boxed(spawn(|| with (p = &a) { *p }));
            *x = spawn(|| 2);
            let _ = join(move *x);
        }",
    );
    assert!(errors.iter().any(|e| e.code.code() == "C014"), "{errors:?}");
}

#[test]
fn a_replacement_cannot_cross_a_missing_inner_handle() {
    for (setup, outer, inner) in [("", "*x", "**x"), ("let p = &mut *x;", "*p", "**p")] {
        let source = format!(
            "fn main() -> void {{
                let @x = boxed(boxed(1));
                {setup}
                let old = move {inner};
                {inner} = 3;
                if (**x != 3) {{ abort(); }}
            }}"
        );
        assert_eq!(run("nested_refill.lang", &source), b"");
        for remove in [format!("let old = move {outer};"), format!("drop {outer};")] {
            let missing = source.replace(&format!("let old = move {inner};"), &remove);
            rejects("missing_handle.lang", &missing);
        }
    }
    rejects(
        "different_vacancies.lang",
        "fn test(flag: bool) -> void {
            let @x = boxed(boxed(1));
            if (flag) { drop *x; } else { drop **x; }
            **x = 3;
        }
        fn main() -> void { test(false); test(true); }",
    );
}
