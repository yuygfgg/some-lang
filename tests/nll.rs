//! Non-lexical lifetimes must agree with concrete loan checks and native execution.

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, run};

fn returns(source: &str, expected: &[u8]) {
    #[cfg(feature = "native")]
    native::expect(
        &program::checked("lifetime.lang", source),
        &[false, true],
        0,
        expected,
    );
    #[cfg(not(feature = "native"))]
    assert_eq!(run("lifetime.lang", source), expected);
}

#[test]
fn writing_owned_bytes_does_not_retain_the_source_descriptor() {
    let source = r#"
struct Text { bytes: Array<u8>; }
struct View { data: &[u8]; }
fn bytes(t: &Text) -> &[u8] { &(*t).bytes[..] }
fn append(out: &mut Text, part: &View) -> void {
    push(&mut (*out).bytes, (*part).data[0]);
}
fn main() -> void {
    let original = Text { bytes: [42] };
    let @out = Text { bytes: array::<u8>() };
    let part = View { data: bytes(&original) };
    append(&mut out, &part);
    let texts = [move original];
    if (texts[0].bytes[0] != out.bytes[0]) { abort(); }
}
"#;
    run("output_buffer.lang", source);
    rejects(
        "later_use.lang",
        &source.replace("if (texts", "drop part; if (texts"),
    );
    let retained = source
        .replace("out: &mut Text", "out: &mut Array<&View>")
        .replace(
            "push(&mut (*out).bytes, (*part).data[0]);",
            "push(out, part);",
        )
        .replace("Text { bytes: array::<u8>() }", "array::<&View>()")
        .replace("out.bytes[0]", "(*out[0]).data[0]");
    rejects("retaining_output.lang", &retained);
}

#[test]
fn last_read_write_and_unused_binding_release_their_loans() {
    returns(
        r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @n = 1;
            let unused = &mut n;
            let first = &n;
            out::write_i64(*first);
            n += 2;
            let second = &mut n;
            *second += 4;
            out::write_i64(n);
            let @items = [n, 9];
            let slice = &items[..];
            out::write_i64(slice[0]);
            push(&mut items, 11);
            out::write_i64(items[2]);
        }
        "#,
        b"17711",
    );
}

#[test]
fn copies_moves_and_returned_reborrows_preserve_other_holders() {
    let source = r#"
        import /fmt/raw as out;
        fn view(x: &mut i64) -> &i64 { &*x }
        fn main() -> void {
            let @n = 4;
            let p = &mut n;
            let first = view(&mut *p);
            let copy = first;
            let moved = move copy;
            out::write_i64(*first);
            out::write_i64(*moved);
            n += 1;
            out::write_i64(n);
        }
    "#;
    assert_eq!(run("last_holder.lang", source), b"445");
    for action in ["n = 1;", "drop n;", "let bad = &mut n;"] {
        let bad = source.replace(
            "out::write_i64(*moved);",
            &format!("{action} out::write_i64(*moved);"),
        );
        rejects("live_copy.lang", &bad);
    }
}

#[test]
fn joining_a_reader_preserves_the_parents_exclusive_reference() {
    let source = r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @n = 4;
            let writer = &mut n;
            let view = &*writer;
            let child = spawn(|| with (p = view) *p);
            let local = *view;
            let other = join(move child);
            *writer = local + other;
            out::write_i64(n);
        }
    "#;
    returns(source, b"8");
    rejects(
        "before_join.lang",
        &source.replace("let other =", "*writer = 0; let other ="),
    );
    rejects(
        "surviving_copy.lang",
        &source.replace("out::write_i64(n);", "out::write_i64(*view);"),
    );
    let returned = source
        .replace("view) *p", "view) p")
        .replace("local + other", "local + *other");
    returns(&returned, b"8");
    rejects(
        "joined_reference.lang",
        &returned.replace("out::write_i64(n);", "out::write_i64(*other);"),
    );
}

#[test]
fn each_reassignment_starts_a_new_lifetime() {
    let source = r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @x = 1;
            let @y = 2;
            let @p = &x;
            out::write_i64(*p);
            x = 3;
            p = &y;
            out::write_i64(*p);
            y = 4;
            out::write_i64(x + y);
        }
    "#;
    assert_eq!(run("new_borrow.lang", source), b"127");
    rejects(
        "before_overwrite.lang",
        &source.replace("p = &y;", "out::write_i64(*p); p = &y;"),
    );
    rejects(
        "after_overwrite.lang",
        &source.replace("y = 4;", "y = 4; out::write_i64(*p);"),
    );
}

#[test]
fn a_holder_can_end_on_just_one_edge() {
    let source = r#"
        import /fmt/raw as out;
        fn branch(take: bool) -> void {
            let @x = 3;
            let r = &x;
            if (take) { out::write_i64(*r); }
            else { x = 4; }
            x += 1;
            out::write_i64(x);
        }
        fn main() -> void { branch(true); branch(false); }
    "#;
    returns(source, b"345");
    rejects(
        "read_after_join.lang",
        &source.replace("x += 1;", "out::write_i64(*r);"),
    );
}

#[test]
fn backedges_keep_the_old_value_until_loop_exit_or_replacement() {
    let source = r#"
        import /fmt/raw as out;
        fn repeat(count: i64) -> void {
            let @n = 7;
            let p = &n;
            let @i = 0;
            while (i < count) {
                out::write_i64(*p);
                i += 1;
                if (i == 1) { continue; }
            }
            n = 9;
            out::write_i64(n);
        }
        fn main() -> void { repeat(2); repeat(0); }
    "#;
    assert_eq!(run("loop_exit.lang", source), b"7799");
    rejects(
        "read_next_iteration.lang",
        &source.replace("i += 1;", "n = 8; i += 1;"),
    );
    let replace = source
        .replace("let p =", "let @p =")
        .replace("i += 1;", "n += 1; p = &n; i += 1;");
    assert_eq!(run("loop_rebind.lang", &replace), b"7899");
}

#[test]
fn a_dead_parent_releases_siblings_but_the_child_keeps_its_field() {
    let source = r#"
        import /fmt/raw as out;
        struct Pair { a: i64; b: i64; }
        fn main() -> void {
            let @s = Pair { a: 1, b: 2 };
            let p = &mut s;
            let q = &mut *p;
            let r = &mut (*q).a;
            out::write_i64(s.b);
            *r += 3;
            out::write_i64(s.a);
        }
    "#;
    assert_eq!(run("dead_parent.lang", source), b"24");
    let explicit = source.replace(
        "out::write_i64(s.b);",
        "drop q; drop p; out::write_i64(s.b);",
    );
    assert_eq!(run("explicit_parent.lang", &explicit), b"24");
    for action in ["s.a = 9;", "drop s;", "let bad = &s;"] {
        rejects(
            "live_child.lang",
            &source.replace("out::write_i64(s.b);", action),
        );
    }
}

#[test]
fn ordinary_aggregates_and_closures_end_after_the_last_read_or_call() {
    let source = r#"
        import /fmt/raw as out;
        struct View<T> { item: T; }
        fn main() -> void {
            let @x = 1;
            let v = View { item: (&mut x, 2) };
            *v.item.0 += v.item.1;
            x += 1;
            let f = || with (r = &x) { *r + 1 };
            out::write_i64(f());
            out::write_i64(f());
            x += 2;
            out::write_i64(x);
        }
    "#;
    returns(source, b"556");
    rejects(
        "another_call.lang",
        &source.replace("x += 2;", "x += 2; out::write_i64(f());"),
    );
}

#[test]
fn a_destructor_can_observe_its_borrow_until_lexical_cleanup() {
    let source = r#"
        import /fmt/raw as out;
        struct Guard { r: &i64; }
        drop(g: &mut Guard) { out::write_i64(*(*g).r); }
        fn main() -> void {
            let @x = 3;
            let pair = (Guard { r: &x }, 7);
            out::write_i64(pair.1);
        }
    "#;
    assert_eq!(run("guard_order.lang", source), b"73");
    rejects(
        "guard_still_live.lang",
        &source.replace("out::write_i64(pair.1);", "x += 1;"),
    );
}

#[test]
fn explicit_drop_and_a_borrow_of_the_holder_are_real_uses() {
    for (setup, use_later) in [
        ("", "drop r;"),
        ("let alias = &r;", "out::write_i64(**alias);"),
        ("let pair = (r, 1);", "out::write_i64(*pair.0);"),
    ] {
        let source = format!(
            "import /fmt/raw as out;
            fn main() -> void {{
                let @x = 2;
                let r = &x;
                out::write_i64(*r);
                {setup}
                x = 4;
                {use_later}
            }}"
        );
        rejects("still_live.lang", &source);
    }
}

#[test]
fn a_generator_retains_only_borrows_used_after_suspension() {
    let source = r#"
        import /fmt/raw as out;
        gen numbers() -> i64 {
            let @x = 4;
            let r = &mut x;
            yield *r;
            x = 7;
            yield x;
        }
        fn main() -> void {
            let @g = numbers();
            let item = next(&mut g);
            let @h = move g;
            match (next(&mut h)) {
                Option::Some(n) => out::write_i64(n),
                Option::None => abort(),
            }
        }
    "#;
    assert_eq!(run("movable_frame.lang", source), b"7");
    let live = source.replace("x = 7;\n            yield x;", "*r = 7; yield *r;");
    rejects("pinned_frame.lang", &live);
}

#[test]
fn a_later_use_on_the_complementary_path_does_not_pin_the_lender() {
    let source = r#"
        import /fmt/raw as out;
        fn choose(a: i64, b: i64) -> void {
            let @x = 3;
            let r = &x;
            if (a < b) { x = 5; }
            if (a >= b) { out::write_i64(*r); }
            out::write_i64(x);
        }
        fn main() -> void { choose(1, 2); choose(2, 2); choose(3, 2); }
    "#;
    returns(source, b"53333");
    let overlap = source.replace("a < b", "a <= b");
    rejects("overlapping_paths.lang", &overlap);
    let unreachable = source.replace("a >= b", "a != a");
    assert_eq!(run("dead_read.lang", &unreachable), b"533");
}

#[test]
fn unknown_or_changed_guards_cannot_end_a_loan() {
    let source = r#"
        import /fmt/raw as out;
        fn set(p: &mut bool) -> void { *p = false; }
        fn choose(@first: bool, other: bool) -> void {
            let @x = 3;
            let r = &x;
            if (first) { x = 5; }
            UPDATE
            if (!first) { out::write_i64(*r); }
        }
        fn main() -> void { choose(true, false); }
    "#;
    assert_eq!(
        run("unchanged_flag.lang", &source.replace("UPDATE", "")),
        b""
    );
    for update in ["first = other;", "set(&mut first);", "first = !first;"] {
        rejects("changed_flag.lang", &source.replace("UPDATE", update));
    }
}

#[test]
fn guarded_liveness_merges_backedges_and_join_predecessors() {
    let source = r#"
        import /fmt/raw as out;
        fn repeat(@first: bool) -> void {
            let @x = 1;
            let r = &x;
            let @i = 0;
            while (i < 2) {
                if (first) { x += 1; }
                if (!first) { out::write_i64(*r); }
                first = false;
                i += 1;
            }
        }
        fn main() -> void { repeat(true); }
    "#;
    rejects("loop_carried_read.lang", source);
}

#[test]
fn an_expired_intermediate_reference_preserves_the_grandparent_suspension() {
    let source = r#"
        import /fmt/raw as out;
        struct Pair { a: i64; b: i64; }
        fn main() -> void {
            let @s = Pair { a: 1, b: 2 };
            let root = &mut s;
            let mid = &mut *root;
            let leaf = &mut (*mid).a;
            out::write_i64((*root).b);
            out::write_i64(*leaf);
        }
    "#;
    for end in ["", "drop mid;"] {
        let bad = source.replace(
            "out::write_i64((*root).b);",
            &format!("{end} out::write_i64((*root).b);"),
        );
        rejects("suspended_root.lang", &bad);
        let good = bad.replace("out::write_i64(*leaf);", "").replace(
            "out::write_i64((*root).b);",
            "out::write_i64(*leaf); out::write_i64((*root).b);",
        );
        assert_eq!(run("restored_root.lang", &good), b"12");
    }
}

#[test]
fn a_long_alias_chain_ends_at_its_last_read() {
    // The direct and transitive aliases exceed the former 8192-link cutoff.
    let aliases = (1..=90)
        .map(|i| format!("let r{i} = &r{};\n", i - 1))
        .collect::<String>();
    let source = format!(
        "fn main() -> void {{
            let @n = 1;
            let r0 = &n;
            {aliases}
            let _ = *r90;
            n += 1;
        }}"
    );
    run("chain.lang", &source);
    let early = source.replace("let _ = *r90;", "n += 1; let _ = *r90;");
    let errors = rejects("live_chain.lang", &early);
    assert_eq!(errors[0].code.code(), "C008");
}

#[test]
fn aliases_of_a_reference_cell_keep_it_alive_until_their_last_use() {
    let source = r#"
        import /fmt/raw as out;
        fn pass(p: &&i64) -> &&i64 { p }
        fn main() -> void {
            let @n = 2;
            let @alias: &&i64;
            let r = &n;
            alias = pass(&r);
            let other = alias;
            out::write_i64(**other);
            out::write_i64(**alias);
            n = 3;
            out::write_i64(n);
        }
    "#;
    returns(source, b"223");
    for change in ["n = 4;", "drop r;"] {
        let bad = source.replace(
            "out::write_i64(**alias);",
            &format!("{change} out::write_i64(**alias);"),
        );
        rejects("descriptor_alias.lang", &bad);
    }
}

#[test]
fn a_call_can_observe_a_borrowed_record_or_return_a_captured_field() {
    let source = r#"
        import /fmt/raw as out;
        struct View { field: &i64; }
        fn read(v: &View) -> i64 { *(*v).field }
        fn main() -> void {
            let @n = 2;
            let v = View { field: &n };
            out::write_i64(read(&v));
            n = 3;
            let f = || with (id = 7, r = &n) { &id };
            let a = f();
            out::write_i64(*a);
            n = 4;
            out::write_i64(n);
        }
    "#;
    assert_eq!(run("last_call.lang", source), b"274");
    rejects(
        "capture_address.lang",
        &source.replace("out::write_i64(*a);", "drop f; out::write_i64(*a);"),
    );
}

#[test]
fn alias_escapes_into_owned_storage_still_observe_the_lender() {
    for use_after in [
        "let owner = boxed(&r); n = 8; out::write_i64(***owner);",
        "let a = [&r]; n = 8; out::write_i64(**a[0]);",
        "let watch = Guard { p: &r }; n = 8;",
    ] {
        let source = format!(
            "import /fmt/raw as out;
             struct Guard {{ p: &&i64; }}
             drop(g: &mut Guard) {{ out::write_i64(**(*g).p); }}
             fn main() -> void {{ let @n = 7; let r = &n; {use_after} }}"
        );
        rejects("escaped_address.lang", &source);
    }
}

#[test]
fn reassigned_parameters_can_borrow_and_release_locals() {
    let source = r#"
        import /fmt/raw as out;
        fn work(@p: &mut i64) -> void {
            let @n = 1;
            p = &mut n;
            *p += 2;
            n += 4;
            out::write_i64(n);
        }
        fn main() -> void { let @a = 0; work(&mut a); out::write_i64(a); }
    "#;
    assert_eq!(run("rebound_parameter.lang", source), b"70");
    rejects(
        "rebound_live.lang",
        &source.replace("out::write_i64(n);", "out::write_i64(*p);"),
    );
}

#[test]
fn a_generator_can_release_its_input_before_suspending() {
    let source = r#"
        import /fmt/raw as out;
        gen counter(p: &mut i64) -> i64 {
            *p += 1;
            yield *p;
            yield 8;
        }
        fn main() -> void {
            let @n = 2;
            let @g = counter(&mut n);
            let x = next(&mut g);
            n = 4;
            let y = next(&mut g);
            out::write_i64(n);
        }
    "#;
    returns(source, b"4");
    let explicit = source.replace("yield *p;", "let value = *p; drop p; yield value;");
    assert_eq!(run("drop_before_yield.lang", &explicit), b"4");
    for saved in ["yield *p;", "let alias = &*p; yield *alias;"] {
        let before = source.replace("yield 8;", saved);
        rejects("borrow_across_yield.lang", &before);
    }
}

#[test]
fn resuming_one_frame_does_not_release_another_instances_input() {
    let source = r#"
        gen once(p: &i64) -> i64 { yield *p; }
        fn make(p: &i64) -> Frame<once> { once(p) }
        fn main() -> void {
            let @n = 1;
            let input = &n;
            let @a = make(input);
            let @b = make(input);
            let first = next(&mut a);
            n = 2;
            let second = next(&mut b);
        }
    "#;
    rejects("sibling_grant.lang", source);
    rejects(
        "array_of_frames.lang",
        "gen once(p: &i64) -> i64 { yield *p; }
         fn main() -> void {
             let @n = 1;
             let @frames = array::<Frame<once>>();
             for (i in 0..2) { push(&mut frames, once(&n)); }
             let first = next(&mut frames[0]);
             n = 2;
             let second = next(&mut frames[1]);
         }",
    );
}

#[test]
fn sibling_frames_share_an_input_but_keep_distinct_locals_and_loans() {
    let source = r#"
        import /fmt/raw as out;
        fn read(p: &i64) -> i64 { *p }
        gen pair(p: &i64, owner: &mut i64) -> i64 {
            yield read(p);
            *owner += 1;
            yield *owner;
        }
        fn main() -> void {
            let @n = 2;
            let @x = 3;
            let @y = 4;
            let @first = pair(&n, &mut x);
            let _ = next(&mut first);
            let @second = pair(&n, &mut y);
            let _ = next(&mut second);
            let _ = next(&mut first);
            let _ = next(&mut second);
            drop first;
            drop second;
            out::write_i64(x + y);
        }
    "#;
    returns(source, b"9");
    for slot in ["n", "x", "y"] {
        let resume = "let _ = next(&mut second);";
        rejects(
            "live_sibling_loan.lang",
            &source.replacen(resume, &format!("{slot} = 9; {resume}"), 1),
        );
    }
}

#[test]
fn all_suspension_outcomes_must_release_the_input() {
    let source = r#"
        gen once(p: &mut i64, flag: bool) -> i64 {
            if (flag) { yield 1; *p += 1; }
            else { drop p; yield 2; }
        }
        fn test(flag: bool) -> void {
            let @n = 1;
            let @g = once(&mut n, flag);
            let first = next(&mut g);
            n = 2;
            let second = next(&mut g);
        }
        fn main() -> void { test(false); test(true); }
    "#;
    rejects("two_suspensions.lang", source);
    let joined = source.replace(
        "if (flag) { yield 1; *p += 1; }\n            else { drop p; yield 2; }",
        "if (!flag) { drop p; } yield 1; if (flag) { *p += 1; }",
    );
    rejects("joined_suspension.lang", &joined);
}

#[test]
fn independent_reference_fields_end_after_their_own_last_use() {
    let source = r#"
        import /fmt/raw as out;
        struct View { first: &i64; second: &mut i64; }
        fn main() -> void {
            let @x = 2;
            let @y = 3;
            let pair = (&x, &y);
            out::write_i64(*pair.0);
            x = 4;
            out::write_i64(*pair.1);
            let v = View { first: &x, second: &mut y };
            out::write_i64(*v.first);
            x = 5;
            *v.second += x;
            out::write_i64(y);
        }
    "#;
    returns(source, b"2348");
    let unused = source
        .replace("out::write_i64(*pair.0);", "")
        .replace("out::write_i64(*v.first);", "");
    assert_eq!(run("unused_fields.lang", &unused), b"38");
    for later in ["out::write_i64(*pair.0);", "let copy = pair;", "drop pair;"] {
        rejects(
            "whole_value_use.lang",
            &source.replace("x = 4;", &format!("x = 4; {later}")),
        );
    }
    rejects(
        "later_field_read.lang",
        &source.replace("x = 5;", "x = 5; out::write_i64(*v.first);"),
    );
}

#[test]
fn a_field_can_expire_on_an_edge_while_its_sibling_stays_live() {
    let source = r#"
        import /fmt/raw as out;
        fn test(flag: bool) -> void {
            let @x = 1;
            let @y = 2;
            let pair = (&mut x, &y);
            if (flag) { out::write_i64(*pair.0); }
            x = 3;
            out::write_i64(*pair.1);
        }
        fn main() -> void { test(true); test(false); }
    "#;
    returns(source, b"122");
    for later in ["drop pair;", "out::write_i64(*pair.0);"] {
        rejects(
            "field_join.lang",
            &source.replace("x = 3;", &format!("x = 3; {later}")),
        );
    }
}

#[test]
fn inserted_cleanup_preserves_verified_cursor_and_vacant_storage() {
    let source = r#"
        import /fmt/raw as out;
        struct View { unused: &i64; used: &i64; }
        fn unread() -> void {
            let @x = 6;
            let y = 7;
            let view = View { unused: &x, used: &y };
            x = 8;
            out::write_i64(*view.used);
        }
        fn inspect(items: Array<i64>) -> void {
            let @x = 1;
            let y = 2;
            let pair = (&x, &y);
            for (n in move items) {
                x = n;
                out::write_i64(*pair.1);
                return;
            }
            out::write_i64(*pair.0);
            out::write_i64(*pair.1);
        }
        fn maybe(flag: bool) -> void {
            let @x = 3;
            let y = 4;
            let @pair: (&i64, &i64);
            if (flag) { pair = (&x, &y); }
            if (flag) { out::write_i64(*pair.0); }
            x = 5;
        }
        fn main() -> void {
            inspect([6]);
            inspect(array::<i64>());
            maybe(false);
            maybe(true);
            unread();
        }
    "#;
    let mir = program::compile("verified_cleanup.lang", source);
    let issues = some_lang::mir::VerifyContext::new(&mir.signatures)
        .with_types(&mir.types)
        .with_definitions(&mir.definitions)
        .with_constants(&mir.constants)
        .with_frames(&mir.frame_layouts)
        .with_cleanup_sets(&mir.cleanup_sets)
        .verify_bodies(&mir.bodies);
    assert!(issues.is_empty(), "{issues:?}");
    returns(source, b"21237");
}
