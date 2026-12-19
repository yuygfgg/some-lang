//! A separation proof is valid only for the selected elements at one access.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, run};

#[test]
fn adjacent_writable_slices_keep_their_original_offsets() {
    let source = r#"
        import /fmt/raw as out;
        fn edit(k: usize) -> void {
            let @a = [1, 2, 3, 4];
            let left = &mut a[..k];
            let right = &mut a[k..];
            left[0] += 10;
            right[0] += 20;
            out::write_i64(left[0] + right[0]);
        }
        fn main() -> void { edit(1); edit(2); }
    "#;
    assert_eq!(run("adjacent.lang", source), b"3334");
    let inline = source.replace("@a =", "@a: [i64; 4] =");
    assert_eq!(run("inline.lang", &inline), b"3334");
    rejects("overlap.lang", &source.replace("a[..k]", "a[..k + 1]"));
}

#[test]
fn an_ordered_pair_permits_disjoint_element_and_parent_access() {
    let source = r#"
        import /fmt/raw as out;
        fn edit(a: &mut [i64], i: usize, j: usize) -> void {
            if (i < j) {
                let left = &mut a[i];
                a[j] += 2;
                let right = &mut a[j];
                *left += 3;
                *right += 4;
                out::write_i64(*left + *right);
            }
        }
        fn main() -> void {
            let @a = [1, 2, 3];
            edit(&mut a[1..], 0, 1);
            edit(&mut a[..], 0, 0);
        }
    "#;
    assert_eq!(run("ordered.lang", source), b"14");
    rejects("weak_order.lang", &source.replace("i < j", "i <= j"));
    rejects(
        "same_element.lang",
        &source.replace("a[j] += 2", "a[i] += 2"),
    );
    rejects("duplicate.lang", &source.replace("&mut a[j]", "&mut a[i]"));
}

#[test]
fn every_live_borrow_must_be_disjoint() {
    let source = r#"
        import /fmt/raw as out;
        fn combine(a: &mut [i64], i: usize, j: usize) -> void {
            if (i < j) {
                let left = &a[..i];
                let middle = &mut a[i..j];
                let right = &mut a[j..];
                middle[0] += left[0];
                right[0] += middle[0];
                out::write_i64(right[0]);
            }
        }
        fn main() -> void {
            let @a = [1, 2, 3];
            combine(&mut a[..], 1, 2);
        }
    "#;
    assert_eq!(run("three_views.lang", source), b"6");
    rejects("overlap_middle.lang", &source.replace("a[j..]", "a[i..]"));
    rejects("overlap_left.lang", &source.replace("a[j..]", "a[..i]"));
}

#[test]
fn a_borrow_uses_the_bounds_captured_at_creation() {
    let source = r#"
        import /fmt/raw as out;
        fn reduce(@k: usize) -> void {
            let @a = [1, 2, 3];
            let left = &mut a[..k];
            k += 1;
            let right = &mut a[k..];
            left[0] += 3;
            right[0] += 4;
            out::write_i64(left[0] + right[0]);
        }
        fn main() -> void { reduce(1); }
    "#;
    assert_eq!(run("snapshot.lang", source), b"11");
    rejects("changed_bound.lang", &source.replace("k += 1", "k -= 1"));
    let aliased = format!(
        "fn reset(p: &mut usize) -> void {{ *p = 0; }} {}",
        source.replace("k += 1", "reset(&mut k)")
    );
    rejects("aliased_bound.lang", &aliased);
}

#[test]
fn disjoint_elements_can_cross_a_call_without_losing_vacancies() {
    let source = r#"
        import /fmt/raw as out;
        fn exchange(a: &mut i64, b: &mut i64) -> void {
            let x = move *a;
            let y = move *b;
            *a = y;
            *b = x;
        }
        fn select(a: &mut [i64], i: usize, j: usize) -> void {
            if (i != j) {
                let first = &mut a[i];
                let second = &mut a[j];
                exchange(move first, move second);
            }
        }
        fn main() -> void {
            let @a = [1, 2];
            select(&mut a[..], 0, 1);
            out::write_i64(a[0]); out::write_i64(a[1]);
        }
    "#;
    assert_eq!(run("exchange.lang", source), b"21");
    rejects("unrestored.lang", &source.replace("*a = y;", "*b = y;"));
    rejects("double_move.lang", &source.replace("move *b", "move *a"));
    rejects("unknown_order.lang", &source.replace("i != j", "i <= j"));
}

#[test]
fn writing_a_sibling_cannot_repair_a_vacant_member() {
    for operation in [
        "let x = &mut a[0]; let y = &mut a[1]; let old = move *x; *y = 8; out::write_i64(*x);",
        "let (x, y) = split_at(&mut a[..], 1); drop x[0]; y[0] = 8; out::write_i64(x[0]);",
        "let (l, r) = split_at(&mut a[..], 1); let x = &mut l[0]; let y = &mut r[0];
         let old = move *x; *y = 8; out::write_i64(*x);",
    ] {
        rejects(
            "wrong_restore.lang",
            &format!(
                "import /fmt/raw as out;
                 fn process(a: &mut [i64]) -> void {{ {operation} }}
                 fn main() -> void {{ let @a = [1, 2]; process(&mut a[..]); }}"
            ),
        );
    }
}

#[test]
fn a_callee_must_repair_the_same_relative_slice_member() {
    for split in [
        "let x = &mut a[..k]; let y = &mut a[k..];",
        "let y = &mut a[..k]; let x = &mut a[k..];",
        "let (x, y) = split_at(&mut a[..], k);",
        "let l = &mut a[..1]; let r = &mut a[1..]; let x = &mut l[..]; let y = &mut r[..];",
    ] {
        let source = format!(
            "import /fmt/raw as out;
             fn edit(x: &mut [i64], y: &mut [i64]) -> void {{
                 drop x[0];
                 x[0] = 9;
                 out::write_i64(x[0]);
             }}
             fn work(a: &mut [i64], k: usize) -> void {{
                 {split}
                 edit(move x, move y);
             }}
             fn main() -> void {{ let @a = [1, 2]; work(&mut a[..], 1); }}"
        );
        assert_eq!(run("restored.lang", &source), b"9");
        let wrong = source.replace("x[0] = 9", "y[0] = 9");
        rejects("different_view.lang", &wrong);
        rejects(
            "vacant_return.lang",
            &wrong.replace("out::write_i64(x[0]);", ""),
        );
    }
}

#[test]
fn two_dynamic_extractions_need_distinct_evaluated_indices() {
    let source = "
        import /fmt/raw as out;
        fn f(i: usize, j: usize) -> void {
            let @xs = [4, 3];
            if (i < j) {
                let x = move xs[i];
                let y = move xs[j];
                out::write_i64(x + y);
            }
        }
        fn main() -> void { f(0, 1); }";
    assert_eq!(run("distinct_moves.lang", source), b"7");
    assert_eq!(
        run("distinct_read.lang", &source.replace("move xs[j]", "xs[j]")),
        b"7"
    );
    rejects("not_distinct.lang", &source.replace("i < j", "i <= j"));
    rejects(
        "same_index.lang",
        &source.replace("move xs[j]", "move xs[i]"),
    );
    rejects(
        "repeat.lang",
        &source.replace("out::write_i64(x + y);", "out::write_i64(xs[i]);"),
    );
}

#[test]
fn two_views_created_before_a_loop_remain_disjoint() {
    let program = "
        import /fmt/raw as out;
        fn combine(k: usize) -> void {
            let @a = [1, 2, 3, 4];
            let left = &mut a[..k];
            let right = &mut a[k..];
            for (i in 0..k) { left[i] += right[i]; }
            out::write_i64(a[1]);
        }
        fn main() -> void { combine(2); }";
    assert_eq!(run("before_loop.lang", program), b"6");
    rejects("overlap_in_loop.lang", &program.replace("k..", "k - 1.."));
}

#[test]
fn an_immutable_parameter_can_split_the_same_view_on_each_iteration() {
    let program = "
        import /fmt/raw as out;
        fn blend(a: &mut [i64], k: usize) -> void {
            for (i in 0..k) {
                let left = &mut a[..k];
                let right = &mut a[k..];
                left[i] += right[i];
            }
        }
        fn main() -> void {
            let @a = [1, 2, 3, 4];
            blend(&mut a[..], 2);
            out::write_i64(a[1]);
        }";
    assert_eq!(run("stable_split.lang", program), b"6");
    rejects("overlap.lang", &program.replace("a[k..]", "a[k - 1..]"));
    let changed = program
        .replace(" k: usize", " @k: usize")
        .replace("let right", "k -= 1; let right");
    rejects("changed_bound.lang", &changed);
}

#[test]
fn proved_indices_also_apply_to_slice_bounds_and_removal() {
    let source = r#"
        import /fmt/raw as out;
        fn select(k: usize) -> void {
            let @a: Array<i64> = [10, 20, 30, 40];
            if (k == 1) {
                let s = &mut a[k..];
                let t = &mut s[k..];
                drop t[0];
                out::write_i64(a[1]);
            }
        }
        fn main() -> void { select(1); }
    "#;
    assert_eq!(run("guarded_bounds.lang", source), b"20");
    rejects("guarded_hole.lang", &source.replace("a[1]", "a[2]"));
    let remove = r#"
        import /fmt/raw as out;
        fn take(k: usize) -> void {
            let @a: Array<i64> = [10, 20, 30];
            drop a[0];
            if (k > 0 && k < 2) { out::write_i64(remove(&mut a, k)); }
        }
        fn main() -> void { take(1); }
    "#;
    assert_eq!(run("guarded_remove.lang", remove), b"20");
    rejects("may_remove_hole.lang", &remove.replace("k > 0 && ", ""));
}

#[test]
fn a_slice_keeps_its_offset_after_intermediate_holders_end() {
    for (release, finish) in [
        ("drop middle;", "drop leaf; drop outer;"),
        ("", "drop leaf; drop middle; drop outer;"),
        ("", ""),
    ] {
        let source = format!(
            "import /fmt/raw as out;
            fn main() -> void {{
                let @a: Array<i64> = [10, 20, 30, 40];
                let outer = &mut a[1..4];
                let middle = &mut outer[1..3];
                let leaf = &mut middle[0..1];
                {release}
                drop leaf[0];
                {finish}
                out::write_i64(a[1]);
            }}"
        );
        assert_eq!(run("preserved_offset.lang", &source), b"20");
        rejects("vacant_leaf.lang", &source.replace("a[1]);", "a[2]);"));
    }
}

#[test]
fn a_new_subslice_excludes_holes_in_the_owners_coordinates() {
    let source = "
        import /fmt/raw as out;
        fn main() -> void {
            let @a: Array<i64> = [10, 20, 30, 40];
            let s = &mut a[1..4];
            drop s[0];
            let t = &s[1..2];
            out::write_i64(t[0]);
        }";
    assert_eq!(run("adjacent_view.lang", source), b"30");
    rejects(
        "includes_hole.lang",
        &source
            .replace("s[1..2]", "s[0..1]")
            .replace("out::write_i64(t[0]);", "drop t;"),
    );
}

#[test]
fn a_split_keeps_the_source_offset_on_both_halves() {
    for operation in ["drop right[0];", "take(move right);"] {
        let source = format!(
            "
            import /fmt/raw as out;
            fn take(s: &mut [i64]) -> void {{ drop s[0]; }}
            fn split(k: usize) -> void {{
                let @a: Array<i64> = [10, 20, 30, 40];
                if (k != 1) {{ return; }}
                let (left, right) = split_at(&mut a[1..4], k);
                {operation}
                out::write_i64(a[1]);
            }}
            fn main() -> void {{ split(1); }}"
        );
        assert_eq!(run("split_origin.lang", &source), b"20");
        let hole = source.replace("a[1]);", "a[2]);");
        rejects("split_hole.lang", &hole);
        rejects(
            "split_wrong_write.lang",
            &hole.replace("out::write_i64", "left[0] = 8; out::write_i64"),
        );
        let restored = hole.replace("out::write_i64", "a[2] = 8; out::write_i64");
        assert_eq!(run("split_restore.lang", &restored), b"8");
    }
}

#[test]
fn a_boxed_array_never_inherits_an_offset_from_its_elements() {
    for items in ["1, 2, 3", "&n[1..], &n[1..]", "&n[1..], &n[2..]"] {
        for consume in ["drop (*b)[0];", "let item = move (*b)[0]; drop item;"] {
            let source = format!(
                "
                fn main() -> void {{
                    let n = [1, 2, 3];
                    let @b = boxed([{items}]);
                    {consume}
                    let c = unbox(move b);
                    let _ = c[1];
                }}"
            );
            run("boxed_neighbor.lang", &source);
            rejects("boxed_hole.lang", &source.replace("c[1]", "c[0]"));
        }
    }
}

#[test]
fn a_conditional_view_retains_every_possible_vacancy() {
    for consume in ["drop view[0];", "let item = move view[0]; drop item;"] {
        let source = format!(
            "
            fn select(a: &mut [i64], k: usize) -> &mut [i64] {{
                if (k == 0) {{ &mut a[1..] }} else {{ &mut a[2..] }}
            }}
            fn test(k: usize) -> void {{
                let @a: Array<i64> = [10, 20, 30, 40, 50];
                let view = select(&mut a[1..], k);
                {consume}
                let _ = a[1];
                a[2] = 2;
                a[3] = 3;
                let _ = a[2] + a[3];
            }}
            fn main() -> void {{ test(0); test(1); }}"
        );
        run("conditional_offset.lang", &source);
        let reborrow = source.replace(
            "if (k == 0) { &mut a[1..] } else { &mut a[2..] }",
            "let part = if (k == 0) { &mut a[..] } else { &mut a[1..] };
             &mut part[1..]",
        );
        run("conditional_reborrow.lang", &reborrow);
        for write in ["a[2] = 2;", "a[3] = 3;"] {
            rejects("possible_vacancy.lang", &source.replace(write, ""));
            rejects("possible_reborrow_hole.lang", &reborrow.replace(write, ""));
        }
        rejects(
            "unknown_offset.lang",
            &source.replace("&mut a[2..]", "&mut a[k - 1..]"),
        );
    }
}

#[test]
fn a_large_set_of_possible_origins_cannot_lose_the_last_vacancy() {
    let mut selection = "&mut a[9..]".to_owned();
    for i in (0..9).rev() {
        selection = format!("if (k == {i}) {{ &mut a[{i}..] }} else {{ {selection} }}");
    }
    let source = format!(
        "
        fn select(a: &mut [i64], k: usize) -> &mut [i64] {{ {selection} }}
        fn main() -> void {{
            let @a: Array<i64> = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
            let view = select(&mut a[..], 9);
            drop view[0];
            let _ = a[9];
        }}"
    );
    rejects("many_views.lang", &source);
}

#[test]
fn returned_slices_translate_their_start_at_each_call_boundary() {
    for consume in ["drop view[0];", "consume(move view);"] {
        let source = format!(
            "
            fn tail(s: &mut [i64]) -> &mut [i64] {{ &mut s[1..] }}
            fn nested(s: &mut [i64]) -> &mut [i64] {{ tail(&mut s[1..]) }}
            fn consume(s: &mut [i64]) -> void {{ drop s[0]; }}
            fn main() -> void {{
                let @a: Array<i64> = [10, 20, 30, 40, 50];
                let view = nested(&mut a[1..]);
                {consume}
                let _ = a[2];
                a[3] = 4;
                if (a[3] != 4) {{ abort(); }}
            }}"
        );
        run("returned_view.lang", &source);
        rejects(
            "returned_hole.lang",
            &source.replace("a[3] = 4;", "a[2] = 4;"),
        );
    }
}

#[test]
fn a_callee_translates_a_nested_view_vacancy_once() {
    let source = "
        import /fmt/raw as out;
        fn take(s: &mut [i64]) -> void { drop s[0]; }
        fn main() -> void {
            let @a: Array<i64> = [10, 20, 30, 40];
            let outer = &mut a[1..4];
            let inner = &mut outer[1..3];
            take(&mut inner[..]);
            out::write_i64(a[1]);
        }";
    assert_eq!(run("translated.lang", source), b"20");
    rejects("translated_hole.lang", &source.replace("a[1]);", "a[2]);"));
}
