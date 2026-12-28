//! Residual adversarial analysis/lowering regressions.
//!
//! Each case either must fail capability analysis or must check and execute
//! without a concrete resource violation. Sources are copied from the
//! confirmed repro corpus under /tmp/adversarial.

#[path = "support/program.rs"]
pub mod program;

use program::compile;
use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::Diagnostic;
use some_lang::driver::{check_main, compile_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

fn accepts_and_runs(name: &str, source: &str) {
    let program = compile(name, source);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { .. } | ExecutionOutcome::Aborted { .. } => {}
        other => panic!("expected `{name}` to run normally, got {other:?}"),
    }
}

fn rejects(name: &str, source: &str) -> Vec<Diagnostic> {
    let program = match compile_source(name, source) {
        Ok(program) => program,
        Err(diagnostics) => {
            program::assert_capability(name, &diagnostics);
            return diagnostics;
        }
    };
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    program::assert_capability(name, &diagnostics);
    diagnostics
}

#[test]
fn saved_assignment_destination_is_invalidated_by_rhs() {
    for (name, source) in [
        (
            "saved_helper_remove.lang",
            "fn shift(a: &mut Array<i64>) -> i64 { remove(a, 0) }
             fn main() -> void { let @a: Array<i64> = [1, 2]; a[0] = shift(&mut a); }",
        ),
        (
            "saved_returned_alias.lang",
            "fn identity(a: &mut Array<i64>) -> &mut Array<i64> { move a }
             fn shift(a: &mut Array<i64>) -> i64 { remove(a, 0) }
             fn main() -> void { let @a: Array<i64> = [1, 2]; a[1] = shift(identity(&mut a)); }",
        ),
        (
            "saved_callable_remove.lang",
            "fn shift(a: &mut Array<i64>) -> i64 { remove(a, 0) }
             fn main() -> void {
                 let @a: Array<i64> = [1, 2]; let f = shift; a[0] = f(&mut a);
             }",
        ),
        (
            "saved_field_ancestor_move.lang",
            "import /fmt/raw as out;\n\
             struct P { x: i64; y: i64; }\n\
             fn main() -> void {\n\
                 let @p = P { x: 1, y: 2 };\n\
                 p.x = { let q = move p; q.y };\n\
                 out::write_i64(p.x);\n\
             }\n",
        ),
        (
            "saved_field_ancestor_drop.lang",
            "import /fmt/raw as out;\n\
             struct P { x: i64; y: i64; }\n\
             fn main() -> void {\n\
                 let @p = P { x: 1, y: 2 };\n\
                 p.x = { drop p; 5 };\n\
                 out::write_i64(p.x);\n\
             }\n",
        ),
        (
            "saved_index_clear.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: Array<i64> = [1];\n\
                 a[0] = { clear(&mut a); 5 };\n\
                 out::write_i64(a[0]);\n\
             }\n",
        ),
        (
            "saved_index_push.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: Array<i64> = [10];\n\
                 a[0] = { push(&mut a, 20); 99 };\n\
                 out::write_i64(a[0]); out::write_i64(a[1]);\n\
             }\n",
        ),
        (
            "saved_index_replace_owner.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @a: Array<i64> = [1];\n\
                 let @b: Array<i64> = [2];\n\
                 a[0] = { a = move b; 5 };\n\
                 out::write_i64(a[0]);\n\
             }\n",
        ),
        (
            "saved_index_drop_via_ref.lang",
            "import /fmt/raw as out;\n\
             struct P { x: i64; y: i64; }\n\
             fn main() -> void {\n\
                 let @p = P { x: 1, y: 2 };\n\
                 let r = &mut p;\n\
                 p.x = { drop *r; 5 };\n\
                 out::write_i64(p.x);\n\
             }\n",
        ),
    ] {
        rejects(name, source);
    }
}

#[test]
fn a_consumed_field_does_not_invalidate_its_slot_or_another_capture() {
    program::run(
        "replace_box.lang",
        r#"
struct Pair { data: Box<i64>; tag: i64; }
fn replace(vacant p: &mut Pair) -> Result<void, i64> {
    let old = move (*p).data;
    (*p).data = boxed(unbox(move old) + (*p).tag);
    Result::Ok(())
}
fn main() -> void {
    let @pair = Pair { data: boxed(5), tag: 7 };
    match (replace(vacant &mut pair)) {
        Result::Ok(()) => { if (*pair.data != 12) { abort(); } },
        Result::Err(_) => abort(),
    }
}
"#,
    );
    program::run(
        "join_capture.lang",
        r#"
fn main() -> void {
    let @fee = 2;
    let done = spawn(|| 6);
    let @add = || with (task = move done, p = &mut fee) {
        *p += join(move task);
        *p
    };
    if (add() != 8) { abort(); }
}
"#,
    );
}

#[test]
fn a_saved_assignment_tracks_mutation_through_a_task_or_an_aggregate_argument() {
    for argument in ["move (*p).items", "&mut *(*p).items"] {
        let source = format!(
            r#"
            struct Input {{ items: &mut Array<i64>; }}
            fn shift(xs: &mut Array<i64>) -> i64 {{ remove(move xs, 0) }}
            fn main() -> void {{
                let @values = [1, 2];
                let @input = Input {{ items: &mut values }};
                let p = &mut input;
                values[1] = shift({argument});
            }}"#
        );
        let nested = source
            .replace(
                "let p = &mut input;",
                "let @r = &mut input; let p = &mut r;",
            )
            .replace("(*p).items", "(**p).items");
        for invalid in [&source, &nested] {
            let errors = compile_source("borrowed_record.lang", invalid).unwrap_err();
            assert_eq!(errors[0].code.code(), "C009", "{errors:?}");
        }
        program::run(
            "borrowed_reader.lang",
            &source.replace("remove(move xs, 0)", "xs[0]"),
        );
    }
    for source in [
        r#"
fn main() -> void {
    let @seed = [0];
    let @f = || with (values = [1, 2], other = &mut seed) {
        other = &mut values;
        values[1] = remove(move other, 0);
    };
    f();
}
"#,
        r#"
fn main() -> void {
    let @values = [1, 2];
    let task = spawn(|| with (p = &mut values) remove(move p, 0));
    values[1] = join(move task);
}
"#,
        r#"
struct Input { items: &mut Array<i64>; }
fn shift(d: Box<Input>) -> i64 { remove(move (*d).items, 0) }
fn main() -> void {
    let @values = [1, 2];
    values[1] = shift(boxed(Input { items: &mut values }));
}
"#,
        r#"
struct Input { items: &mut Array<i64>; }
fn shift(d: Input) -> i64 { remove(&mut *d.items, 0) }
fn main() -> void {
    let @values = [1, 2];
    values[1] = shift(Input { items: &mut values });
}
"#,
        r#"
struct Input { items: &mut Array<i64>; }
fn shift(d: &mut Input) -> i64 { remove(&mut *(*d).items, 0) }
fn forward(@d: Input) -> i64 { shift(&mut d) }
fn main() -> void {
    let @values = [1, 2];
    values[1] = forward(Input { items: &mut values });
}
"#,
    ] {
        let errors = compile_source("invalidated_slot.lang", source).unwrap_err();
        assert_eq!(errors[0].code.code(), "C009", "{errors:?}");
    }
}

#[test]
fn valid_saved_assignment_destinations_remain_accepted() {
    for (name, source) in [
        (
            "saved_aggregate_reader.lang",
            "struct Input { items: &mut Array<i64>; }
             fn read(d: Input) -> i64 { (*d.items)[0] }
             fn main() -> void {
                 let @values = [1, 2];
                 values[1] = read(Input { items: &mut values });
             }",
        ),
        (
            "saved_helper_writes_sibling.lang",
            "struct Pair { a: Array<i64>; b: Array<i64>; }
             fn update(p: &mut Pair) -> i64 { remove(&mut (*p).b, 0) }
             fn main() -> void { let @p = Pair { a: [10, 20], b: [1, 2] }; p.a[0] = update(&mut p); }",
        ),
        (
            "saved_helper_writes_value.lang",
            "fn set(a: &mut Array<i64>) -> i64 { a[0] = 5; 9 }
             fn main() -> void { let @a: Array<i64> = [1, 2]; a[0] = set(&mut a); }",
        ),
        (
            "saved_readonly_helper.lang",
            "fn read(a: &mut Array<i64>) -> i64 { a[0] }
             fn forward(a: &mut Array<i64>) -> i64 { read(a) }
             fn main() -> void { let @a: Array<i64> = [1, 2]; a[1] = forward(&mut a); }",
        ),
        (
            "saved_index_variable_mutation.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @i: usize = 0;\n\
                 let @a: [i64; 3] = [10, 20, 30];\n\
                 a[i] = { i = 2; 5 };\n\
                 out::write_i64(a[0]); out::write_i64(a[1]); out::write_i64(a[2]);\n\
             }\n",
        ),
        (
            "saved_self_move.lang",
            "import /fmt/raw as out;\n\
             struct P { x: i64; y: i64; }\n\
             fn main() -> void {\n\
                 let @p = P { x: 1, y: 2 };\n\
                 p.x = move p.x;\n\
                 out::write_i64(p.x);\n\
             }\n",
        ),
        (
            "saved_sibling_move.lang",
            "import /fmt/raw as out;\n\
             struct P { x: i64; y: i64; }\n\
             fn main() -> void {\n\
                 let @p = P { x: 1, y: 2 };\n\
                 p.x = move p.y;\n\
                 out::write_i64(p.x);\n\
             }\n",
        ),
    ] {
        accepts_and_runs(name, source);
    }
}

#[test]
fn temporary_reborrow_preserves_the_exclusive_lender() {
    rejects(
        "capture_storage_escape.lang",
        "import /fmt/raw as out;
         fn main() -> void {
             let f = || with (x = 5) { &x };
             let r = f(); drop f; out::write_i64(*r);
         }",
    );
    rejects(
        "temporary_owner_escape.lang",
        "import /fmt/raw as out;
         struct S { x: i64; }
         fn make() -> S { S { x: 3 } }
         fn invalid() -> &i64 { &make().x }
         fn main() -> void { let r = invalid(); out::write_i64(*r); }",
    );
    rejects(
        "temporary_reborrow_exclusive_lender.lang",
        "import /fmt/raw as out;
         fn view(a: &mut Array<i64>) -> &mut [i64] { &mut a[..] }
         fn main() -> void {
             let @a: Array<i64> = [1, 2];
             let r = &view(&mut a)[0];
             out::write_i64(a[1]);
             out::write_i64(*r);
         }",
    );
}

#[test]
fn removing_a_callable_transfers_only_its_capture_package() {
    let setup = "import /fmt/raw as out;
    fn main() -> void {
        let @x: i64 = 1;
        let @y: i64 = 2;
        let @a = array::<fn() -> i64>();
        push(&mut a, || with (r = &mut x) { *r });
        push(&mut a, || with (r = &mut y) { *r });
        let f = remove(&mut a, 0);";
    accepts_and_runs(
        "removed_capture.lang",
        &format!(
            "{setup} out::write_i64(f()); drop f; out::write_i64(x);
                  let g = remove(&mut a, 0); out::write_i64(g()); drop g; out::write_i64(y); }}"
        ),
    );
    accepts_and_runs(
        "clear_and_push_capture.lang",
        &format!(
            "{setup} drop f; clear(&mut a); out::write_i64(y);
                  push(&mut a, || with (r = &mut x) {{ *r }}); let g = remove(&mut a, 0);
                  out::write_i64(g()); drop g; out::write_i64(x); }}"
        ),
    );
    accepts_and_runs(
        "shifted_capture.lang",
        &format!("{setup} drop f; out::write_i64(x); out::write_i64(a[0]()); }}"),
    );
    rejects(
        "live_removed_capture.lang",
        &format!("{setup} out::write_i64(x); drop f; }}"),
    );
    rejects(
        "surviving_capture.lang",
        &format!("{setup} drop f; out::write_i64(y); }}"),
    );
}

#[test]
fn rebinding_a_reference_terminates_and_is_accepted() {
    accepts_and_runs(
        "rebind_reference.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let @y: i64 = 2;\n\
             let @r = &mut x;\n\
             r = &mut y;\n\
             out::write_i64(*r);\n\
         }\n",
    );
}

#[test]
fn matrix_append_requires_a_source_instance_witness() {
    rejects(
        "append_same_origin.lang",
        "fn make(value: i64) -> Matrix<i64> { matrix_from_values(1, 1, [value]) }\n\
         fn main() -> void {\n\
             let @left = make(1);\n\
             let @right = make(2);\n\
             let @a: RowView<i64> = matrix_rows(&mut left);\n\
             let b: RowView<i64> = matrix_rows(&mut right);\n\
             append_rows(&mut a, move b);\n\
             drop a;\n\
         }\n",
    );
}

#[test]
fn take_row_bound_and_appended_carries_selected_role() {
    for (name, binding) in [
        (
            "take_bound_match.lang",
            "let selected = take_row(&mut rest);",
        ),
        (
            "take_bound_mut_match.lang",
            "let @selected = take_row(&mut rest);",
        ),
    ] {
        let source = format!(
            "fn main() -> void {{\n\
                 let @m: Matrix<i64> = matrix_from_values(4, 2, [1, 2, 3, 4, 5, 6, 7, 8]);\n\
                 let @v = matrix_rows(&mut m);\n\
                 let (@left, @rest) = split_rows(move v, 2);\n\
                 {binding}\n\
                 match (move selected) {{\n\
                     Option::Some(row) => {{ append_rows(&mut left, move row); }},\n\
                     Option::None => {{}},\n\
                 }}\n\
                 let @whole = recombine_rows(move left, move rest);\n\
                 drop whole;\n\
                 drop m;\n\
             }}\n"
        );
        accepts_and_runs(name, &source);
    }
}

#[test]
fn try_row_layout_carries_coverage_to_siblings_and_result() {
    for (name, source) in [
        (
            "empty_stride_a.lang",
            "fn main() -> void {\n\
                 let @m: Matrix<i64> = matrix_from_values(2, 1, [4, 5]);\n\
                 let v = matrix_rows(&mut m);\n\
                 let (empty, all) = split_rows(move v, 0);\n\
                 let @compact_all = match (try_row_layout(move all, RowLayout { first: 0, count: 2, step: 1 })) {\n\
                     Result::Ok(c) => move c,\n\
                     Result::Err((o, e)) => { drop e; move o },\n\
                 };\n\
                 let @whole = recombine_rows(move empty, move compact_all);\n\
                 drop whole;\n\
                 drop m;\n\
             }\n",
        ),
        (
            "empty_stride_helper.lang",
            "fn prefer<T>(view: RowView<T>, layout: RowLayout) -> RowView<T> {\n\
                 match (try_row_layout(move view, layout)) {\n\
                     Result::Ok(c) => move c,\n\
                     Result::Err((o, e)) => { drop e; move o },\n\
                 }\n\
             }\n\
             fn main() -> void {\n\
                 let @m: Matrix<i64> = matrix_from_values(2, 1, [4, 5]);\n\
                 let v = matrix_rows(&mut m);\n\
                 let (empty, all) = split_rows(move v, 0);\n\
                 let @compact_empty = prefer(move empty, RowLayout { first: 0, count: 0, step: 1 });\n\
                 let @whole = recombine_rows(move compact_empty, move all);\n\
                 drop whole;\n\
                 drop m;\n\
             }\n",
        ),
        (
            "stride_then_recombine_helper.lang",
            "fn prefer<T>(view: RowView<T>, layout: RowLayout) -> RowView<T> {\n\
                 match (try_row_layout(move view, layout)) {\n\
                     Result::Ok(c) => move c,\n\
                     Result::Err((o, e)) => { drop e; move o },\n\
                 }\n\
             }\n\
             fn main() -> void {\n\
                 let @m: Matrix<i64> = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
                 let v = matrix_rows(&mut m);\n\
                 let (a, b) = split_rows(move v, 3);\n\
                 let @ca = prefer(move a, RowLayout { first: 0, count: 3, step: 1 });\n\
                 let @whole = recombine_rows(move ca, move b);\n\
                 drop whole;\n\
                 drop m;\n\
             }\n",
        ),
    ] {
        accepts_and_runs(name, source);
    }
}

#[test]
fn helper_recombines_complete_split_groups() {
    accepts_and_runs(
        "recombine_complete_helper.lang",
        "fn join_row_parts<T>(a: RowView<T>, b: RowView<T>) -> RowView<T> {\n\
             recombine_rows(move a, move b)\n\
         }\n\
         fn main() -> void {\n\
             let @m: Matrix<i64> = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
             let v = matrix_rows(&mut m);\n\
             let (a, b) = split_rows(move v, 2);\n\
             let @whole = join_row_parts(move a, move b);\n\
             drop whole;\n\
         }\n",
    );
    rejects(
        "recombine_incomplete_helper.lang",
        "fn join_row_parts<T>(a: RowView<T>, b: RowView<T>) -> RowView<T> {\n\
             recombine_rows(move a, move b)\n\
         }\n\
         fn main() -> void {\n\
             let @m: Matrix<i64> = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
             let v = matrix_rows(&mut m);\n\
             let (a, rest) = split_rows(move v, 2);\n\
             let (b, tail) = split_rows(move rest, 1);\n\
             drop tail;\n\
             let @whole = join_row_parts(move a, move b);\n\
             drop whole;\n\
         }\n",
    );
    rejects(
        "incomplete_recombine.lang",
        "fn main() -> void {\n\
             let @m: Matrix<i64> = matrix_from_values(5, 1, [1, 2, 3, 4, 5]);\n\
             let v = matrix_rows(&mut m);\n\
             let (a, rest) = split_rows(move v, 2);\n\
             let (b, tail) = split_rows(move rest, 1);\n\
             drop tail;\n\
             let @whole = recombine_rows(move a, move b);\n\
             drop whole;\n\
         }\n",
    );
}

#[test]
fn generator_completion_and_boxed_handles() {
    for (name, source) in [
        (
            "unbox_completed_selfborrow.lang",
            "gen scratch_mut() -> &mut i64 {\n\
                 let @scratch: [i64; 1] = [0];\n\
                 let saved = &mut scratch;\n\
                 yield &mut (*saved)[0];\n\
                 drop saved;\n\
             }\n\
             fn main() -> void {\n\
                 let @source = boxed(scratch_mut());\n\
                 match (next(&mut *source)) { Option::Some(item) => { *item = 1; }, Option::None => {} }\n\
                 match (next(&mut *source)) { Option::Some(item) => { *item = 2; }, Option::None => {} }\n\
                 let @frame = unbox(move source);\n\
                 drop frame;\n\
             }\n",
        ),
        (
            "completion_then_move_selfborrow.lang",
            "gen scratch_mut() -> &mut i64 {\n\
                 let @scratch: [i64; 1] = [0];\n\
                 yield &mut scratch[0];\n\
             }\n\
             fn main() -> void {\n\
                 let @g = scratch_mut();\n\
                 let a = next(&mut g);\n\
                 drop a;\n\
                 let b = next(&mut g);\n\
                 match (move b) { Option::Some(v) => { *v = 1; }, Option::None => {} }\n\
                 let @h = move g;\n\
                 drop h;\n\
             }\n",
        ),
        (
            "box_reborrow_local.lang",
            "import /fmt/raw as out;\n\
             fn main() -> void {\n\
                 let @b = boxed(1);\n\
                 let r = &mut *b;\n\
                 *r = 2;\n\
                 drop r;\n\
                 out::write_i64(unbox(move b));\n\
             }\n",
        ),
        (
            "boxed_for_valid.lang",
            "import /fmt/raw as out;\n\
             gen counter(n: i64) -> i64 {\n\
                 let @i: i64 = 0;\n\
                 while (i < n) { yield i; i += 1; }\n\
             }\n\
             fn main() -> void {\n\
                 let @source = boxed(counter(2));\n\
                 let @f = &mut *source;\n\
                 for (v in &mut *f) { out::write_i64(v); }\n\
                 drop f;\n\
                 let @frame = unbox(move source);\n\
                 drop frame;\n\
             }\n",
        ),
        (
            "generic_array_put.lang",
            "import /fmt/raw as out;\n\
             fn put<T>(item: T) -> Array<T> {\n\
                 let @a: Array<T> = array::<T>();\n\
                 push(&mut a, move item);\n\
                 move a\n\
             }\n\
             fn main() -> void {\n\
                 let @a = put(7);\n\
                 out::write_i64(a[0]);\n\
                 drop a;\n\
             }\n",
        ),
    ] {
        accepts_and_runs(name, source);
    }

    rejects(
        "unbox_suspended_selfborrow.lang",
        "gen scratch_mut() -> &mut i64 {\n\
             let @scratch: [i64; 1] = [0];\n\
             let saved = &mut scratch;\n\
             yield &mut (*saved)[0];\n\
             drop saved;\n\
         }\n\
         fn main() -> void {\n\
             let @source = boxed(scratch_mut());\n\
             match (next(&mut *source)) { Option::Some(item) => { *item = 1; }, Option::None => {} }\n\
             let @frame = unbox(move source);\n\
             drop frame;\n\
         }\n",
    );
}

#[test]
fn recursively_nested_frames_receive_a_capability_diagnostic() {
    rejects(
        "recursive_gen.lang",
        "import /fmt/raw as out;\n\
         gen down(n: i64) -> i64 {\n\
             if (n > 0) {\n\
                 let @inner = down(n - 1);\n\
                 for (v in &mut inner) { yield v; }\n\
                 drop inner;\n\
             }\n\
             yield n;\n\
         }\n\
         fn main() -> void {\n\
             let @g = down(2);\n\
             for (v in &mut g) { out::write_i64(v); }\n\
             drop g;\n\
         }\n",
    );
}

#[test]
fn partial_field_sibling_subslice_after_move() {
    accepts_and_runs(
        "subslice_after_field_move.lang",
        "import /fmt/raw as out;\n\
         struct P { a: Array<i64>; b: Array<i64>; }\n\
         fn main() -> void {\n\
             let @p = P { a: [1], b: [2, 3] };\n\
             let x = move p.a;\n\
             out::write_i64(len(&p.b[..]) as i64);\n\
             out::write_i64(len(&x[..]) as i64);\n\
         }\n",
    );
}

#[test]
fn call_and_reborrow_residuals() {
    accepts_and_runs(
        "result_match_write_move.lang",
        "enum E { Bad }\n\
         fn get(ok: bool) -> Result<i64, E> { if (ok) { Result::Ok(1) } else { Result::Err(E::Bad) } }\n\
         fn main() -> void {\n\
             let @r = get(true);\n\
             match (&mut r) {\n\
                 Result::Ok(v) => { *v += 1; },\n\
                 Result::Err(e) => { },\n\
             }\n\
             let q = move r;\n\
         }\n",
    );
    accepts_and_runs(
        "reborrow_then_assign.lang",
        "import /fmt/raw as out;\n\
         fn f(@n: i64, r: &mut i64) -> void {\n\
             if (n > 0) { f(n - 1, &mut *r); }\n\
             *r += 1;\n\
         }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             f(3, &mut x);\n\
             out::write_i64(x);\n\
         }\n",
    );
}

#[test]
fn a1_residuals_are_rejected() {
    rejects(
        "yielded_item_survives_resume.lang",
        "gen scratch() -> &mut i64 {\n\
             let @x: i64 = 5;\n\
             yield &mut x;\n\
         }\n\
         fn main() -> void {\n\
             let @g = scratch();\n\
             let @item: &mut i64;\n\
             match (next(&mut g)) { Option::Some(v) => { item = move v; }, Option::None => { return; } }\n\
             match (next(&mut g)) { Option::Some(v) => { *v = 1; }, Option::None => { } }\n\
             *item = 9;\n\
             drop item;\n\
             drop g;\n\
         }\n",
    );
    rejects(
        "read_shifted_vacant_element.lang",
        "import /fmt/raw as out;\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             let v = move a[1];\n\
             let w = remove(&mut a, 0);\n\
             out::write_i64(v + w);\n\
             out::write_i64(a[0]);\n\
         }\n",
    );
}
