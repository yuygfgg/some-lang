//! Regression tests for call boundaries and solver entry assumptions.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, checked as accepts, compile};
use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::check_main;

#[test]
fn scalar_cleanup_preserves_the_full_transfer_of_reborrowed_literal_loans() {
    use some_lang::analysis::{transfer_operation, CheckedStep};
    use some_lang::driver::analyze_main;
    use some_lang::ids::ProgramPoint;
    use some_lang::mir::{CleanupReason, OperationKind};

    for action in ["", "n = 2;", "if (n > 0) { let pair = (n, true); }"] {
        let compiled = compile(
            "drop_with_reborrow.lang",
            &format!(
                r#"
            fn consume(text: &[u8], @n: i64) -> void {{ {action} }}
            fn forward(text: &[u8]) -> void {{ consume(&text[..], 1); }}
            fn main() -> void {{ forward("ab"); }}
            "#
            ),
        );
        let id = program::body_id(&compiled, "consume");
        let body = compiled.bodies.iter().find(|b| b.id == id).unwrap();
        let report = analyze_main(&compiled, &AnalysisLimits::default()).unwrap();
        let shape = &report.bodies_prepared.get(id).unwrap().shape;
        let (_, context) = report
            .analysis
            .contexts
            .iter()
            .find(|(_, data)| data.key().body == id)
            .unwrap();

        // The reborrow outlives a return, a replacement or a scope exit.
        let point = *context
            .nodes
            .keys()
            .find(|&&p| {
                matches!(
                    body.operation_at(p).map(|op| &op.kind),
                    Some(
                        OperationKind::Drop {
                            reason: CleanupReason::Return,
                            ..
                        } | OperationKind::Store { .. }
                            | OperationKind::Cleanup { .. }
                    )
                )
            })
            .unwrap();
        let CheckedStep::Continue { successor, .. } =
            transfer_operation(shape, body, point, &context.nodes[&point])
        else {
            panic!("expected normal cleanup");
        };
        let next = ProgramPoint::new(point.block, point.operation + 1);
        assert_eq!(context.nodes[&next], successor);
    }
}

#[test]
fn owned_arguments_preserve_active_variant_fields_and_callable_storage() {
    accepts(
        "owned_argument.lang",
        r#"
import /fmt/raw as out;
struct P { f: fn() -> i64; }
fn read(s: (Result<i64, i64>, P)) -> i64 {
    let v = move s.0;
    match (v) { Result::Ok(x) => x + (s.1.f)(), Result::Err(e) => e }
}
fn main() -> void {
    let p = P { f: || 7 };
    out::write_i64(read((Result::Ok(5), p)));
    out::write_i64(read((Result::Err(3), p)));
}
"#,
    );
}

#[test]
fn recursion_keeps_the_original_grant_and_suspends_local_reborrow_holders() {
    accepts(
        "recursive_local.lang",
        r#"
import /fmt/raw as out;
fn rec(n: i64, r: &mut i64) -> void {
    if (n > 0) {
        let q = &mut *r;
        rec(n - 1, &mut *q);
        *q = n;
    }
}
fn main() -> void { let @x = 0; rec(3, &mut x); out::write_i64(x); }
"#,
    );
}

#[test]
fn returned_references_keep_separate_targets() {
    let pair = r#"
fn pair(a: &mut i64, b: &mut i64) -> (&mut i64, &mut i64) { (move b, move a) }
fn main() -> void {
    let @x = 1; let @y = 2;
    let (b, a) = pair(&mut x, &mut y);
    *a = 10;
    *b = 20;
    drop a;
    x = 30;
    drop b;
}"#;
    accepts("pair.lang", pair);
    rejects("pair_live_lender.lang", &pair.replace("x = 30;", "y = 30;"));
}

#[test]
fn repeated_accessors_keep_returned_field_borrows_on_their_own_lenders() {
    let source = r#"
import /fmt/raw as out;
struct Owner { value: i64; }
struct View { p: &i64; }
fn view(o: &Owner) -> View { View { p: &(*o).value } }
fn main() -> void {
    let @a = Owner { value: 1 };
    let @b = Owner { value: 2 };
    let x = view(&a);
    let y = view(&b);
    drop y;
    b.value = 3;
    out::write_i64(*x.p);
}"#;
    let nested = source.replace(
        "fn view(o: &Owner) -> View { View { p: &(*o).value } }",
        "fn wrap(p: &i64) -> View { View { p: p } }
         fn view(o: &Owner) -> View { wrap(&(*o).value) }",
    );
    for case in [source, &nested] {
        assert_eq!(program::run("return_fields.lang", case), b"1");
        rejects(
            "first_lender.lang",
            &case.replace("b.value = 3;", "a.value = 3;"),
        );
        rejects(
            "second_lender.lang",
            &case.replace("drop y;", "drop x;").replace("*x.p", "*y.p"),
        );
    }
}

#[test]
fn a_helper_can_append_another_variant_with_a_borrowed_payload() {
    let source = r#"
import /fmt/raw as out;
enum Part { Text(&[u8]), Name(&[u8]) }
struct Query { parts: Array<Part>; }
fn extend(query: &mut Query, items: Array<Part>) -> void {
    for (item in move items) { push(&mut (*query).parts, item); }
}
fn emit(bytes: &[u8]) -> void {
    for (b in bytes) { out::write_i64(*b as i64); }
}
fn main() -> void {
    let @query = Query { parts: array::<Part>() };
    push(&mut query.parts, Part::Text("a"));
    extend(&mut query, [Part::Name("b")]);
    for (part in move query.parts) {
        match (part) {
            Part::Text(bytes) => emit(bytes),
            Part::Name(bytes) => emit(bytes),
        }
    }
}"#;
    assert_eq!(program::run("extended_variants.lang", source), b"9798");
}

#[test]
fn an_append_helper_publishes_callback_targets_and_captures() {
    let source = r#"
import /fmt/raw as out;
struct Job { run: fn() -> i64; }
fn append(jobs: &mut Array<Job>, n: &i64) -> void {
    push(jobs, Job { run: || 20 });
    push(jobs, Job { run: || with (value = n) *value });
}
fn main() -> void {
    let @jobs = array::<Job>();
    let @n = 22;
    append(&mut jobs, &n);
    let @total = 0;
    for (@job in move jobs) { total += job.run(); }
    out::write_i64(total);
}"#;
    assert_eq!(program::run("append_jobs.lang", source), b"42");
    rejects(
        "borrowed_job.lang",
        &source.replace("let @total", "n = 1; let @total"),
    );
    let plain = source.replace("|| with (value = n) *value", "|| 22");
    assert_eq!(program::run("append_without_capture.lang", &plain), b"42");

    let nested = r#"
import /fmt/raw as out;
struct Job { run: fn() -> i64; }
struct Queue { items: Array<Job>; }
fn append(q: &mut Queue, n: i64) -> void {
    push(&mut (*q).items, Job { run: || with (value = n) value });
}
fn main() -> void {
    let @q = Queue { items: [Job { run: || 20 }] };
    append(&mut q, 22);
    let @total = 0;
    for (@job in move q.items) { total += job.run(); }
    out::write_i64(total);
}"#;
    assert_eq!(program::run("append_to_record_field.lang", nested), b"42");
}

#[test]
fn generic_value_transfers_preserve_callable_layouts() {
    accepts(
        "forward_callables.lang",
        r#"
import /fmt/raw as out;
struct P { f: fn() -> i64; }
fn id<T>(x: T) -> T { move x }
fn main() -> void {
    let n = 5;
    let f = id(|| n + 1);
    out::write_i64(f());
    let p = id(P { f: || n + 2 });
    out::write_i64((p.f)());
    let @a: Array<fn() -> i64> = [|| 1, || 2];
    let b = id(move a);
    out::write_i64(b[0]());
}
"#,
    );
}

#[test]
fn nested_generic_calls_keep_capture_loans_until_the_result_is_dropped() {
    let source = r#"
import /fmt/raw as out;
struct P { f: fn() -> i64; }
fn id<T>(x: T) -> T { move x }
fn forward<T>(x: T) -> T { id(move x) }
fn main() -> void {
    let @n = 1;
    let p = forward(P { f: || with (r = &n) { *r } });
    out::write_i64((p.f)());
    drop p;
    n = 2;
}"#;
    accepts("nested_forward.lang", source);
    rejects(
        "nested_forward_lender.lang",
        &source.replace("drop p;", "n = 3; drop p;"),
    );
}

#[test]
fn concrete_generic_layout_exceeding_the_preparation_budget_is_incomplete() {
    let source =
        "fn prepare<T>() -> void { let @x: T; } fn main() -> void { prepare::<[u8; 4097]>(); }";
    let program = compile("oversized_generic_layout.lang", source);
    let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert_eq!(
        errors[0].code,
        DiagnosticCode::ResourceLimit(some_lang::diagnostic::ResourceLimitCode::Preparation)
    );
}

#[test]
fn consumed_capture_diagnostic_names_the_call_and_the_capture_use() {
    let source = r#"
import /fmt/raw as out;
struct G { n: i64; }
drop(g: &mut G) { out::write_i64((*g).n); }
fn consume(g: G) -> void { drop g; }
fn main() -> void {
    let @f = || with (a = G { n: 1 }) { consume(move a); };
    f();
    f();
}"#;
    let errors = rejects("consumed_capture.lang", source);
    assert_eq!(errors.len(), 1);
    assert_eq!(
        errors[0].primary.start as usize,
        source.rfind("f()").unwrap()
    );
    assert_eq!(errors[0].related.len(), 1);
}

#[test]
fn entry_assumption_survives_a_write_after_the_last_branch_use() {
    let late_write = r#"
fn f(@b: bool) -> void {
    let @x: i64 = 1;
    let y: i64 = move x;
    if (b) { x = 2; }
    b = false;
    let z: i64 = x;
}
fn main() -> void { f(true); }
"#;
    accepts("fix2_h1_late_write.lang", late_write);

    let overwrite_first = r#"
fn f(@b: bool) -> void {
    b = false;
    let @x: i64 = 1;
    let y: i64 = move x;
    if (b) { x = 2; }
    let z: i64 = x;
}
fn main() -> void { f(true); }
"#;
    rejects("fix2_h1_assume_overwrite.lang", overwrite_first);

    let nonterminating = r#"
fn f(@b: bool) -> void {
    let @x: i64 = 1;
    let y: i64 = move x;
    b = false;
    while (b) { }
    let z: i64 = x;
}
fn main() -> void { f(true); }
"#;
    rejects("fix2_h1_assume_nontermination.lang", nonterminating);
}

#[test]
fn returned_field_loans_keep_the_caller_lender_suspended() {
    let move_lender = r#"
struct S { a: i64; b: i64; }
fn borrow_a(s: &mut S) -> &mut i64 { &mut (*s).a }
fn main() -> void {
    let @s = S { a: 1, b: 2 };
    let r = borrow_a(&mut s);
    let t = move s;
    drop r;
    drop t;
}
"#;
    rejects("fix2_f7a_returned_field_move_lender.lang", move_lender);

    let read_sibling = r#"
import /fmt/raw as out;
struct S { a: i64; b: i64; }
fn borrow_a(s: &mut S) -> &mut i64 { &mut (*s).a }
fn main() -> void {
    let @s = S { a: 1, b: 2 };
    let r = borrow_a(&mut s);
    out::write_i64(s.b);
    drop r;
}
"#;
    rejects("fix2_f7b_returned_field_read_sibling.lang", read_sibling);

    let ordinary = r#"
import /fmt/raw as out;
struct S { a: i64; b: i64; }
fn borrow_a(s: &mut S) -> &mut i64 { &mut (*s).a }
fn main() -> void {
    let @s = S { a: 1, b: 2 };
    let r = borrow_a(&mut s);
    *r = 5;
    out::write_i64(*r);
    drop r;
    let t = move s;
    drop t;
}
"#;
    accepts("fix2_returned_field_ordinary.lang", ordinary);
}

#[test]
fn shared_parameters_do_not_authorize_writes_or_moves() {
    let write_through_shared = r#"
import /fmt/raw as out;
fn f(r: &i64) -> void { *r = 5; }
fn main() -> void {
    let @x: i64 = 1;
    f(&x);
    out::write_i64(x);
}
"#;
    rejects("fix2_f2_shared_param_write.lang", write_through_shared);

    let move_through_shared = r#"
import /fmt/raw as out;
fn f(r: &i64) -> void { let y = move *r; drop y; }
fn main() -> void {
    let @x: i64 = 1;
    f(&x);
    out::write_i64(x);
}
"#;
    rejects("fix2_shared_param_move.lang", move_through_shared);

    let shared_read = r#"
import /fmt/raw as out;
fn f(r: &i64) -> i64 { *r + 1 }
fn main() -> void {
    let @x: i64 = 1;
    let y = f(&x);
    out::write_i64(y);
}
"#;
    accepts("fix2_shared_param_read.lang", shared_read);

    let exclusive_write = r#"
import /fmt/raw as out;
fn f(r: &mut i64) -> void { *r = 5; }
fn main() -> void {
    let @x: i64 = 1;
    f(&mut x);
    out::write_i64(x);
}
"#;
    accepts("fix2_exclusive_param_write.lang", exclusive_write);
}

#[test]
fn generator_resume_inside_a_block_is_not_a_cleanup_survivor_error() {
    let source = r#"
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 {
    let @i: usize = 0;
    while (i < 3) { yield &mut (*xs)[i]; i += 1; }
}
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @g = each_mut(&mut xs);
    let a = { next(&mut g) };
    drop a;
    drop g;
}
"#;
    accepts("fix2_f14_gen_resume_block.lang", source);
}

#[test]
fn frame_instances_keep_outgoing_loans_and_do_not_conflate() {
    let drop_lender = r#"
gen g(xs: &mut [i64; 2]) -> &mut i64 { yield &mut xs[0]; }
fn main() -> void {
    let @xs: [i64; 2] = [1, 2];
    let @f = g(&mut xs);
    drop xs;
    drop f;
}
"#;
    rejects("fix2_f4_drop_lender_frame.lang", drop_lender);

    let same_body_live_item = r#"
gen each_mut(xs: &mut [i64; 3]) -> &mut i64 {
    let @i: usize = 0;
    while (i < 3) { yield &mut (*xs)[i]; i += 1; }
}
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @ys: [i64; 3] = [4, 5, 6];
    let @g = each_mut(&mut xs);
    let @h = each_mut(&mut ys);
    let a = next(&mut g);
    let b = next(&mut h);
    drop b;
    let d = next(&mut g);
    drop d;
    drop a;
    drop h;
    drop g;
}
"#;
    rejects("fix2_f17_same_body_live_item.lang", same_body_live_item);
}

#[test]
fn subslice_start_offset_holes_cross_call_boundaries() {
    let moved_view_element = r#"
import /fmt/raw as out;
fn f(s: &mut [i64]) -> void { drop s[0]; }
fn main() -> void {
    let @a: Array<i64> = [10,20,30,40];
    f(&mut a[1..3]);
    out::write_i64(a[1]);
    drop a;
}
"#;
    rejects("fix2_subslice_offset_moved.lang", moved_view_element);

    let untouched_prefix = r#"
import /fmt/raw as out;
fn f(s: &mut [i64]) -> void { drop s[0]; }
fn main() -> void {
    let @a: Array<i64> = [10,20,30,40];
    f(&mut a[1..3]);
    out::write_i64(a[0]);
    drop a;
}
"#;
    accepts("fix2_subslice_offset_prefix.lang", untouched_prefix);

    let returned_move = r#"
import /fmt/raw as out;
fn f(s: &mut [i64]) -> i64 { move s[0] }
fn main() -> void {
    let @a: Array<i64> = [10,20,30,40];
    let h = f(&mut a[1..3]);
    out::write_i64(a[1]);
    drop h;
    drop a;
}
"#;
    rejects("fix2_subslice_offset_returned_move.lang", returned_move);
}

#[test]
fn a_dynamic_subslice_start_keeps_the_moved_member_unknown() {
    for consume in [
        "let s = &mut a[start..3]; drop s[0]; drop s;",
        "take(&mut a[start..3]);",
    ] {
        let source = format!(
            "fn take(s: &mut [i64]) -> void {{ drop s[0]; }}
             fn read(start: usize) -> i64 {{
                 let @a: Array<i64> = [10, 20, 30, 40];
                 {consume}
                 let result = a[1];
                 drop a;
                 result
             }}
             fn main() -> void {{ let result = read(1); drop result; }}"
        );
        rejects("dynamic_subslice_start.lang", &source);
    }
}

#[test]
fn reborrowing_a_subslice_preserves_its_origin() {
    for consume in [
        "let t = &mut s[1..2]; drop t[0]; drop t;",
        "take(&mut s[1..2]);",
    ] {
        let program = |index| {
            format!(
                "fn take(s: &mut [i64]) -> void {{ drop s[0]; }}
             fn main() -> void {{
                 let @a: Array<i64> = [10, 20, 30, 40];
                 let s = &mut a[1..4];
                 {consume}
                 drop s;
                 let result = a[{index}];
                 drop result;
                 drop a;
             }}"
            )
        };
        rejects("nested_subslice_moved.lang", &program(2));
        accepts("nested_subslice_prefix.lang", &program(1));
    }
}

#[test]
fn nested_enum_returns_preserve_borrowed_payload_tags() {
    let source = r#"
        struct Setting { enabled: bool; }
        struct Row { value: &Setting; }
        fn find(p: &Setting, n: usize) -> Result<Option<Row>, bool> {
            if (n == 0) { return Result::Ok(Option::None); }
            Result::Ok(Option::Some(Row { value: p }))
        }
        fn read(n: usize) -> Result<bool, bool> {
            let p = Setting { enabled: true };
            match (find(&p, n)?) {
                Option::Some(row) => Result::Ok((*row.value).enabled),
                Option::None => Result::Ok(false),
            }
        }
        fn main() -> void {
            match (read(0)) { Result::Ok(false) => {}, _ => abort(), }
            match (read(1)) { Result::Ok(true) => {}, _ => abort(), }
        }
    "#;
    assert!(program::run("nested_borrow.lang", source).is_empty());
}

#[test]
fn optional_reference_arguments_keep_per_branch_restoration_obligations() {
    let source = r#"
        import /fmt/raw as out;
        fn maybe(n: &i64, b: bool) -> Option<&i64> {
            if (b) { Option::Some(n) } else { Option::None }
        }
        fn show(v: Option<&i64>) -> void {
            match (v) { Option::Some(n) => out::write_i64(*n), Option::None => out::write_bytes("-"), }
        }
        fn main() -> void {
            let n = 7;
            show(maybe(&n, n > 0));
            show(maybe(&n, n < 0));
        }
    "#;
    assert_eq!(program::run("optional_reference.lang", source), b"7-");
    rejects(
        "optional_exclusive_hole.lang",
        r#"
        import /fmt/raw as out;
        fn empty(v: Option<&mut i64>) -> void {
            match (move v) { Option::Some(n) => { drop *n; }, Option::None => {}, }
        }
        fn main() -> void {
            let @n = 7;
            let v = if (n > 0) { Option::Some(&mut n) } else { Option::None };
            empty(move v);
            out::write_i64(n);
        }
        "#,
    );
}

#[test]
fn shared_enum_matches_and_copies_keep_unit_variants_across_calls() {
    let source = r#"
        import /fmt/raw as out;
        struct View { value: &Result<Option<&i64>, bool>; }
        fn find(x: &i64) -> Result<Option<&i64>, bool> {
            if (*x < 0) { return Result::Err(false); }
            if (*x == 0) { return Result::Ok(Option::None); }
            Result::Ok(Option::Some(x))
        }
        fn show(v: &View) -> void {
            match ((*v).value) {
                Result::Ok(Option::Some(r)) => out::write_i64(**r),
                Result::Ok(Option::None) => out::write_bytes("-"),
                Result::Err(_) => out::write_bytes("!"),
            }
        }
        fn test(x: i64) -> void {
            let result = find(&x);
            match (&result) {
                Result::Ok(Option::Some(r)) => out::write_i64(**r),
                _ => out::write_bytes("_"),
            }
            let view = View { value: &result };
            show(&view);
            match (*view.value) {
                Result::Ok(Option::Some(r)) => out::write_i64(*r),
                _ => out::write_bytes("_"),
            }
        }
        fn main() -> void { test(0); test(7); test(-1); }
    "#;
    assert_eq!(program::run("borrowed_result.lang", source), b"_-_777_!_");
    rejects(
        "borrowed_result_lender.lang",
        &source.replace("show(&view);", "drop x; show(&view);"),
    );
}

#[test]
fn borrowed_enum_tags_must_follow_the_current_value() {
    let source = r#"
        import /fmt/raw as out;
        enum Choice { Idle, Ready, Read(&i64) }
        struct State { choice: Choice; }
        fn inspect(s: &State) -> void {
            match (s) {
                State { choice: Choice::Read(n) } => out::write_i64(**n),
                State { choice: Choice::Idle } => out::write_bytes("-"),
                State { choice: Choice::Ready } => out::write_bytes("+"),
            }
        }
        fn set(s: &mut State, x: &i64) -> void { (*s).choice = Choice::Read(x); }
        fn reset(s: &mut State) -> void {
            inspect(&*s);
            (*s).choice = Choice::Idle;
        }
        fn main() -> void {
            let @x = 7;
            let @state = State { choice: Choice::Idle };
            reset(&mut state);
            state.choice = Choice::Ready;
            inspect(&state);
            set(&mut state, &x);
            reset(&mut state);
            inspect(&state);
            x = 8;
        }
    "#;
    assert_eq!(program::run("borrowed_choice.lang", source), b"-+7-");
    for action in ["x = 8;", "drop x;"] {
        rejects(
            "borrowed_choice_lender.lang",
            &source.replace(
                "set(&mut state, &x);",
                &format!("set(&mut state, &x); {action}"),
            ),
        );
    }
}

#[test]
fn borrowing_a_tuple_field_preserves_its_payloadless_variant() {
    let source = r#"
        import /fmt/raw as out;
        enum Status { Ready, Busy, Failed(i64) }
        fn inspect(s: &Status) -> void {
            let x = 3;
            let r = &x;
            match (s) { Status::Busy => { drop x; }, _ => {}, }
            out::write_i64(*r);
        }
        fn main() -> void {
            let value = (Status::Ready, 0);
            inspect(&value.0);
        }
    "#;
    assert_eq!(program::run("ready.lang", source), b"3");
    rejects(
        "busy.lang",
        &source.replace("Status::Ready", "Status::Busy"),
    );
}

#[test]
fn container_moves_keep_a_proven_common_variant_without_payload_facts() {
    let source = r#"
        import /fmt/raw as out;
        fn pass<T>(v: T) -> T { move v }
        fn show(v: Option<&[u8]>) -> void {
            match (v) { Option::Some(s) => out::write_bytes(s), Option::None => out::write_bytes("-"), }
        }
        fn main() -> void {
            let items: Array<Option<&[u8]>> = [Option::None, Option::None];
            for (v in pass(move items)) { show(v); }
            let fixed: [Option<&[u8]>; 2] = [Option::None, Option::None];
            show(fixed[1]);
            let item: Box<Option<&[u8]>> = boxed(Option::None);
            show(*item);
            show(unbox(move item));
            let mixed: Array<Option<&[u8]>> = [Option::None, Option::Some("x")];
            for (v in move mixed) { show(v); }
        }
    "#;
    assert_eq!(program::run("uniform_enum.lang", source), b"------x");
}

#[test]
fn an_indexed_field_grant_can_replace_an_owned_record() {
    let source = r#"
import /mem as mem;
struct Editor { pos: usize; value: Array<u8>; }
struct State { editor: Editor; }
struct Row { state: State; }
struct Tree { nodes: Array<Row>; }
fn initial(n: u8) -> State { State { editor: Editor { pos: 1, value: [n] } } }
fn reset(e: &mut Editor) -> void { (*e).pos = 0; }
fn swap(rows: &mut [Row], i: usize) -> State {
    let @state = mem::replace(&mut rows[i].state, initial(8));
    reset(&mut state.editor);
    move state
}
fn select(t: &mut Tree, i: usize) -> State { swap(&mut (*t).nodes[..], i) }
fn main() -> void {
    let @rows = array::<Row>();
    push(&mut rows, Row { state: initial(3) });
    push(&mut rows, Row { state: initial(7) });
    let @tree = Tree { nodes: move rows };
    let s = select(&mut tree, 1);
    if (s.editor.value[0] != 7 || s.editor.pos != 0
        || tree.nodes[0].state.editor.value[0] != 3 || tree.nodes[1].state.editor.value[0] != 8) { abort(); }
}
"#;
    assert_eq!(program::run("member_swap.lang", source), b"");
    let dangling = source
        .replace(
            "let s = select",
            "let old = &tree.nodes[1].state; let s = select",
        )
        .replace("s.editor.pos != 0", "(*old).editor.pos != 1");
    rejects("borrowed_member_swap.lang", &dangling);
}

#[test]
fn borrowed_rows_can_reborrow_an_optional_owned_widget() {
    for (widget, call) in [
        ("Box<i64>", "bump(&mut **widget)"),
        ("Box<dyn bump>", "bump(&mut **widget)"),
    ] {
        let source = format!(
            r#"
interface<T> fn bump(t: &mut T) -> i64;
impl bump(t: &mut i64) {{ *t += 1; *t }}
struct State {{ widget: Option<{widget}>; }}
struct Row {{ state: State; }}
fn row(n: i64) -> Row {{ Row {{ state: State {{ widget: Option::Some(boxed(n)) }} }} }}
fn press(r: &mut Row) -> i64 {{
    match (&mut (*r).state.widget) {{
        Option::Some(widget) => {call},
        Option::None => 0,
    }}
}}
fn main() -> void {{
    let @rows = [row(7), row(9)];
    for (i in 0..len(&rows[..])) {{
        if (press(&mut rows[i]) != 8 + 2 * (i as i64)) {{ abort(); }}
    }}
}}
"#
        );
        assert_eq!(program::run("borrowed_widget.lang", &source), b"");
        let conflict = source.replace(
            "if (press(&mut rows[i])",
            "let held = &rows[i]; let n = press(&mut rows[i]); drop held; if (n",
        );
        rejects("borrowed_widget_conflict.lang", &conflict);
    }
}

#[test]
fn clearing_an_array_does_not_move_an_unrelated_enum_payload() {
    let source = r#"
struct Data { xs: Array<i64>; item: Option<i64>; }
fn modify(d: &mut Data) -> void { clear(&mut (*d).xs); }
fn relay(d: &mut Data) -> void { modify(d); }
fn inspect(d: &Data) -> void { if (len(&(*d).xs[..]) != 0) { abort(); } }
fn run(d: &mut Data) -> void { relay(d); inspect(&*d); }
fn main() -> void {
    let @d = Data { xs: [1], item: Option::None };
    run(&mut d);
}
"#;
    for item in ["Option::None", "Option::Some(7)"] {
        assert_eq!(
            program::run("forward_clear.lang", &source.replace("Option::None", item)),
            b""
        );
    }
    let missing = source.replace(
        "clear(&mut (*d).xs);",
        "clear(&mut (*d).xs); let x = move (*d).xs;",
    );
    rejects("vacant_array.lang", &missing);
}

#[test]
fn generic_replacement_preserves_the_tag_of_an_optional_callback() {
    let source = r#"
import /mem as mem;
struct Job { run: Option<fn() -> i64>; }
fn make(id: &i64) -> Job {
    if (*id == 0) { return Job { run: Option::None }; }
    Job { run: Option::Some(|| with (n = boxed(*id)) { *n += 1; *n }) }
}
fn call(job: &mut Job) -> i64 {
    match (mem::take(&mut (*job).run)) {
        Option::Some(@f) => f(),
        Option::None => 0,
    }
}
fn main() -> void {
    let one = 1;
    let @job = make(&one);
    if (call(&mut job) != 2 || call(&mut job) != 0) { abort(); }
}
"#;
    assert_eq!(program::run("take_callback.lang", source), b"");
    let empty = source
        .replace("let one = 1;", "let one = 0;")
        .replace("!= 2", "!= 0");
    assert_eq!(program::run("take_empty.lang", &empty), b"");
    let twice = source
        .replace("{ *n += 1; *n }", "unbox(move n)")
        .replace("=> f(),", "=> f() + f(),");
    rejects("take_twice.lang", &twice);
}

#[test]
fn calls_on_distinct_read_only_records_share_one_body_analysis() {
    use some_lang::driver::analyze_main;
    let source = r#"
struct Point { x: i64; y: i64; }
struct Item { origin: Point; }
fn read(item: &Item) -> i64 { (*item).origin.x + (*item).origin.y }
fn main() -> void {
    let @first = Item { origin: Point { x: 2, y: 3 } };
    let @second = Item { origin: Point { x: 7, y: 11 } };
    let a = read(&first);
    first.origin.x = 13;
    let b = read(&second);
    second.origin.y = 17;
    if (a != 5 || b != 18 || read(&first) != 16 || read(&second) != 24) { abort(); }
}
"#;
    let compiled = compile("read_only.lang", source);
    let id = program::body_id(&compiled, "read");
    let report = analyze_main(&compiled, &AnalysisLimits::default()).unwrap();
    let calls = report
        .analysis
        .contexts
        .iter()
        .filter(|(_, data)| data.key().body == id);
    assert_eq!(calls.count(), 1);
    program::run("read_only.lang", source);
}

#[test]
fn each_lender_at_one_call_site_has_its_own_return_edge() {
    use some_lang::driver::analyze_main;
    let source = r#"
struct Point { x: i64; }
fn read(item: &Point) -> i64 { (*item).x }
fn main() -> void {
    let @first = Point { x: 2 };
    let @second = Point { x: 7 };
    for (i in 0..2) {
        let p = if (i == 0) { &first } else { &second };
        let value = read(p);
        if (value != (if (i == 0) { 2 } else { 7 })) { abort(); }
    }
    first.x = 13;
    second.x = 24;
}
"#;
    let compiled = compile("read_alternative.lang", source);
    let id = program::body_id(&compiled, "read");
    let report = analyze_main(&compiled, &AnalysisLimits::default()).unwrap();
    let mut calls = report
        .analysis
        .contexts
        .iter()
        .filter(|(_, data)| data.key().body == id);
    let (_, read) = calls.next().unwrap();
    assert!(calls.next().is_none());
    assert_eq!(read.waiters.len(), 2);
    program::run("read_alternative.lang", source);
}

#[test]
fn a_shared_record_read_keeps_the_callers_other_loans_and_returned_fields() {
    let source = r#"
struct Item { value: i64; }
fn read(item: &Item) -> i64 { (*item).value }
fn borrow(item: &Item) -> &i64 { &(*item).value }
fn main() -> void {
    let @x = Item { value: 1 };
    let @y = Item { value: 2 };
    let first = borrow(&x);
    let second = borrow(&y);
    let _ = read(&x);
    let _ = read(&y);
    CHANGE
    if (*first != 1 || *second != 2) { abort(); }
}
"#;
    program::run("shared_fields.lang", &source.replace("CHANGE", ""));
    for change in ["x.value = 7;", "y.value = 8;"] {
        rejects("live_field.lang", &source.replace("CHANGE", change));
    }
}
