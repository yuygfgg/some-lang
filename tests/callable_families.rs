//! Heterogeneous callable families.
//!
//! These regressions cover implementation-fact transport through aggregates,
//! constant and dynamic element selection, multi-implementation dispatch, and
//! per-element capture consumption.

#[path = "support/program.rs"]
pub mod program;
mod support;

use std::collections::BTreeMap;

use program::checked as checked_source;
use some_lang::analysis::limits::AnalysisLimits;
use some_lang::analysis::prepare::prepare_body_shape_with_constants;
use some_lang::analysis::{
    analyze_program, AnalysisFailure, PreparedBodyShapeTable, ProgramAnalysis, RoleAllocator,
};
use some_lang::ids::{BodyId, CallSiteId};
use some_lang::mir::{
    AggregateKind, ArgumentConvention, BindingMutability, BodyKind, CallArgument, CallTarget,
    LocalRole, Operand, Projection,
};
use some_lang::types::definitions::Definitions;
use some_lang::types::{InternalType, ParameterContract};
use support::mir_builder::{BodyBuilder, ProgramBuilder, TestProgram};

fn analyze(program: TestProgram, entry: BodyId) -> Result<ProgramAnalysis, AnalysisFailure> {
    let definitions = Definitions::new();
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    for body in &program.bodies {
        prepared.insert(
            prepare_body_shape_with_constants(
                body,
                &program.types,
                &definitions,
                Some(&program.constants),
                &mut allocator,
            )
            .expect("prepare callable-family body"),
        );
    }
    let bodies: BTreeMap<BodyId, some_lang::mir::TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let mut types = program.types;
    analyze_program(
        entry,
        &bodies,
        &prepared,
        &mut types,
        &definitions,
        &AnalysisLimits::default(),
    )
}

fn callable_signature(
    builder: &mut ProgramBuilder,
    void_ty: some_lang::ids::TypeId,
) -> some_lang::ids::TypeId {
    let callable = builder
        .types_mut()
        .intern_function_signature(Vec::new(), void_ty);
    builder.types_mut().function(callable)
}

/// Build a zero-argument closure body. `access` selects one capture field,
/// `consume` moves it (otherwise it is copied).
fn closure_body(
    builder: &mut ProgramBuilder,
    environment_ty: some_lang::ids::TypeId,
    i64_ty: some_lang::ids::TypeId,
    access: Option<u32>,
    consume: bool,
) -> BodyId {
    let void_ty = builder.void_type();
    let signature = builder.register_signature(
        vec![ParameterContract {
            passing_type: environment_ty,
            permits_vacancy_on_error: false,
        }],
        void_ty,
        BodyKind::Closure,
    );
    builder.build_body(signature, BodyKind::Closure, |body| {
        let scope = body.root_scope();
        let environment = body.local(
            environment_ty,
            scope,
            LocalRole::Environment,
            BindingMutability::Immutable,
        );
        let return_local = body.return_local(void_ty, scope);
        let temp = body.temporary(i64_ty, scope);
        let temp_place = body.direct_place(temp);
        body.block();
        body.emit_storage_live(environment);
        body.emit_storage_live(return_local);
        body.emit_storage_live(temp);
        if let Some(index) = access {
            let capture = body.place(
                environment,
                vec![Projection::Dereference, Projection::TupleField(index)],
            );
            if consume {
                body.emit_move(capture, temp_place);
            } else {
                body.emit_copy(capture, temp_place);
            }
        }
        body.return_();
    })
}

#[derive(Copy, Clone)]
enum Selection {
    Constant(u64),
    Dynamic,
}

fn emit_callable_call(
    body: &mut BodyBuilder<'_>,
    callable_place: some_lang::ids::PlaceId,
    environment_ty: some_lang::ids::TypeId,
    void_ty: some_lang::ids::TypeId,
    scope: some_lang::ids::ScopeId,
    site: u32,
    continuation: some_lang::ids::BlockId,
) -> some_lang::ids::PlaceId {
    let environment = body.temporary(environment_ty, scope);
    let environment_place = body.direct_place(environment);
    let result = body.temporary(void_ty, scope);
    let result_place = body.direct_place(result);
    body.emit_storage_live(environment);
    body.emit_storage_live(result);
    body.emit_borrow(
        callable_place,
        some_lang::types::RefMode::Exclusive,
        environment_place,
    );
    body.call(
        CallSiteId::from_u32(site),
        CallTarget::Callable(callable_place),
        vec![CallArgument {
            operand: Operand::Local(environment),
            convention: ArgumentConvention::CallableEnvironment,
        }],
        result_place,
        continuation,
    );
    result_place
}

/// An inline array of two heterogeneous closures selected by the given kinds.
fn array_family_program(selections: &[Selection], consume: bool) -> (TestProgram, BodyId) {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let i64_ty = builder.integer_type(some_lang::types::IntType::I64);
    let environment_ty = builder
        .types_mut()
        .internal(InternalType::CallableEnvironment);
    let callable_ty = callable_signature(&mut builder, void_ty);
    let array_ty = builder.inline_array_type(callable_ty, 2);

    let first = closure_body(&mut builder, environment_ty, i64_ty, Some(0), consume);
    let second = closure_body(&mut builder, environment_ty, i64_ty, Some(1), consume);

    let main_signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut main = builder.body_builder(main_signature, BodyKind::Function);
    let main_id = main.body_id();
    let scope = main.root_scope();
    let return_local = main.return_local(void_ty, scope);
    let first_local = main.binding(callable_ty, scope);
    let first_place = main.direct_place(first_local);
    let second_local = main.binding(callable_ty, scope);
    let second_place = main.direct_place(second_local);
    let array_local = main.binding(array_ty, scope);
    let array_place = main.direct_place(array_local);

    let zero = main.int_constant(i64_ty, 1);
    let one = main.int_constant(i64_ty, 2);
    let two = main.int_constant(i64_ty, 3);

    let entry = main.block();
    for local in [return_local, first_local, second_local, array_local] {
        main.emit_storage_live(local);
    }
    main.emit_construct(
        AggregateKind::ClosureEnvironment { body: first },
        vec![Operand::constant(zero)],
        first_place,
    );
    main.emit_construct(
        AggregateKind::ClosureEnvironment { body: second },
        vec![Operand::constant(one), Operand::constant(two)],
        second_place,
    );
    main.emit_construct(
        AggregateKind::InlineArray {
            element: callable_ty,
            length: 2,
        },
        vec![Operand::Local(first_local), Operand::Local(second_local)],
        array_place,
    );

    let mut continuations = Vec::new();
    for _ in selections {
        continuations.push(main.block());
    }
    let final_block = main.block();
    main.set_current(entry);

    for (index, selection) in selections.iter().enumerate() {
        let element = match *selection {
            Selection::Constant(value) => {
                let index_local = main.temporary(i64_ty, scope);
                let index_place = main.direct_place(index_local);
                main.emit_storage_live(index_local);
                let constant = main.int_constant(i64_ty, value.into());
                main.emit_constant(constant, index_place);
                main.place(array_local, vec![Projection::Index(index_local)])
            }
            Selection::Dynamic => {
                let index_local = main.temporary(i64_ty, scope);
                main.emit_storage_live(index_local);
                main.place(array_local, vec![Projection::Index(index_local)])
            }
        };
        let continuation = continuations.get(index + 1).copied().unwrap_or(final_block);
        emit_callable_call(
            &mut main,
            element,
            environment_ty,
            void_ty,
            scope,
            index as u32,
            continuation,
        );
        main.set_current(continuation);
    }
    main.return_();
    let main_body = main.finish();
    builder.add_body(main_body);
    (builder.finish(), main_id)
}

#[test]
fn constant_index_selects_only_the_selected_implementation() {
    let (program, entry) =
        array_family_program(&[Selection::Constant(0), Selection::Constant(1)], false);
    let analysis = analyze(program, entry).expect("heterogeneous constant-index family dispatches");
    assert!(!analysis.bad, "constant-index selections are safe");
    let callable_contexts = analysis
        .contexts
        .iter()
        .filter(|(_, data)| !data.key().implementations.is_empty())
        .count();
    assert_eq!(callable_contexts, 2, "each element dispatches its own body");
}

#[test]
fn dynamic_index_joins_all_family_implementations() {
    let (program, entry) = array_family_program(&[Selection::Dynamic], false);
    let analysis =
        analyze(program, entry).expect("dynamic family selection dispatches alternatives");
    assert!(!analysis.bad);
    let callable_contexts = analysis
        .contexts
        .iter()
        .filter(|(_, data)| !data.key().implementations.is_empty())
        .count();
    assert_eq!(
        callable_contexts, 2,
        "a dynamic selection analyzes every possible member"
    );
}

#[test]
fn dynamic_index_result_is_deterministic() {
    let (first_program, first_entry) =
        array_family_program(&[Selection::Dynamic, Selection::Constant(0)], false);
    let second = array_family_program(&[Selection::Dynamic, Selection::Constant(0)], false);
    let first = analyze(first_program, first_entry).expect("first dynamic analysis");
    let second = analyze(second.0, second.1).expect("second dynamic analysis");
    assert_eq!(first.processed_items, second.processed_items);
    assert_eq!(first.contexts.len(), second.contexts.len());
    assert_eq!(first.bad, second.bad);
    assert_eq!(first.may_abort, second.may_abort);
}

#[test]
fn consumed_capture_does_not_vacate_a_sibling_element() {
    // Element 0 consumes capture field 0; element 1 uses a distinct field 1.
    let (program, entry) =
        array_family_program(&[Selection::Constant(0), Selection::Constant(1)], true);
    let analysis = analyze(program, entry).expect("distinct captures transport independently");
    assert!(
        !analysis.bad,
        "consuming one element capture must not reject a sibling element"
    );
}

#[test]
fn consumed_capture_rejects_a_second_call_to_the_same_element() {
    let (program, entry) =
        array_family_program(&[Selection::Constant(0), Selection::Constant(0)], true);
    let analysis = analyze(program, entry).expect("analysis completes with a Bad caller");
    assert!(
        analysis.bad,
        "the second call through element 0 must be rejected"
    );
}

#[test]
fn record_field_callable_survives_record_moves() {
    let source = "struct Wrap {\n\
                      f: fn(i64) -> i64;\n\
                  }\n\
                  fn take(@w: Wrap) -> i64 { w.f(3) }\n\
                  fn main() -> void {\n\
                      let a: i64 = 1;\n\
                      let f: fn(i64) -> i64 = |x: i64| x + a;\n\
                      let w: Wrap = Wrap { f: move f };\n\
                      let v: Wrap = move w;\n\
                      let x: i64 = v.f(2);\n\
                      let y: i64 = take(move v);\n\
                  }\n";
    checked_source("callable_family_record.lang", source);
}

#[test]
fn callable_parameter_uses_separate_contexts_per_implementation() {
    let source = "fn apply(@f: fn(i64) -> i64, x: i64) -> i64 { f(x) }\n\
                  fn main() -> void {\n\
                      let a: i64 = 1;\n\
                      let f: fn(i64) -> i64 = |x: i64| x + a;\n\
                      let first: i64 = apply(move f, 3);\n\
                      let b: i64 = 2;\n\
                      let g: fn(i64) -> i64 = |x: i64| x + b;\n\
                      let second: i64 = apply(move g, 4);\n\
                  }\n";
    let checked = checked_source("callable_family_parameter.lang", source);
    let callable_contexts = checked
        .report
        .analysis
        .contexts
        .iter()
        .filter(|(_, data)| !data.key().implementations.is_empty())
        .count();
    assert_eq!(
        callable_contexts, 2,
        "different callable implementations use distinct context keys"
    );
}

#[test]
fn unknown_callable_is_structured_unsupported_not_bad() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let environment_ty = builder
        .types_mut()
        .internal(InternalType::CallableEnvironment);
    let callable_ty = callable_signature(&mut builder, void_ty);
    let signature = builder.register_signature(
        vec![ParameterContract {
            passing_type: callable_ty,
            permits_vacancy_on_error: false,
        }],
        void_ty,
        BodyKind::Function,
    );
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let main_id = body.body_id();
    let scope = body.root_scope();
    let parameter = body.local(
        callable_ty,
        scope,
        LocalRole::Parameter,
        BindingMutability::Mutable,
    );
    let parameter_place = body.direct_place(parameter);
    let return_local = body.return_local(void_ty, scope);
    let environment = body.temporary(environment_ty, scope);
    let environment_place = body.direct_place(environment);
    let result = body.temporary(void_ty, scope);
    let result_place = body.direct_place(result);
    let entry = body.block();
    let continuation = body.block();
    body.set_current(entry);
    for local in [parameter, return_local, environment, result] {
        body.emit_storage_live(local);
    }
    body.emit_borrow(
        parameter_place,
        some_lang::types::RefMode::Exclusive,
        environment_place,
    );
    body.call(
        CallSiteId::from_u32(0),
        CallTarget::Callable(parameter_place),
        vec![CallArgument {
            operand: Operand::Local(environment),
            convention: ArgumentConvention::CallableEnvironment,
        }],
        result_place,
        continuation,
    );
    body.set_current(continuation);
    body.return_();
    let main_body = body.finish();
    builder.add_body(main_body);

    let failure = analyze(builder.finish(), main_id)
        .expect_err("a callable value with no implementation is genuinely unknown");
    assert!(
        matches!(failure, AnalysisFailure::Unsupported(_)),
        "{failure:?}"
    );
}

#[test]
fn an_empty_predecessor_preserves_the_captures_of_appended_functions() {
    let source = r#"
fn once(n: i64) -> fn() -> i64 {
    || with (value = boxed(n)) unbox(move value)
}
fn run(n: usize) -> i64 {
    let @items = array::<fn() -> i64>();
    for (i in 0..n) { push(&mut items, once(1)); }
    let @total: i64 = 0;
    for (@item in move items) { total += item(); }
    total
}
fn main() -> void { if (run(0) != 0 || run(4) != 4) { abort(); } }
"#;
    program::run("appended_functions.lang", source);
    program::capability_rejection(
        "consumed_twice.lang",
        &source.replace("item();", "item() + item();"),
    );
    program::capability_rejection(
        "consumed_before_push.lang",
        &source.replace(
            "push(&mut items, once(1));",
            "let @f = once(1); let _ = f(); push(&mut items, move f);",
        ),
    );
}

#[test]
fn a_dynamic_write_keeps_the_callback_on_its_table() {
    let source = r#"
struct Row { actions: Array<fn() -> i64>; }
fn empty() -> Row { Row { actions: [] } }
fn index() -> usize { 0 }
fn once() -> fn() -> i64 { || with (n = boxed(7)) unbox(move n) }
fn add(table: &mut Array<fn() -> i64>) -> void { push(table, once()); }
fn actions() -> Array<fn() -> i64> { [once()] }
fn invoke(rows: Array<Row>) -> i64 {
    let @sum = 0;
    for (row in move rows) {
        for (@f in move row.actions) { sum += f(); }
    }
    sum
}
fn main() -> void {
    let @rows = [empty(), empty()];
    EDIT
    if (invoke(move rows) != 7) { abort(); }
}
"#;
    for edit in [
        "push(&mut rows[index()].actions, once());",
        "add(&mut rows[index()].actions);",
        "let row = &mut rows[index()]; add(&mut (*row).actions);",
        "rows[index()].actions = actions();",
        "rows[index()] = Row { actions: actions() };",
    ] {
        let case = source.replace("EDIT", edit);
        program::run("write_callback.lang", &case);
        program::capability_rejection(
            "repeat_callback.lang",
            &case.replace("sum += f();", "sum += f(); sum += f();"),
        );
    }
    let loan = source.replace(
        "EDIT",
        "let @n = 7; push(&mut rows[index()].actions, || with(p = &n) *p);",
    );
    program::run("live_callback.lang", &loan);
    program::capability_rejection(
        "invalidate_callback.lang",
        &loan.replace("if (invoke(", "n = 8; if (invoke("),
    );
}

#[test]
fn another_row_cannot_restore_a_consumed_capture() {
    let source = r#"
struct Row { actions: Array<fn() -> i64>; }
fn empty() -> Row { Row { actions: [] } }
fn once() -> fn() -> i64 { || with (n = boxed(7)) unbox(move n) }
fn main() -> void {
    let @rows = [empty(), empty()];
    let @f = once();
    USE
    push(&mut rows[0].actions, move f);
    OTHER
    for (row in move rows) {
        for (@action in move row.actions) { let _ = action(); }
    }
}
"#;
    for other in [
        "",
        "push(&mut rows[1].actions, once());",
        "push(&mut rows[1].actions, || 2);",
    ] {
        let case = source.replace("OTHER", other);
        program::run("fresh_table.lang", &case.replace("USE", ""));
        program::capability_rejection("spent_table.lang", &case.replace("USE", "let _ = f();"));
    }
}

#[test]
fn a_replaced_callback_reaches_both_indexed_and_erased_reads() {
    let source = r#"
struct Row { left: Array<fn() -> i64>; right: Array<fn() -> i64>; }
fn index() -> usize { 0 }
fn assign(p: &mut Array<fn() -> i64>, f: fn() -> i64) -> void { *p = [move f]; }
fn set(p: &mut Array<fn() -> i64>, f: fn() -> i64) -> void { (*p)[0] = move f; }
fn add(p: &mut Array<fn() -> i64>, f: fn() -> i64) -> void { push(p, move f); }
fn main() -> void {
    let @rows = [Row { left: [|| 1], right: [|| 2] }, Row { left: [|| 3], right: [|| 4] }];
    let @f: fn() -> i64 = || with (n = boxed(7)) unbox(move n);
    USE
    EDIT
    let @total = 0;
    for (row in move rows) {
        for (@action in move row.left) { total += action(); }
    }
    if (total != EXPECTED) { abort(); }
}
"#;
    for (edit, expected) in [
        ("rows[index()].left[0] = move f;", "10"),
        ("assign(&mut rows[index()].left, move f);", "10"),
        ("set(&mut rows[index()].left, move f);", "10"),
        ("add(&mut rows[index()].left, move f);", "11"),
    ] {
        let case = source.replace("EDIT", edit).replace("EXPECTED", expected);
        program::run("update_table.lang", &case.replace("USE", ""));
        program::capability_rejection("spent_action.lang", &case.replace("USE", "let _ = f();"));
    }
}

#[test]
fn taking_an_indexed_option_only_dispatches_inhabited_callbacks() {
    let source = r#"
import /mem as mem;
struct Action { run: fn() -> i64; }
struct Panel { slots: Array<Option<Action>>; }
fn fire(p: &mut Panel, i: usize) -> i64 {
    match (mem::take(&mut (*p).slots[i])) {
        Option::None => 0,
        Option::Some(@a) => a.run(),
    }
}
fn main() -> void {
    let @p = Panel { slots: [Option::None, Option::None] };
    if (fire(&mut p, 0) != 0) { abort(); }
    let action = Action { run: || with (n = boxed(9)) unbox(move n) };
    let _ = mem::replace(&mut p.slots[1], Option::Some(move action));
    if (fire(&mut p, 1) != 9 || fire(&mut p, 1) != 0) { abort(); }
}
"#;
    program::run("take_action.lang", source);
    program::capability_rejection(
        "repeat_action.lang",
        &source.replace("=> a.run()", "=> a.run() + a.run()"),
    );
    let fixed = r#"
import /mem as mem;
struct Action { run: fn() -> i64; }
fn index() -> usize { 0 }
fn main() -> void {
    let @actions: Array<Option<Action>> = [Option::None, Option::None];
    match (mem::take(&mut actions[index()])) {
        Option::None => {},
        Option::Some(@a) => { let _ = a.run() + a.run(); },
    }
}
"#;
    program::run("take_empty_action.lang", fixed);
    program::capability_rejection(
        "take_mixed_action.lang",
        &fixed.replacen(
            "Option::None",
            "Option::Some(Action { run: || with (n = boxed(9)) unbox(move n) })",
            1,
        ),
    );
}

#[test]
fn nested_indices_and_reborrows_preserve_the_callback_path() {
    let source = r#"
struct Row { actions: Array<fn() -> i64>; }
struct Page { nested: Row; tables: Array<Row>; }
fn page() -> Page { Page { nested: Row { actions: [] }, tables: [Row { actions: [|| 1] }] } }
fn index() -> usize { 0 }
fn add(p: &mut Array<fn() -> i64>, f: fn() -> i64) -> void { push(p, move f); }
fn main() -> void {
    let @pages = [page(), page()];
    let @f: fn() -> i64 = || with (n = boxed(7)) unbox(move n);
    USE
    EDIT
    let @total = 0;
    for (page in move pages) {
        for (@a in move page.nested.actions) { total += a(); }
        for (row in move page.tables) {
            for (@a in move row.actions) { total += a(); }
        }
    }
    if (total != 9) { abort(); }
}
"#;
    for edit in [
        "let row = &mut pages[index()].nested; push(&mut (*row).actions, move f);",
        "add(&mut pages[index()].tables[index()].actions, move f);",
        "let page = &mut pages[index()]; let row = &mut (*page).tables[index()];
         add(&mut (*row).actions, move f);",
    ] {
        let case = source.replace("EDIT", edit);
        program::run("nested_table.lang", &case.replace("USE", ""));
        program::capability_rejection("spent_nested.lang", &case.replace("USE", "let _ = f();"));
    }
}

#[test]
fn an_indexed_grant_starts_at_the_resolved_array() {
    let source = r#"
struct Row { actions: Array<fn() -> i64>; }
struct Page { rows: Array<Row>; }
fn row() -> Row { Row { actions: [|| 1] } }
fn index() -> usize { 0 }
fn sum(pages: Array<Page>) -> i64 {
    let @total = 0;
    for (page in move pages) {
        for (row in move page.rows) {
            for (@f in move row.actions) { total += f(); }
        }
    }
    total
}
fn main() -> void {
    let @pages = [Page { rows: [ROW] }, Page { rows: [ROW] }];
    let @f: fn() -> i64 = || with (n = boxed(7)) unbox(move n);
    USE
    EDIT
    if (sum(move pages) != 9) { abort(); }
}
"#;
    for (row, edit) in [
        (
            "row()",
            "let r = &mut pages[0].rows[index()]; push(&mut (*r).actions, move f);",
        ),
        (
            "row()",
            "let p = &mut pages[0].rows; push(&mut (*p)[index()].actions, move f);",
        ),
        (
            "Row { actions: [|| 1] }",
            "let r = &mut pages[0].rows[0]; push(&mut (*r).actions, move f);",
        ),
    ] {
        let case = source.replace("ROW", row).replace("EDIT", edit);
        program::run("append_action.lang", &case.replace("USE", ""));
        program::capability_rejection("append_spent.lang", &case.replace("USE", "let _ = f();"));
    }
}

#[test]
fn a_field_grant_keeps_its_path_after_the_parent_reference_ends() {
    let source = r#"
struct Row { actions: Array<fn() -> i64>; }
struct Pair { first: Row; second: Row; }
fn row() -> Row { Row { actions: [|| 1] } }
fn index() -> usize { 0 }
fn add(p: &mut Array<fn() -> i64>, f: fn() -> i64) -> void { push(p, move f); }
fn relay(p: &mut Array<fn() -> i64>) -> &mut Array<fn() -> i64> { move p }
fn run(first: bool) -> void {
    let @pairs = [Pair { first: row(), second: row() }, Pair { first: row(), second: row() }];
    let @f: fn() -> i64 = || with (n = boxed(7)) unbox(move n);
    USE
    let current = if (first) { &mut pairs[index()].first } else { &mut pairs[index()].second };
    let table = &mut (*current).actions;
    EDIT
    let @total = 0;
    for (pair in move pairs) {
        for (@a in move pair.first.actions) { total += a(); }
        for (@a in move pair.second.actions) { total += a(); }
    }
    if (total != 11) { abort(); }
}
fn main() -> void { run(true); run(false); }
"#;
    for edit in [
        "push(move table, move f);",
        "add(move table, move f);",
        "let p = relay(move table); add(move p, move f);",
    ] {
        let case = source.replace("EDIT", edit);
        program::run("held_table.lang", &case.replace("USE", ""));
        program::capability_rejection("held_spent.lang", &case.replace("USE", "let _ = f();"));
        let twice = case.replace("USE", "").replace("a();", "a(); let _ = a();");
        program::capability_rejection("held_twice.lang", &twice);
    }
}

#[test]
fn a_nested_callback_update_accepts_a_fresh_callback_and_rejects_a_spent_one() {
    let source = r#"
struct Row { left: Array<fn() -> i64>; right: Array<fn() -> i64>; }
struct Outer { nested: Row; }
fn outer() -> Outer {
    Outer { nested: Row { left: [|| 1], right: [|| 2] } }
}
fn index() -> usize { 0 }
fn once() -> fn() -> i64 { || with (n = boxed(7)) unbox(move n) }
fn invoke(items: Array<Outer>) -> i64 {
    let @total = 0;
    for (item in move items) {
        for (@action in move item.nested.left) { total += action(); }
    }
    total
}
fn main() -> void {
    let @items = [outer(), outer()];
    let @f: fn() -> i64 = once();
    USE
    let row = &mut items[index()];
    push(&mut (*row).nested.left, move f);
    if (invoke(move items) != 9) { abort(); }
}
"#;
    program::run("nested_append.lang", &source.replace("USE", ""));
    program::capability_rejection("nested_spent.lang", &source.replace("USE", "let _ = f();"));
}

#[test]
fn an_unresolved_inner_index_cannot_hide_a_consumed_callback() {
    let source = r#"
struct Row { actions: Array<fn() -> i64>; }
fn row() -> Row { Row { actions: [|| 1] } }
fn index() -> usize { 0 }
fn add(p: &mut Array<fn() -> i64>, f: fn() -> i64) -> void { push(p, move f); }
fn sum(groups: Array<Array<Row>>) -> i64 {
    let @total = 0;
    for (group in move groups) {
        for (row in move group) {
            for (@f in move row.actions) { total += f(); }
        }
    }
    total
}
fn main() -> void {
    let @groups = [[row()], [row()]];
    let @f: fn() -> i64 = || with (n = boxed(7)) unbox(move n);
    let _ = f();
    let rows = &mut groups[index()];
    let row = &mut (*rows)[index()];
    EDIT
    let _ = sum(move groups);
}
"#;
    for edit in [
        "push(&mut (*row).actions, move f);",
        "let table = &mut (*row).actions; add(move table, move f);",
    ] {
        program::capability_rejection("lost_index.lang", &source.replace("EDIT", edit));
    }
}

#[test]
fn a_box_capture_does_not_inherit_another_callbacks_loan() {
    use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

    let source = r#"
struct Row { emit: fn() -> i64; }
fn main() -> void {
    let @n = 7;
    let @rows = [
        Row { emit: || with (x = boxed(3)) unbox(move x) },
        Row { emit: || with (p = &n) *p },
    ];
    let @sum = 0;
    for (@row in move rows) { sum += row.emit(); }
    n = sum;
    if (n != 10) { abort(); }
}
"#;
    program::run("consumed_rows.lang", source);
    let suffix = source.replace(
        "let @sum = 0;",
        "let @first = remove(&mut rows, 0); let @sum = first.emit(); n = 8;",
    );
    let boxed_reference = r#"
fn main() -> void {
    let @n = 7;
    let @get: fn() -> &i64 = || with (p = boxed(&n)) unbox(move p);
    let result = get();
    n = 8;
    if (*result != 7) { abort(); }
}
"#;
    for invalid in [suffix.as_str(), boxed_reference] {
        let errors = program::capability_rejection("still_borrowed.lang", invalid);
        let write = invalid.find("n = 8;").unwrap();
        assert!(
            errors.iter().any(|d| {
                d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)
                    && d.primary.start as usize == write
            }),
            "{errors:?}"
        );
    }
}

#[test]
fn a_field_reborrow_preserves_array_emptiness_until_a_real_append() {
    let source = r#"
struct Tree { rules: Array<fn() -> i64>; }
fn once() -> fn() -> i64 { || with (n = boxed(3)) unbox(move n) }
fn add(rules: &mut Array<fn() -> i64>, callback: Option<fn() -> i64>) -> void {
    match (move callback) {
        Option::Some(f) => push(rules, move f),
        Option::None => {},
    }
}
fn visit(tree: &mut Tree, callback: Option<fn() -> i64>) -> void {
    add(&mut (*tree).rules, move callback);
    for (i in 0..len(&(*tree).rules[..])) {
        if ((*tree).rules[i]() != 3) { abort(); }
    }
}
fn main() -> void {
    let @tree = Tree { rules: array() };
    visit(&mut tree, Option::None);
    visit(&mut tree, Option::Some(|| 3));
}
"#;
    program::run("optional_rule.lang", source);
    let spent = source.replace(
        "visit(&mut tree, Option::Some(|| 3));",
        "let @f = once(); let _ = f(); visit(&mut tree, Option::Some(move f));",
    );
    program::capability_rejection("spent_rule.lang", &spent);
}

#[test]
fn an_empty_callable_array_has_no_live_capture_beyond_its_layout() {
    use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

    let source = r#"
import /fmt/raw as out;
fn compose(@steps: Array<fn(i64) -> i64>) -> fn(i64) -> i64 {
    if (len(&steps[..]) == 0) { push(&mut steps, |x| x); }
    |n: i64| with (steps = move steps) {
        let @value = n;
        for (i in 0..len(&steps[..])) { value = steps[i](value); }
        value
    }
}
fn main() -> void {
    let @identity = compose([]);
    out::write_i64(identity(42));
    let @offset = 7;
    let @add = compose([|x| with (p = &offset) x + *p]);
    out::write_i64(add(35));
}
"#;
    assert_eq!(program::run("compose.lang", source), b"4242");
    let invalid = source.replace("out::write_i64(add", "offset = 8; out::write_i64(add");
    let errors = program::capability_rejection("compose_borrow.lang", &invalid);
    let write = invalid.find("offset = 8").unwrap();
    assert!(
        errors.iter().any(|d| {
            d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)
                && d.primary.start as usize == write
        }),
        "{errors:?}"
    );
}

#[test]
fn erased_array_dispatch_keeps_the_field_path_and_environment() {
    let source = r#"
import /fmt/raw as out;
struct Commands { read: fn() -> i64; reset: fn() -> i64; add: fn(i64) -> i64; }
struct Row { commands: Commands; }
fn invoke(@rows: Array<Row>) -> void {
    for (i in 0..len(&rows[..])) {
        out::write_i64(rows[i].commands.read());
        out::write_i64(rows[i].commands.read());
        out::write_i64(rows[i].commands.add(1));
    }
}
fn first() -> Row {
    Row { commands: Commands {
        read: || with (n = 0) { n += 1; n },
        reset: || with (v = boxed(10)) unbox(move v),
        add: |n| n + 2,
    } }
}
fn main() -> void {
    let second = Row { commands: Commands {
        read: || with (n = 4) { n += 2; n },
        reset: || with (v = boxed(11)) unbox(move v),
        add: |n| n + 3,
    } };
    invoke([first(), move second]);
}
"#;
    assert_eq!(program::run("nested_handlers.lang", source), b"123684");
}

#[test]
fn boxed_receivers_dispatch_only_their_active_callback_fields() {
    let source = r#"
interface<T> fn read(item: &mut T) -> i64;
struct Cell<P> { props: P; get: Option<fn(&P) -> i64>; }
impl<P> read(item: &mut Cell<P>) {
    let value = match (&mut (*item).get) {
        Option::Some(f) => (*f)(&(*item).props),
        Option::None => 0,
    };
    value
}
fn cell<P>(p: P, f: fn(&P) -> i64) -> Box<dyn read> {
    boxed(Cell { props: move p, get: Option::Some(move f) })
}
fn blank(p: i64) -> Box<dyn read> { boxed(Cell { props: p, get: Option::None }) }
fn invoke(items: &mut [Box<dyn read>], i: usize) -> i64 {
    read(&mut *items[i])
}
fn sum(@items: Array<Box<dyn read>>) -> i64 {
    let @total = 0;
    for (item in &mut items[..]) { total += read(&mut **item); }
    total
}
fn main() -> void {
    let @offset = 2;
    let @items = [cell(3, |n| with (p = &offset) *n + *p), blank(5),
        cell(true, |b| if (*b) { 2 } else { 0 })];
    let @value = 0;
    for (i in 0..len(&items[..])) { value += invoke(&mut items[..], i); }
    if (value != 7 || sum(move items) != 7) { abort(); }
    offset += 1;
}
"#;
    program::run("boxed_callback.lang", source);
    let empty = source
        .replace("get: Option::Some(move f)", "get: Option::None")
        .replace("!= 7", "!= 0");
    program::run("absent_callback.lang", &empty);
    program::capability_rejection(
        "stored_borrow.lang",
        &source.replace("let @value = 0;", "offset += 1; let @value = 0;"),
    );
    let exclusive = source.replace("p = &offset", "p = &mut offset");
    program::run("stored_exclusive.lang", &exclusive);
    program::capability_rejection(
        "borrowed_capture.lang",
        &exclusive.replace("let @value = 0;", "let @value = offset;"),
    );

    // Delegation to the callback does not grant access to a first
    // exclusive borrow of its argument.
    let conflict = source
        .replace(
            "let value = match",
            "let held = &mut (*item).props; let value = match",
        )
        .replace("\n    value\n", "\n    drop held; value\n");
    program::capability_rejection("borrowed_props.lang", &conflict);
    let once = source
        .replace("p = &offset", "p = boxed(2)")
        .replace("*n + *p", "*n + unbox(move p)");
    program::capability_rejection("spent_receiver.lang", &once);
}

#[test]
fn setting_a_plain_option_preserves_the_sibling_callbacks_tag() {
    let source = r#"
struct Item { value: Option<i64>; get: Option<fn() -> i64>; }
fn assign(target: &mut Option<i64>) -> void { *target = Option::Some(3); }
fn invoke(item: &mut Item) -> i64 {
    assign(&mut (*item).value);
    match (&mut (*item).get) {
        Option::Some(f) => (*f)(),
        Option::None => 0,
    }
}
fn sum(@items: Array<Item>) -> i64 {
    let @total = 0;
    for (i in 0..len(&items[..])) { total += invoke(&mut items[i]); }
    total
}
fn main() -> void {
    let item = Item { value: Option::None, get: Option::None };
    if (sum([move item]) != 0) { abort(); }
}
"#;
    program::run("absent_after_write.lang", source);
    let present = source
        .replace("get: Option::None", "get: Option::Some(|| 4)")
        .replace("!= 0", "!= 4");
    program::run("present_after_write.lang", &present);
    let spent = present
        .replace("|| 4", "|| with (n = boxed(2)) unbox(move n)")
        .replace("=> (*f)()", "=> (*f)() + (*f)()");
    program::capability_rejection("spent_after_write.lang", &spent);
}

#[test]
fn dynamic_selection_uses_only_the_requested_field_of_each_element() {
    let source = r#"
import /fmt/raw as out;
struct Row { read: fn() -> i64; other: fn(i64) -> i64; }
fn main() -> void {
    let @rows = [
        Row { read: || 1, other: |n| n+1 },
        Row { read: || 2, other: |n| n+2 },
    ];
    for (i in 0..len(&rows[..])) { out::write_i64(rows[i].read()); }
}
"#;
    assert_eq!(program::run("local_handlers.lang", source), b"12");
}

#[test]
fn borrowed_generic_rows_keep_their_callback_signatures() {
    let source = r#"
import /fmt/raw as out;
struct Row<T> { read: fn() -> T; add: fn(&mut T) -> void; }
fn invoke<T>(rows: &mut [Row<T>], i: usize) -> T {
    let @value = rows[i].read();
    rows[i].add(&mut value);
    move value
}
fn main() -> void {
    let @rows = [
        Row { read: || 2, add: |p| { *p += 1; } },
        Row { read: || 5, add: |p| { *p += 2; } },
    ];
    for (i in 0..len(&rows[..])) {
        out::write_i64(invoke(&mut rows[..], i));
        out::write_i64(invoke(&mut rows[..], i));
    }
}
"#;
    assert_eq!(program::run("generic_callbacks.lang", source), b"3377");
    let consumed = source.replace("|| 2", "|| with (b = boxed(2)) unbox(move b)");
    program::capability_rejection("consumed_generic_callback.lang", &consumed);
}

#[test]
fn element_summaries_follow_push_without_blocking_independent_writes() {
    let source = r#"
import /fmt/raw as out;
struct Row { f: fn() -> i64; count: i64; }
fn invoke(@rows: Array<Row>, i: usize) -> i64 {
    rows[i].count = 32;
    rows[i].count + rows[i].f()
}
fn direct(@fs: Array<fn() -> i64>, i: usize) -> i64 {
    fs[i] = || 5;
    fs[i]()
}
fn main() -> void {
    let @rows = [Row { f: || 1, count: 0 }];
    push(&mut rows, Row { f: || 10, count: 0 });
    out::write_i64(invoke(move rows, 1));
    out::write_i64(direct([|| 1, || 2], 0));
}
"#;
    assert_eq!(program::run("pushed_handlers.lang", source), b"425");
}

#[test]
fn moved_array_preserves_exclusive_captures() {
    let source = r#"
import /fmt/raw as out;
struct Row { read: fn() -> i64; }
fn invoke(@rows: Array<Row>) -> i64 { rows[0].read() }
fn main() -> void {
    let @x = 10;
    let rows = [Row { read: || with (p = &mut x) { *p += 1; *p } }];
    out::write_i64(invoke(move rows));
    out::write_i64(x);
}
"#;
    assert_eq!(program::run("borrowed_handler.lang", source), b"1111");
    let bad = source.replace("out::write_i64(invoke", "x = 2; out::write_i64(invoke");
    program::capability_rejection("borrowed_handler_write.lang", &bad);
}

#[test]
fn extracting_a_record_recovers_the_selected_fields_and_captures() {
    let source = r#"
import /fmt/raw as out;
struct Row { f: fn() -> i64; g: fn(i64) -> i64; }
fn make(n: i64) -> Row {
    Row { f: || with (x = n) { x += 1; x }, g: |k| k + 1 }
}
fn take(@rows: Array<Row>, i: usize) -> i64 {
    let @row = move rows[i];
    row.f() + row.g(0) + row.f()
}
fn main() -> void { out::write_i64(take([make(1), make(19)], 1)); }
"#;
    assert_eq!(program::run("moved_record.lang", source), b"42");
    let moved = source.replace("row.g(0)", "rows[i].g(0)");
    program::capability_rejection("moved_row_alias.lang", &moved);
}

#[test]
fn a_join_of_callback_grants_cannot_overwrite_an_unknown_row() {
    let source = r#"
struct Handler { call: fn() -> i64; }
struct Pair { left: Handler; right: Handler; }
struct Holder { slot: &mut Handler; }
fn once() -> fn() -> i64 { || with (n = boxed(5)) unbox(move n) }
fn pair() -> Pair {
    Pair { left: Handler { call: || 1 }, right: Handler { call: || 2 } }
}
fn install(slot: &mut Handler, f: fn() -> i64) -> void {
    (*slot).call = move f;
}
fn choose() -> usize { 0 }
fn main() -> void {
    let @rows = [pair(), pair()];
    let selected = if (choose() == 0) {
        &mut rows[choose()].left
    } else {
        &mut rows[choose()].right
    };
    let @spent = once();
    let _ = spent();
    install(move selected, move spent);
    let _ = rows[choose()].left.call();
}
"#;
    for write in [
        "install(move selected, move spent);",
        "(*selected).call = move spent;",
        "let h = Holder { slot: move selected }; (*h.slot).call = move spent;",
        "let @refs = [move selected]; let view = &mut refs[..];
         (*view[choose()]).call = move spent; drop refs;",
        "drop (*selected).call;",
    ] {
        let update = source.replace("install(move selected, move spent);", write);
        program::capability_rejection("store_after_join.lang", &update);
    }
}

#[test]
fn a_partial_or_replaced_callback_cannot_reuse_its_previous_state() {
    let template = r#"
import /fmt/raw as out;
struct Row { f: fn() -> i64; }
fn once(n: i64) -> Row {
    let b = boxed(n);
    Row { f: || with (p = move b) unbox(move p) }
}
fn replace(x: &mut Row) -> void { let r = once(3); (*x).f = move r.f; }
fn replace_member(xs: &mut Array<Row>) -> void { let r = once(3); (*xs)[1].f = move r.f; }
fn replace_view(xs: &mut [Row]) -> void { let r = once(3); xs[1].f = move r.f; }
fn replace_array(xs: &mut Array<Row>) -> void { *xs = [once(3), once(4)]; }
fn test(@rows: Array<Row>, i: usize) -> i64 { BODY }
fn main() -> void { out::write_i64(test([once(1), once(2)], 1)); }
"#;
    for body in [
        "rows[i].f() + rows[i].f()",
        "let @row = move rows[i]; row.f() + row.f()",
        "drop rows[i].f; rows[i].f()",
        "let n = rows[i].f(); let p = &rows[i]; n",
        "let n = rows[i].f(); push(&mut rows, once(3)); n + rows[i].f()",
    ] {
        program::capability_rejection("partial_handler.lang", &template.replace("BODY", body));
    }
    let reusable = template.replace("[once(1), once(2)]", "[Row { f: || 7 }, Row { f: || 8 }]");
    for body in [
        "rows[i].f = || with (v = boxed(1)) unbox(move v); rows[i].f() + rows[i].f()",
        "replace(&mut rows[i]); rows[i].f() + rows[i].f()",
        "replace_member(&mut rows); rows[i].f() + rows[i].f()",
        "replace_view(&mut rows[..]); rows[i].f() + rows[i].f()",
        "replace_array(&mut rows); rows[i].f() + rows[i].f()",
    ] {
        program::capability_rejection("replace_handler.lang", &reusable.replace("BODY", body));
    }
}

#[test]
fn ordinary_member_updates_keep_the_other_fields_live() {
    let source = r#"
struct Row { count: i64; emit: fn() -> i64; }
fn increment(count: &mut i64) -> void { *count += 1; }
fn index() -> usize { 0 }
fn main() -> void {
    let @n = 7;
    let @rows = [Row { count: 0, emit: || with (p = &n) *p },
        Row { count: 1, emit: || with (x = boxed(3)) unbox(move x) }];
    for (row in &mut rows[..]) { (*row).count += 1; }
    increment(&mut rows[index()].count);
    WRITE
    let @sum = 0;
    for (@row in move rows) { sum += row.emit() + row.count; }
    if (sum != 14) { abort(); }
}
"#;
    let valid = source.replace("WRITE", "");
    program::run("member_counts.lang", &valid);
    program::capability_rejection("borrowed_count.lang", &source.replace("WRITE", "n = 8;"));
    program::capability_rejection(
        "spent_sibling.lang",
        &valid.replace("row.emit() +", "row.emit() + row.emit() +"),
    );
}

#[test]
fn a_direct_helper_can_update_data_and_call_an_indexed_rows_callbacks() {
    let source = r#"
struct Row { n: i64; actions: Array<fn() -> i64>; }
fn update(row: &mut Row) -> void { (*row).n += (*row).actions[0](); }
fn visit(rows: &mut Array<Row>) -> void {
    LOOP
}
fn main() -> void {
    let @n = 7;
    let @rows = [Row { n: 1, actions: [|| with (p = &n) *p] }, Row { n: 2, actions: [|| 9] }];
    visit(&mut rows);
    WRITE
    if (rows[0].n != 8 || rows[1].n != 11 || rows[0].actions[0]() != 7) { abort(); }
}
"#;
    for body in [
        "for (r in &mut (*rows)[..]) { update(move r); }",
        "for (i in 0..len(&(*rows)[..])) { update(&mut rows[i]); }",
    ] {
        let case = source.replace("LOOP", body);
        let valid = case.replace("WRITE", "");
        program::run("row_helper.lang", &valid);
        program::capability_rejection("row_helper_loan.lang", &case.replace("WRITE", "n = 8;"));
        let once = valid.replace("|| 9", "|| with (x = boxed(9)) unbox(move x)");
        program::capability_rejection(
            "row_helper_twice.lang",
            &once.replace(
                "+= (*row).actions[0]()",
                "+= (*row).actions[0]() + (*row).actions[0]()",
            ),
        );
    }
}

#[test]
fn a_cursor_can_lend_an_owned_queue_next_to_an_erased_callback() {
    let source = r#"
import /collections as c;
struct Event { data: Array<u8>; }
struct Row<T> { disabled: bool; keys: c::Deque<Event>; emit: fn() -> T; }
fn pop<T>(rows: &mut Array<Row<T>>) -> Option<Event> {
    for (row in &mut (*rows)[..]) {
        if (!(*row).disabled && !c::deque_is_empty(&(*row).keys)) {
            return c::deque_pop_front(&mut (*row).keys);
        }
    }
    Option::None
}
fn main() -> void {
    let @n = 7;
    let @rows = [Row { disabled: false, keys: c::deque_from([Event { data: [42] }]),
        emit: || with (p = &n) *p }];
    match (pop(&mut rows)) {
        Option::Some(event) => { if (event.data[0] != 42) { abort(); } },
        Option::None => abort(),
    }
    WRITE
    if (!c::deque_is_empty(&rows[0].keys) || rows[0].emit() != 7) { abort(); }
}
"#;
    program::run("event_queue.lang", &source.replace("WRITE", ""));
    program::capability_rejection("lender.lang", &source.replace("WRITE", "n = 3;"));
}

#[test]
fn a_borrowed_cursor_and_an_index_leave_a_sibling_empty_table_intact() {
    let source = r#"
import /collections as c;
struct Row { count: i64; queue: c::Deque<i64>; actions: Array<fn() -> i64>; }
struct Table { rows: Array<Row>; }
fn apply(actions: &mut [fn() -> i64]) -> i64 {
    if (len(&*actions) == 0) { return 0; }
    actions[0]()
}
fn change(t: &mut Table, i: usize) -> void {
    for (row in &mut (*t).rows[..]) {
        (*row).count += 1;
        let _ = c::deque_pop_front(&mut (*row).queue);
    }
    c::deque_push_back(&mut (*t).rows[i].queue, 2);
    EDIT
}
fn main() -> void {
    let @t = Table { rows: [Row { count: 1, queue: c::deque_from([1]), actions: array() }] };
    change(&mut t, 0);
    let @row = remove(&mut t.rows, 0);
    if (apply(&mut row.actions[..]) != EXPECTED) { abort(); }
}
"#;
    program::run(
        "empty_actions.lang",
        &source.replace("EDIT", "").replace("EXPECTED", "0"),
    );
    let filled = source
        .replace(
            "EDIT",
            "push(&mut (*t).rows[i].actions, || with (p = boxed(7)) unbox(move p));",
        )
        .replace("EXPECTED", "7");
    program::run("filled_actions.lang", &filled);
    program::capability_rejection(
        "spent_action.lang",
        &filled.replace("actions[0]()", "let _ = actions[0](); actions[0]()"),
    );
}

#[test]
fn nested_callback_selection_keeps_the_table_and_capture_path() {
    let source = r#"
struct Row { left: Array<fn() -> i64>; right: Array<fn(i64) -> i64>; }
struct Table { rows: Array<Row>; }
fn visit(t: &mut Table) -> void {}
fn index() -> usize { 0 }
fn first(rows: &mut [Row]) -> i64 {
    for (r in move rows) { return (*r).left[0](); }
    0
}
fn main() -> void {
    let @table = Table { rows: [Row {
        left: [|| with (x = boxed(7)) unbox(move x)], right: [|x| x * 2],
    }] };
    visit(&mut table);
    if (table.rows[index()].right[0](3) != 6) { abort(); }
    if (CALL != 7) { abort(); }
}
"#;
    for call in [
        "table.rows[0].left[index()]()",
        "table.rows[index()].left[0]()",
        "first(&mut table.rows[..])",
    ] {
        program::run("nested_action.lang", &source.replace("CALL", call));
        program::capability_rejection(
            "repeat_action.lang",
            &source.replace("CALL", &format!("{call} + {call}")),
        );
    }
}

#[test]
fn a_cursor_update_preserves_the_join_obligation_on_each_row() {
    let source = r#"
struct Row { count: i64; task: Task<i64>; }
fn main() -> void {
    let @value = 7;
    let @rows = [Row { count: 0, task: spawn(|| with (p = &value) *p) },
        Row { count: 1, task: spawn(|| 5) }];
    for (row in &mut rows[..]) { (*row).count += 1; }
    WRITE
    for (row in move rows) { let _ = join(move row.task); }
}
"#;
    let valid = source.replace("WRITE", "");
    program::run("row_tasks.lang", &valid);
    program::capability_rejection("lender.lang", &source.replace("WRITE", "value = 3;"));
    program::capability_rejection(
        "unjoined.lang",
        &valid.replace("let _ = join(move row.task);", ""),
    );
}

#[test]
fn an_exclusive_iterator_can_call_but_not_replace_member_callbacks() {
    let source = r#"
import /fmt/raw as out;
struct Row { read: fn() -> i64; }
fn visit(rows: &mut [Row]) -> i64 {
    let @sum = 0;
    for (row in move rows) { sum += (*row).read(); }
    sum
}
fn main() -> void {
    let @rows = [Row { read: || with (n = 1) { n += 1; n } }, Row { read: || 7 }];
    out::write_i64(visit(&mut rows[..]));
    out::write_i64(visit(&mut rows[..]));
}
"#;
    assert_eq!(program::run("visit.lang", source), b"910");
    let replace = source.replace("sum +=", "(*row).read = || 0; sum +=");
    program::capability_rejection("replace.lang", &replace);
    let once = source.replace("n = 1) { n += 1; n }", "n = boxed(1)) unbox(move n)");
    program::capability_rejection("once.lang", &once);
}

#[test]
fn a_capture_free_alternative_does_not_vacate_other_callbacks() {
    let source = r#"
import /fmt/raw as out;
struct Item { read: fn() -> i64; }
fn item(enabled: bool) -> Item {
    if (!enabled) { return Item { read: || 0 }; }
    Item { read: || with (n = 1) { n += 1; n } }
}
fn main() -> void {
    for (i in 0..2) {
        let @v = item(i == 1);
        out::write_i64(v.read());
    }
}
"#;
    assert_eq!(program::run("alternative.lang", source), b"02");
    let once = source.replace("n = 1) { n += 1; n }", "n = boxed(1)) unbox(move n)");
    assert_eq!(program::run("alternative_once.lang", &once), b"01");
    let twice = once.replace("out::write_i64", "let _ = v.read(); out::write_i64");
    program::capability_rejection("alternative_twice.lang", &twice);
}

#[test]
fn an_erased_index_keeps_the_containing_array_and_callback_field() {
    let source = r#"
import /fmt/raw as out;
struct Binding { emit: fn() -> i64; }
struct View { bindings: Array<Binding>; }
fn table(rows: Array<View>) -> View {
    let @bindings = array::<Binding>();
    for (row in move rows) {
        for (b in move row.bindings) { push(&mut bindings, move b); }
    }
    View { bindings: move bindings }
}
fn main() -> void {
    let @rows = array::<View>();
    for (i in 0..8) {
        push(&mut rows, View { bindings: [Binding { emit: || with (n = i) n }] });
    }
    let @list = table(move rows);
    out::write_i64(list.bindings[2].emit());
}
"#;
    assert_eq!(program::run("indexed_field.lang", source), b"2");
}

#[test]
fn a_copy_of_a_plain_record_does_not_copy_its_sibling_closure() {
    let source = r#"
struct Paint { radius: f64; }
struct Settings { paint: Paint; }
struct View { config: Settings; emit: fn() -> i64; }
fn configure(v: &mut View) -> &mut Settings { &mut (*v).config }
fn radius(@p: Paint, n: f64) -> Paint { p.radius = n; p }
fn rounded(@v: View) -> View {
    let c = configure(&mut v);
    (*c).paint = radius((*c).paint, 1.0);
    move v
}
fn main() -> void {
    let @v = rounded(View { config: Settings { paint: Paint { radius: 0.0 } },
        emit: || with (data = [4]) data[0] });
    if (v.emit() != 4 || v.config.paint.radius != 1.0) { abort(); }
}
"#;
    assert_eq!(program::run("record_projection.lang", source), b"");
    let invalid = source.replace(
        "let c = configure",
        "let duplicate = v.emit; let c = configure",
    );
    program::capability_rejection("closure_projection.lang", &invalid);
}

#[test]
fn a_selected_closure_recovers_the_signature_of_its_own_captures() {
    let source = r#"
enum Signal { Input(Array<u8>), Scroll(f64) }
struct Binding<M> { emit: fn(usize, Signal) -> Option<M>; }
fn edit<M>(f: fn(Array<u8>) -> M) -> Binding<M> {
    Binding { emit: |i, signal| with (send = move f) {
        match (move signal) {
            Signal::Input(value) => Option::Some(send(move value)),
            _ => Option::None,
        }
    } }
}
fn scroll<M>(f: fn(f64) -> M) -> Binding<M> {
    Binding { emit: |i, signal| with (send = move f) {
        match (move signal) {
            Signal::Scroll(offset) => Option::Some(send(offset)),
            _ => Option::None,
        }
    } }
}
fn dispatch<M>(items: &mut [Binding<M>], index: usize, signal: Signal) -> Option<M> {
    items[index].emit(index, move signal)
}
fn input(x: Array<u8>) -> i64 { len(&x[..]) as i64 }
fn offset(x: f64) -> i64 { x as i64 }
fn main() -> void {
    let @items = [edit(input), scroll(offset)];
    for (i in 0..2) {
        match (dispatch(&mut items[..], 0, Signal::Input([65]))) { Option::Some(1) => {}, _ => abort(), }
        match (dispatch(&mut items[..], 1, Signal::Scroll(5.0))) { Option::Some(5) => {}, _ => abort(), }
    }
}
"#;
    assert_eq!(program::run("mixed_capture_types.lang", source), b"");
}

#[test]
fn a_different_signature_does_not_limit_composition_depth() {
    let source = r#"
fn all(a: fn() -> bool, b: fn() -> bool, c: fn() -> bool, d: fn() -> bool) -> fn() -> bool {
    || with (x = move a, y = move b, z = move c, t = move d) x() && y() && z() && t()
}
fn wrap(f: fn() -> i64) -> fn() -> i64 { || with (next = move f) next() }
fn main() -> void {
    let @flags = all(|| true, || true, || true, || true);
    if (!flags()) { abort(); }
    let @f = wrap(wrap(wrap(|| with (n = 5) n + 2)));
    if (f() != 7 || f() != 7) { abort(); }
}
"#;
    program::run("unrelated_callbacks.lang", source);
}

#[test]
fn an_erased_array_callback_keeps_its_innermost_resources() {
    use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
    let source = r#"
fn combine(a: fn() -> i64, b: fn() -> i64, c: fn() -> i64, d: fn() -> i64) -> fn() -> i64 {
    || with (x = move a, y = move b, z = move c, t = move d) x() + y() + z() + t()
}
struct Row { emit: fn() -> i64; }
fn wrap(row: Row) -> Row { Row { emit: || with (rows = [move row]) rows[0].emit() } }
fn main() -> void {
    WIDE
    SETUP
    let @row = wrap(wrap(Row { emit: CALLBACK }));
    FINISH
}
"#;
    // With no construction of the wide alternative, the callback has
    // enough depth to run the inner task.
    let deep = source
        .replace("WIDE", "")
        .replace("SETUP", "let job = spawn(|| 7);")
        .replace("CALLBACK", "|| with (j = move job) join(move j)")
        .replace("FINISH", "if (row.emit() != 7) { abort(); }");
    program::run("nested_member.lang", &deep);
    // Force a union with four branches. Its last represented slot must
    // retain the obligations of any deeper capture.
    let source = source.replace(
        "WIDE",
        "let wide = combine(|| 1, || 2, || 3, || 4); drop wide;",
    );
    let make = |setup, callback, finish| {
        source
            .replace("SETUP", setup)
            .replace("CALLBACK", callback)
            .replace("FINISH", finish)
    };
    let task = make(
        "let job = spawn(|| 7);",
        "|| with (j = move job) join(move j)",
        "drop row;",
    );
    let borrow = make("let @n = 0;", "|| with (p = &mut n) *p", "n = 7; drop row;");
    for (program, code) in [
        (task, CapabilityCode::UnjoinedTask),
        (borrow, CapabilityCode::ConflictingBorrow),
    ] {
        let errors = program::capability_rejection("captured_member.lang", &program);
        assert!(
            errors
                .iter()
                .any(|e| e.code == DiagnosticCode::Capability(code)),
            "{errors:?}"
        );
    }
    let restored = make("let @n = 0;", "|| with (p = &mut n) *p", "drop row; n = 7;");
    program::run("restored_member.lang", &restored);
}
