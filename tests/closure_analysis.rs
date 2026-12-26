//! Abstract analysis coverage for closures and function values.
//!
//! The runtime already executes closure environments. These tests exercise the
//! finite environment-field capability model: construction, capture movement,
//! callable dispatch, environment persistence across calls, and structured
//! rejection when the callable value or a consumed capture is unavailable.

mod support;

use std::collections::BTreeMap;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::analysis::{
    analyze_program, prepare_body_shape, PreparedBodyShapeTable, RoleAllocator,
};
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{
    check_main, compile_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::ids::{BodyId, CallSiteId};
use some_lang::mir::{
    AggregateKind, ArgumentConvention, BindingMutability, BodyKind, CallArgument, CallTarget,
    LocalRole, Operand,
};
use some_lang::types::definitions::Definitions;
use some_lang::types::{InternalType, ParameterContract};
use support::mir_builder::ProgramBuilder;

fn compile(text: &str) -> CompiledProgram {
    compile_source("regression_closures_analysis.lang", text).unwrap_or_else(|diagnostics| {
        panic!("expected a compiled closure program, got {diagnostics:?}");
    })
}

fn checked(text: &str) -> CheckedProgram {
    let program = compile(text);
    check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected checked closures, got {diagnostics:?}"))
}

fn reject(text: &str) -> Vec<some_lang::diagnostic::Diagnostic> {
    let program = compile(text);
    check_main(program, &AnalysisLimits::default())
        .expect_err("expected the capability analysis to reject the program")
}

fn output_of(text: &str) -> Vec<u8> {
    match execute_checked(
        &checked(text),
        some_lang::runtime::ExecutionLimits::unlimited(),
    ) {
        some_lang::runtime::ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn has_capability(diagnostics: &[Diagnostic], code: CapabilityCode) -> bool {
    diagnostics
        .iter()
        .any(|d| d.code == DiagnosticCode::Capability(code))
}

#[test]
fn returning_a_wrapper_preserves_its_callbacks_captures() {
    let source = r#"
        fn defer(f: fn() -> void) -> fn() -> void {
            || with (g = move f) { g(); }
        }
        fn main() -> void {
            let a: Array<i64> = [3];
            let work = || with (a = move a) { let v = move a; drop v; };
            let @wrapped = defer(move work);
            wrapped();
        }
    "#;
    assert_eq!(output_of(source), b"");
    let nested = source.replace("defer(move work)", "defer(defer(move work))");
    assert_eq!(output_of(&nested), b"");
    assert!(has_capability(
        &reject(&nested.replace("wrapped();", "wrapped(); wrapped();")),
        CapabilityCode::ConsumedCapture
    ));
    let twice = source.replace("wrapped();", "wrapped(); wrapped();");
    assert!(has_capability(
        &reject(&twice),
        CapabilityCode::ConsumedCapture
    ));
}

#[test]
fn forwarded_converters_preserve_ownership_across_repeated_wrappers() {
    let source = r#"
        struct Msg { n: i64; }
        fn lift<A, B>(f: fn(usize) -> A, g: fn(A) -> B) -> fn(usize) -> B {
            |i| with (a = move f, b = move g) b(a(i))
        }
        fn through<X, Y>(f: fn(usize) -> X, g: fn(X) -> Y) -> fn(usize) -> Y {
            lift(move f, move g)
        }
        fn add(x: Msg) -> Msg { Msg { n: x.n + 1 } }
        fn main() -> void {
            let @total = 1;
            let job = spawn(|| 3);
            let @f = through(through(through(through(through(through(
                |i| with (p = &mut total, job = move job) {
                    let step = join(move job);
                    *p += step;
                    Msg { n: *p + i as i64 }
                }, add), add), add), add), add), add);
            if (f(2).n != 12) { abort(); }
        }
    "#;
    assert_eq!(output_of(source), b"");
    for (use_site, code) in [
        ("drop f;", CapabilityCode::UnjoinedTask),
        (
            "total = 5; let _ = f(2);",
            CapabilityCode::ConflictingBorrow,
        ),
        (
            "let _ = f(2); let _ = f(3);",
            CapabilityCode::ConsumedCapture,
        ),
    ] {
        let errors = reject(&source.replace("if (f(2).n != 12) { abort(); }", use_site));
        assert!(has_capability(&errors, code), "{errors:?}");
    }
}

#[test]
fn overlapping_instantiations_keep_both_callable_paths() {
    let source = r#"
        fn lift<A, B>(f: fn(usize) -> A, g: fn(A) -> B) -> fn(usize) -> B {
            |i| with (a = move f, b = move g) b(a(i))
        }
        fn main() -> void {
            let @total = 2;
            let job = spawn(|| 3);
            let @f = lift(|i| i + 1, lift(|j| j + 2, |v| with (p = &mut total, task = move job) {
                let step = join(move task);
                *p += step;
                v as i64 + *p
            }));
            if (f(1) != 9) { abort(); }
        }
    "#;
    assert_eq!(output_of(source), b"");
    let errors = reject(&source.replace("if (f(1) != 9) { abort(); }", "drop f;"));
    assert!(has_capability(&errors, CapabilityCode::UnjoinedTask));
}

#[test]
fn the_last_array_member_keeps_its_leaf_capture() {
    let source = r#"
        struct Action { emit: fn() -> i64; }
        fn wrap(child: Array<Action>) -> Array<Action> {
            [Action { emit: || with (items = move child) items[0].emit() + 1 }]
        }
        fn main() -> void {
            let @items = [Action { emit: || with (n = 7) n }];
            items = CHAIN;
            if (items[0].emit() != 39) { abort(); }
        }
    "#;
    let chain = (0..32).fold("move items".to_owned(), |call, _| format!("wrap({call})"));
    assert_eq!(output_of(&source.replace("CHAIN", &chain)), b"");
}

#[test]
fn yielding_a_callable_preserves_capture_vacancy() {
    let source = r#"
        gen actions() -> fn() -> i64 {
            let @take = || with (item = boxed(42)) unbox(move item);
            yield move take;
        }
        fn main() -> void {
            let @g = actions();
            match (g.next()) {
                Option::Some(@f) => { if (f() != 42) { abort(); } },
                Option::None => abort(),
            }
        }
    "#;
    assert_eq!(output_of(source), b"");
    let consumed = source.replace("yield move take;", "let _ = take(); yield move take;");
    assert!(has_capability(
        &reject(&consumed),
        CapabilityCode::ConsumedCapture
    ));
}

#[test]
fn gathering_leaf_actions_does_not_restore_a_consumed_capture() {
    let source = include_str!("fixtures/generator_callables/tree.lang").replace(
        "yield Tree::Leaf(|| 42);",
        "yield Tree::Leaf(|| with (item = boxed(42)) unbox(move item));",
    );
    assert_eq!(output_of(&source), b"");
    let twice = source.replace("if (fire()", "let _ = fire(); if (fire()");
    assert!(has_capability(
        &reject(&twice),
        CapabilityCode::ConsumedCapture
    ));
}

#[test]
fn a_yielded_closure_keeps_its_frame_borrow_until_its_last_call() {
    let source = r#"
        gen actions() -> fn() -> i64 {
            let value = 42;
            yield || with (p = &value) *p;
        }
        fn main() -> void {
            let @g = actions();
            match (g.next()) {
                Option::Some(f) => { if (f() != 42) { abort(); } },
                Option::None => abort(),
            }
            let _ = g.next();
        }
    "#;
    assert_eq!(output_of(source), b"");
    let conflict = source.replace("if (f()", "let _ = g.next(); if (f()");
    assert!(has_capability(
        &reject(&conflict),
        CapabilityCode::GeneratorBorrow
    ));
}

#[test]
fn returning_a_wrapper_keeps_the_inner_borrow_live() {
    let source = r#"
        import /fmt/raw as out;
        fn defer(f: fn() -> i64) -> fn() -> i64 {
            || with (g = move f) { g() }
        }
        fn main() -> void {
            let @x = 3;
            let work = || with (p = &x) { *p };
            let @wrapped = defer(move work);
            out::write_i64(wrapped());
            drop wrapped;
            x += 1;
        }
    "#;
    assert_eq!(output_of(source), b"3");
    let conflict = source.replace("drop wrapped;", "");
    assert!(has_capability(
        &reject(&conflict),
        CapabilityCode::ConflictingBorrow
    ));
}

#[test]
fn repeated_calls_use_the_same_selected_function() {
    let source = r#"
        import /fmt/raw as out;
        fn keep(p: (&i64, &i64)) -> (&i64, &i64) { p }
        fn flip(p: (&i64, &i64)) -> (&i64, &i64) { (p.1, p.0) }
        fn twice(@f: fn((&i64, &i64)) -> (&i64, &i64), p: (&i64, &i64)) -> (&i64, &i64) {
            let one = f(p);
            f(one)
        }
        fn main() -> void {
            let a = 1;
            let @b = 2;
            let f = if (a < b) { keep } else { flip };
            let r = twice(move f, (&a, &b)).0;
            b += 1;
            out::write_i64(*r);
        }
    "#;
    assert_eq!(output_of(source), b"1");
    assert_eq!(output_of(&source.replace("a < b", "a > b")), b"1");
    let once = source.replace("f(one)", "one");
    assert_eq!(output_of(&once), b"1");
    assert!(has_capability(
        &reject(&once.replace("a < b", "a > b")),
        CapabilityCode::ConflictingBorrow
    ));
    // Replacing f between calls breaks the correlation. flip followed by
    // keep returns a reference to b.
    let replaced = source
        .replace("a < b", "a > b")
        .replace("f(one)", "f = keep; f(one)");
    assert!(has_capability(
        &reject(&replaced),
        CapabilityCode::ConflictingBorrow
    ));
    // Moving one element out of a family selects one body for the lifetime
    // of the new holder, even if the array index is unknown to the checker.
    let indexed = source
        .replace("fn main()", "fn index() -> i64 { 1 } fn main()")
        .replace(
            "let f = if (a < b) { keep } else { flip };",
            "let @fs: Array<fn((&i64, &i64)) -> (&i64, &i64)> = [keep, flip];
             let f = move fs[index()];",
        );
    assert_eq!(output_of(&indexed), b"1");
    assert!(has_capability(
        &reject(&indexed.replace("f(one)", "one")),
        CapabilityCode::ConflictingBorrow
    ));
}

#[test]
fn replacing_a_capture_updates_the_next_invocation() {
    let source = r#"
        import /fmt/raw as out;
        fn second(@f: fn() -> &i64) -> &i64 {
            let first = f();
            drop first;
            f()
        }
        fn main() -> void {
            let @a = 1;
            let @b = 2;
            let work = || with (x = &a, y = &b) { let old = x; x = y; old };
            let r = second(move work);
            a += 1;
            out::write_i64(*r);
        }
    "#;
    assert_eq!(output_of(source), b"2");
    let conflict = source.replace("a += 1", "b += 1");
    assert!(has_capability(
        &reject(&conflict),
        CapabilityCode::ConflictingBorrow
    ));
}

#[test]
fn replacing_a_capture_with_an_argument_transfers_the_borrow() {
    let source = r#"
        fn main() -> void {
            let @a = 1;
            let @b = 2;
            let @f = |x: &i64| with (p = &a) { p = x; };
            f(&b);
            a += 1;
            drop f;
            b += 1;
        }
    "#;
    assert_eq!(output_of(source), b"");
    assert!(has_capability(
        &reject(&source.replace("a += 1", "b += 1")),
        CapabilityCode::ConflictingBorrow
    ));
}

#[test]
fn simple_closure_calls_are_accepted_and_execute() {
    let source = "import /fmt/raw as out;\n\
                  fn main() -> void {\n\
                      let offset: i64 = 10;\n\
                      let f = |v: i64| v + offset;\n\
                      out::write_i64(f(2));\n\
                      out::write_i64(f(3));\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"1213");
}

#[test]
fn mutable_capture_count_increments_across_calls() {
    let source = "import /fmt/raw as out;\n\
                  fn main() -> void {\n\
                      let @next = || with (count = 0) {\n\
                          count += 1;\n\
                          count\n\
                      };\n\
                      out::write_i64(next());\n\
                      out::write_i64(next());\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"12");
}

#[test]
fn consumed_capture_second_call_is_rejected() {
    let source = "fn main() -> void {\n\
                      let h: i64 = 1;\n\
                      let f = || with (h = move h) { move h };\n\
                      let first: i64 = f();\n\
                      let second: i64 = f();\n\
                  }\n";
    let diagnostics = reject(source);
    assert!(
        has_capability(&diagnostics, CapabilityCode::ConsumedCapture),
        "{diagnostics:?}"
    );
}

#[test]
fn moved_callable_use_is_rejected() {
    let source = "fn main() -> void {\n\
                      let offset: i64 = 1;\n\
                      let f = |v: i64| v + offset;\n\
                      let g = move f;\n\
                      let first: i64 = g(1);\n\
                      let second: i64 = f(2);\n\
                  }\n";
    let diagnostics = reject(source);
    assert!(
        has_capability(&diagnostics, CapabilityCode::UseAfterMove),
        "{diagnostics:?}"
    );
}

#[test]
fn closure_passed_to_a_non_generic_function_is_accepted() {
    let source = "import /fmt/raw as out;\n\
                  fn apply(@f: fn(i64) -> i64, x: i64) -> i64 { f(x) }\n\
                  fn main() -> void {\n\
                      let offset: i64 = 5;\n\
                      let f = |v: i64| v + offset;\n\
                      out::write_i64(apply(move f, 7));\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"12");
}

#[test]
fn unused_explicit_capture_is_accepted() {
    let source = "import /fmt/raw as out;\n\
                  fn main() -> void {\n\
                      let n: i64 = 5;\n\
                      let f = || with (unused = n) { 1 };\n\
                      out::write_i64(f());\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"1");
}

#[test]
fn environment_fields_are_independent() {
    let source = "import /fmt/raw as out;\n\
                  fn main() -> void {\n\
                      let left: i64 = 3;\n\
                      let right: i64 = 4;\n\
                      let f = || with (left = move left, right = right) {\n\
                          let taken: i64 = move left;\n\
                          right + taken\n\
                      };\n\
                      out::write_i64(f());\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"7");
}

#[test]
fn capture_loans_are_tracked_across_calls() {
    let source = "import /fmt/raw as out;\n\
                  fn main() -> void {\n\
                      let f = || with (v = 5) {\n\
                          let r = &v;\n\
                          *r\n\
                      };\n\
                      out::write_i64(f());\n\
                      out::write_i64(f());\n\
                  }\n";
    checked(source);
    assert_eq!(output_of(source), b"55");
}

#[test]
fn generic_closure_dispatch_uses_construction_type_arguments() {
    let source = "fn identity<T>(@x: T) -> T {\n\
                      let f = |v: T| move v;\n\
                      f(move x)\n\
                  }\n\
                  fn main() -> void {\n\
                      let y: i64 = identity(3);\n\
                  }\n";
    checked(source);
}

#[test]
fn closure_contexts_are_deterministic() {
    let source = "fn main() -> void {\n\
                      let offset: i64 = 1;\n\
                      let f = |v: i64| v + offset;\n\
                      let a: i64 = f(1);\n\
                      let b: i64 = f(2);\n\
                  }\n";
    let first = checked(source);
    let second = checked(source);
    assert_eq!(
        first.report.analysis.processed_items,
        second.report.analysis.processed_items
    );
    assert_eq!(
        first.report.analysis.contexts.len(),
        second.report.analysis.contexts.len()
    );
    assert_eq!(first.report.analysis.bad, second.report.analysis.bad);
    assert_eq!(
        first.report.analysis.may_abort,
        second.report.analysis.may_abort
    );
}

#[test]
fn branch_selected_callable_implementations_dispatch_each_alternative() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let bool_ty = builder.bool_type();
    let environment_ty = builder
        .types_mut()
        .internal(InternalType::CallableEnvironment);
    let callable = builder
        .types_mut()
        .intern_function_signature(Vec::new(), void_ty);
    let function_ty = builder.types_mut().function(callable);

    let mut closure_bodies = Vec::new();
    for _ in 0..2 {
        let signature = builder.register_signature(
            vec![ParameterContract {
                passing_type: environment_ty,
                permits_vacancy_on_error: false,
            }],
            void_ty,
            BodyKind::Closure,
        );
        let body = {
            let mut closure = builder.body_builder(signature, BodyKind::Closure);
            let body_id = closure.body_id();
            let scope = closure.root_scope();
            let environment = closure.local(
                environment_ty,
                scope,
                LocalRole::Environment,
                BindingMutability::Immutable,
            );
            let return_local = closure.return_local(void_ty, scope);
            closure.block();
            closure.emit_storage_live(environment);
            closure.emit_storage_live(return_local);
            closure.return_();
            closure_bodies.push(body_id);
            closure.finish()
        };
        builder.add_body(body);
    }

    let main_signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut main = builder.body_builder(main_signature, BodyKind::Function);
    let main_id = main.body_id();
    let scope = main.root_scope();
    let return_local = main.return_local(void_ty, scope);
    let callable_local = main.binding(function_ty, scope);
    let callable_place = main.direct_place(callable_local);
    let condition_local = main.binding(bool_ty, scope);
    let condition_place = main.direct_place(condition_local);
    let environment_local = main.temporary(environment_ty, scope);
    let environment_place = main.direct_place(environment_local);
    let result_local = main.temporary(void_ty, scope);
    let result_place = main.direct_place(result_local);

    let entry = main.block();
    let then_block = main.block();
    let else_block = main.block();
    let join_block = main.block();
    let continuation = main.block();
    main.set_current(entry);
    for local in [
        return_local,
        callable_local,
        condition_local,
        environment_local,
        result_local,
    ] {
        main.emit_storage_live(local);
    }
    let truth = main.bool_constant(true);
    main.emit_constant(truth, condition_place);
    main.branch(Operand::Local(condition_local), then_block, else_block);

    main.set_current(then_block);
    main.emit_construct(
        AggregateKind::ClosureEnvironment {
            body: closure_bodies[0],
        },
        Vec::new(),
        callable_place,
    );
    main.goto(join_block);

    main.set_current(else_block);
    main.emit_construct(
        AggregateKind::ClosureEnvironment {
            body: closure_bodies[1],
        },
        Vec::new(),
        callable_place,
    );
    main.goto(join_block);

    main.set_current(join_block);
    main.emit_borrow(
        callable_place,
        some_lang::types::RefMode::Exclusive,
        environment_place,
    );
    main.call(
        CallSiteId::from_u32(0),
        CallTarget::Callable(callable_place),
        vec![CallArgument {
            operand: Operand::Local(environment_local),
            convention: ArgumentConvention::CallableEnvironment,
        }],
        result_place,
        continuation,
    );

    main.set_current(continuation);
    main.return_();
    let main_body = main.finish();
    builder.add_body(main_body);

    let program = builder.finish();
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    for body in &program.bodies {
        prepared.insert(
            prepare_body_shape(body, &program.types, &Definitions::new(), &mut allocator)
                .expect("prepare closure analysis body"),
        );
    }
    let bodies: BTreeMap<BodyId, some_lang::mir::TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let mut types = program.types;
    let analysis = analyze_program(
        main_id,
        &bodies,
        &prepared,
        &mut types,
        &Definitions::new(),
        &AnalysisLimits::default(),
    )
    .expect("two possible implementations dispatch as alternatives");
    assert!(!analysis.bad, "both empty-capture alternatives are safe");
    let callable_contexts = analysis
        .contexts
        .iter()
        .filter(|(_, data)| !data.key().implementations.is_empty())
        .count();
    assert_eq!(
        callable_contexts, 2,
        "each implementation is analyzed in its own context"
    );
}

#[test]
fn a_reborrow_of_a_callable_uses_the_parent_grant_only_for_the_selected_value() {
    let source = r#"
        import /fmt/raw as out;
        fn call(f: &mut fn() -> i64) -> i64 { (*f)() }
        fn main() -> void {
            let @f = || with (n = 0) { n += 1; n };
            let p = &mut f;
            out::write_i64(call(&mut *p));
            out::write_i64((*p)());
        }
    "#;
    assert_eq!(output_of(source), b"12");
    assert!(has_capability(
        &reject(&source.replace("out::write_i64(call(&mut *p));", "out::write_i64(f());")),
        CapabilityCode::ConflictingBorrow,
    ));
}

#[test]
fn a_shared_closure_cannot_lose_a_borrow_or_regain_a_consumed_capture() {
    let source = r#"
        import /fmt/raw as out;
        import /unwrap;
        fn main() -> void {
            let @n: i64 = 0;
            {
                let h = shared(|| with (p = &mut n) { *p += 1; *p });
                let @c = try_claim(&h).unwrap();
                { let f = claim_mut(&mut c); out::write_i64((*f)()); }
                publish(move c);
            }
            out::write_i64(n);
        }
    "#;
    assert_eq!(output_of(source), b"11");
    assert!(has_capability(
        &reject(&source.replace("let @c =", "n = 8; let @c =")),
        CapabilityCode::ConflictingBorrow,
    ));
    let consumed = reject(
        r#"
        import /fmt/raw as out;
        import /unwrap;
        struct Callback { call: fn() -> i64; }
        fn main() -> void {
            let h = shared(Callback { call: || with (item = boxed(3)) unbox(move item) });
            for (i in 0..2) {
                let @c = try_claim(&h).unwrap();
                { let x = claim_mut(&mut c); out::write_i64((*x).call()); }
                publish(move c);
            }
        }
        "#,
    );
    assert!(
        consumed
            .iter()
            .any(|d| matches!(d.code, DiagnosticCode::Capability(_))),
        "{consumed:?}"
    );
}

#[test]
fn publishing_a_new_callback_cannot_smuggle_in_an_external_borrow() {
    let source = r#"
        import /unwrap;
        struct Action { run: fn() -> i64; }
        fn main() -> void {
            let @n: i64 = 0;
            let h = shared(Action { run: || 3 });
            let @owner = try_claim(&h).unwrap();
            (*claim_mut(&mut owner)).run = || with (p = &mut n) { *p += 1; *p };
            publish(move owner);
            n = 7;
        }
    "#;
    let errors = reject(source);
    assert!(
        has_capability(&errors, CapabilityCode::InvalidClaim),
        "{errors:?}"
    );
}

#[test]
fn a_callback_from_a_shared_array_can_change_which_argument_another_group_borrows() {
    let source = r#"
        import /fmt/raw as out;
        import /unwrap;
        fn first(a: &i64, b: &i64) -> &i64 { a }
        fn second(a: &i64, b: &i64) -> &i64 { b }
        struct Picker { pick: fn(&i64, &i64) -> &i64; }
        fn main() -> void {
            let selected = shared(Picker { pick: first });
            let choices: Array<fn(&i64, &i64) -> &i64> = [second];
            let pool = shared(move choices);
            let @items = try_claim(&pool).unwrap();
            let next = remove(claim_mut(&mut items), 0);
            publish(move items);
            let @writer = try_claim(&selected).unwrap();
            (*claim_mut(&mut writer)).pick = move next;
            publish(move writer);

            let x: i64 = 1;
            let @y: i64 = 3;
            let @reader = try_claim(&selected).unwrap();
            let item = (*claim_mut(&mut reader)).pick(&x, &y);
            out::write_i64(*item);
            publish(move reader);
        }
    "#;
    assert_eq!(output_of(source), b"3");
    let invalid = source.replace("out::write_i64(*item);", "y = 7; out::write_i64(*item);");
    assert!(has_capability(
        &reject(&invalid),
        CapabilityCode::ConflictingBorrow
    ));
}

#[test]
fn a_borrowed_array_of_records_keeps_the_selected_callback_field() {
    let source = r#"
        import /fmt/raw as out;
        import /unwrap;
        struct Action { call: fn() -> i64; }
        fn main() -> void {
            let items: Array<Action> = [Action { call: || 3 }, Action { call: || 7 }];
            let h = shared(move items);
            let @owner = try_claim(&h).unwrap();
            { let actions = claim_mut(&mut owner); out::write_i64(actions[1].call()); }
            publish(move owner);
        }
    "#;
    assert_eq!(output_of(source), b"7");
}

#[test]
fn shared_arrays_and_nested_closures_preserve_capture_state_on_publication() {
    let array = r#"
        import /fmt/raw as out;
        import /unwrap;
        fn invoke(fs: &mut [fn() -> i64]) -> void { out::write_i64(fs[0]()); }
        fn main() -> void {
            let fs: Array<fn() -> i64> = [|| with (n = 1) { n += 1; n }];
            let h = shared(move fs);
            for (i in 0..3) {
                let @c = try_claim(&h).unwrap();
                invoke(&mut (*claim_mut(&mut c))[..]);
                publish(move c);
            }
        }
    "#;
    let nested = r#"
        import /fmt/raw as out;
        import /unwrap;
        fn main() -> void {
            let inner = || with (n = 1) { n += 1; n };
            let h = shared(|| with (next = move inner) next());
            for (i in 0..3) {
                let @c = try_claim(&h).unwrap();
                { let p = claim_mut(&mut c); out::write_i64((*p)()); }
                publish(move c);
            }
        }
    "#;
    for source in [array, nested] {
        assert_eq!(output_of(source), b"234");
        let once = source.replace(
            "with (n = 1) { n += 1; n }",
            "with (n = boxed(1)) unbox(move n)",
        );
        assert!(has_capability(
            &reject(&once),
            CapabilityCode::UninitializedValue
        ));
    }
}
