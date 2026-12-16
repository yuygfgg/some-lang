use some_lang::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use some_lang::frontend::ast::{
    ClosureExpr, Expr, ExprKind, File, FnDef, ItemKind, LetStmt, PatternKind, StmtKind,
};
use some_lang::frontend::resolve::{
    let_mutability, BindingId, BindingMutability, Resolution, ScopeStack,
};
use some_lang::frontend::{parse_source, ParseOutput};
use some_lang::ids::{DefId, FileId, Span};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;

fn parse(name: &str, text: &str) -> (SourceMap, FileId, File) {
    let mut sources = SourceMap::new();
    let file_id = sources.add_file(name, text).unwrap();
    let output: ParseOutput = parse_source(file_id, text);
    assert!(
        output.diagnostics.is_empty(),
        "unexpected parse diagnostics:\n{}",
        diagnostics_text(&sources, &output.diagnostics)
    );
    (sources, file_id, output.file)
}

fn parse_with_definitions(name: &str, text: &str) -> (FileId, File, Definitions) {
    let (_sources, file_id, file) = parse(name, text);
    let collected = Definitions::collect(&file);
    assert!(
        collected.diagnostics.is_empty(),
        "unexpected declaration diagnostics: {:?}",
        collected.diagnostics
    );
    (file_id, file, collected.definitions)
}

fn diagnostics_text(sources: &SourceMap, diagnostics: &[Diagnostic]) -> String {
    diagnostics
        .iter()
        .map(|diagnostic| diagnostic.render_plain(sources))
        .collect::<String>()
}

fn fn_named<'a>(file: &'a File, name: &str) -> &'a FnDef {
    file.items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Fn(function) if function.name == name => Some(function),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing function `{name}`"))
}

fn let_stmt(function: &FnDef, index: usize) -> &LetStmt {
    match &function.body.stmts[index].kind {
        StmtKind::Let(statement) => statement,
        other => panic!("expected a let statement, found {other:?}"),
    }
}

fn let_init_expr(function: &FnDef, index: usize) -> &Expr {
    let_stmt(function, index)
        .init
        .as_ref()
        .unwrap_or_else(|| panic!("let statement {index} has no initializer"))
}

fn closure_in_let(function: &FnDef, index: usize) -> &ClosureExpr {
    match &let_init_expr(function, index).kind {
        ExprKind::Closure(closure) => closure,
        other => panic!("expected a closure, found {other:?}"),
    }
}

fn nested_closure(outer: &ClosureExpr, let_index: usize) -> &ClosureExpr {
    let block = match &outer.body.kind {
        ExprKind::Block(block) => block,
        other => panic!("expected a block closure body, found {other:?}"),
    };
    match &block.stmts[let_index].kind {
        StmtKind::Let(statement) => match &statement.init.as_ref().unwrap().kind {
            ExprKind::Closure(closure) => closure,
            other => panic!("expected a nested closure, found {other:?}"),
        },
        other => panic!("expected a let statement, found {other:?}"),
    }
}

fn binding_of(resolution: Resolution) -> BindingId {
    match resolution {
        Resolution::Local(local) => local.binding,
        Resolution::Capture { binding, .. } => binding.id,
        Resolution::Global(_) => panic!("expected a local binding, found a global"),
    }
}

// ---------------------------------------------------------------------------
// Scope declarations and initializer ordering
// ---------------------------------------------------------------------------

#[test]
fn same_scope_duplicate_let_is_an_error() {
    let (_sources, _file, file) = parse(
        "duplicate.lang",
        "fn main() -> void { let x = 1; let x = 2; }",
    );
    let (_, _, definitions) = parse_with_definitions(
        "duplicate.lang",
        "fn main() -> void { let x = 1; let x = 2; }",
    );
    let function = fn_named(&file, "main");
    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();

    let error = stack
        .resolve_block_expr(&function.body)
        .expect_err("same-scope duplicate must fail");
    assert!(error.message.contains("duplicate binding `x`"), "{error:?}");
}

#[test]
fn shadowing_in_a_nested_block_is_allowed() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "shadow.lang",
        "fn main() -> void { let x = 1; { let x = 2; let _ = x; } let _ = x; }",
    );
    let function = fn_named(&file, "main");
    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    stack
        .resolve_block_expr(&function.body)
        .expect("shadowing in a child scope is allowed");
}

#[test]
fn initializer_resolves_before_its_new_binding_is_inserted() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "ordering.lang",
        "fn main() -> void { let x = 1; { let x = x; } }",
    );
    let function = fn_named(&file, "main");
    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    stack.push_scope();

    let first = {
        let statement = let_stmt(function, 0);
        stack
            .resolve_expr(statement.init.as_ref().unwrap())
            .unwrap();
        stack
            .declare_let_pattern(&statement.pattern, statement.ty.is_some(), true)
            .unwrap()
            .remove(0)
    };

    let block = match &function.body.stmts[1].kind {
        StmtKind::Block(block) => block,
        other => panic!("expected a nested block, found {other:?}"),
    };
    let second = match &block.stmts[0].kind {
        StmtKind::Let(statement) => statement,
        other => panic!("expected a let statement, found {other:?}"),
    };

    let initializer = second.init.as_ref().unwrap();
    let path = match &initializer.kind {
        ExprKind::Path(path) => path,
        other => panic!("expected a path initializer, found {other:?}"),
    };
    let resolution = stack
        .resolve(&path.segments[0].name, path.segments[0].name_span)
        .expect("the initializer sees the earlier binding");
    assert_eq!(binding_of(resolution), first.id);

    stack.push_scope();
    stack
        .declare_let_pattern(&second.pattern, second.ty.is_some(), true)
        .expect("the second binding may shadow the first in a child scope");
}

#[test]
fn initializer_cannot_see_its_own_new_binding() {
    let (_file_id, file, definitions) =
        parse_with_definitions("self-init.lang", "fn main() -> void { let y = y; }");
    let function = fn_named(&file, "main");
    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    stack.push_scope();

    let statement = let_stmt(function, 0);
    let error = stack
        .resolve_expr(statement.init.as_ref().unwrap())
        .expect_err("`y` is not visible in its own initializer");
    assert_eq!(
        error.code,
        DiagnosticCode::Type(TypeCode::UnknownName),
        "{error:?}"
    );
    assert!(error.message.contains("unresolved name `y`"), "{error:?}");
}

#[test]
fn immutable_mutable_and_vacant_mutable_are_preserved() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "mutability.lang",
        "fn main() -> void { let a = 1; let @b = 2; let @c: i64; let @d: i64 = 4; }",
    );
    let function = fn_named(&file, "main");
    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    stack.push_scope();

    let mut mutabilities = Vec::new();
    for index in 0..4 {
        let statement = let_stmt(function, index);
        let expected = let_mutability(
            match &statement.pattern.kind {
                PatternKind::Binding { mutable, .. } => *mutable,
                other => panic!("expected a binding pattern, found {other:?}"),
            },
            statement.ty.is_some(),
            statement.init.is_some(),
        );
        let binding = stack
            .declare_let_pattern(
                &statement.pattern,
                statement.ty.is_some(),
                statement.init.is_some(),
            )
            .unwrap()
            .remove(0);
        assert_eq!(binding.mutability, expected);
        mutabilities.push(binding.mutability);
    }

    assert_eq!(
        mutabilities,
        vec![
            BindingMutability::Immutable,
            BindingMutability::Mutable,
            BindingMutability::VacantMutable,
            BindingMutability::Mutable,
        ]
    );
}

#[test]
fn duplicate_names_in_one_pattern_are_errors() {
    let (_file_id, file, _definitions) = parse_with_definitions(
        "pattern-duplicate.lang",
        "fn main() -> void { let (x, x) = (1, 2); }",
    );
    let function = fn_named(&file, "main");
    let mut stack = ScopeStack::empty();
    stack.enter_function();
    stack.push_scope();
    let error = stack
        .declare_pattern_bindings(&let_stmt(function, 0).pattern, BindingMutability::Immutable)
        .expect_err("duplicate pattern names must fail");
    assert!(error.message.contains("duplicate binding `x`"), "{error:?}");
}

// ---------------------------------------------------------------------------
// Globals, locals, and diagnostics
// ---------------------------------------------------------------------------

#[test]
fn resolves_local_versus_global_function() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "globals.lang",
        "fn helper() -> void {} fn main() -> void { let x = 1; helper(); let _ = x; }",
    );
    let main = fn_named(&file, "main");
    let helper = fn_named(&file, "helper");
    let helper_def = definitions.value("helper").unwrap().def_id;

    let mut stack = ScopeStack::new(&definitions);
    assert_eq!(
        stack.resolve("helper", helper.name_span).unwrap(),
        Resolution::Global(helper_def)
    );

    stack.enter_function();
    let local = stack
        .declare_let("x", main.body.span, BindingMutability::Immutable)
        .unwrap();
    match stack.resolve("x", main.body.span).unwrap() {
        Resolution::Local(reference) => {
            assert_eq!(reference.binding, local.id);
            assert_eq!(reference.mutability, BindingMutability::Immutable);
            assert_eq!(reference.declaration, main.body.span);
        }
        other => panic!("expected a local resolution, found {other:?}"),
    }
}

#[test]
fn unresolved_name_reports_the_use_span() {
    let (_file_id, file, definitions) =
        parse_with_definitions("unresolved.lang", "fn main() -> void { missing; }");
    let function = fn_named(&file, "main");
    let missing_span = match &function.body.stmts[0].kind {
        StmtKind::Expr { expr, .. } => match &expr.kind {
            ExprKind::Path(path) => path.segments[0].name_span,
            other => panic!("expected a path, found {other:?}"),
        },
        other => panic!("expected an expression statement, found {other:?}"),
    };

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    let error = stack
        .resolve_block_expr(&function.body)
        .expect_err("an unknown name must fail");
    assert_eq!(error.code, DiagnosticCode::Type(TypeCode::UnknownName));
    assert_eq!(error.primary, missing_span);
    assert!(error.message.contains("unresolved name `missing`"));
}

// ---------------------------------------------------------------------------
// Closures and captures
// ---------------------------------------------------------------------------

fn declare_function_local(
    stack: &mut ScopeStack,
    name: &str,
    span: Span,
    mutability: BindingMutability,
) -> BindingId {
    stack.declare_let(name, span, mutability).unwrap().id
}

#[test]
fn implicit_captures_follow_first_use_order_and_are_unique() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "implicit.lang",
        "fn main() -> void { let offset = 1; let limit = 2; \
         let add = |value: i64| offset + limit + value + offset; }",
    );
    let function = fn_named(&file, "main");
    let closure = closure_in_let(function, 2);

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    let offset = declare_function_local(
        &mut stack,
        "offset",
        let_stmt(function, 0).span,
        BindingMutability::Immutable,
    );
    let limit = declare_function_local(
        &mut stack,
        "limit",
        let_stmt(function, 1).span,
        BindingMutability::Immutable,
    );

    let captures = stack.resolve_closure_expr(closure).unwrap();
    assert!(captures.explicit.is_empty());
    assert_eq!(captures.implicit, vec![offset, limit]);
    assert_eq!(captures.uses.len(), 2);
    assert_eq!(captures.uses[0].name, "offset");
    assert_eq!(captures.uses[1].name, "limit");
}

#[test]
fn explicit_capture_overrides_the_implicit_capture() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "explicit-override.lang",
        "fn main() -> void { let offset = 1; \
         let add = |value: i64| with (offset = offset) value + offset; }",
    );
    let function = fn_named(&file, "main");
    let closure = closure_in_let(function, 1);

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    let offset = declare_function_local(
        &mut stack,
        "offset",
        let_stmt(function, 0).span,
        BindingMutability::Immutable,
    );

    let captures = stack.resolve_closure_expr(closure).unwrap();
    assert_eq!(captures.explicit, vec![("offset".to_string(), offset)]);
    assert!(captures.implicit.is_empty());
    assert_eq!(captures.uses.len(), 1);
    assert!(captures.uses[0].explicit);
    assert_ne!(captures.uses[0].capture, captures.uses[0].source);
}

#[test]
fn explicit_unused_capture_is_retained() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "explicit-unused.lang",
        "fn main() -> void { let unused = 1; let zero = || with (unused = unused) 1; }",
    );
    let function = fn_named(&file, "main");
    let closure = closure_in_let(function, 1);

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    let unused = declare_function_local(
        &mut stack,
        "unused",
        let_stmt(function, 0).span,
        BindingMutability::Immutable,
    );

    let captures = stack.resolve_closure_expr(closure).unwrap();
    assert_eq!(captures.explicit, vec![("unused".to_string(), unused)]);
    assert!(captures.implicit.is_empty());
}

#[test]
fn duplicate_explicit_capture_names_are_errors() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "explicit-duplicate.lang",
        "fn main() -> void { let x = 1; let c = || with (x = x, x = x) 0; }",
    );
    let function = fn_named(&file, "main");
    let closure = closure_in_let(function, 1);

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    declare_function_local(
        &mut stack,
        "x",
        let_stmt(function, 0).span,
        BindingMutability::Immutable,
    );

    let error = stack
        .resolve_closure_expr(closure)
        .expect_err("duplicate capture names must fail");
    assert!(
        error.message.contains("duplicate capture name `x`"),
        "{error:?}"
    );
}

#[test]
fn capture_name_colliding_with_a_parameter_is_an_error() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "capture-param.lang",
        "fn main() -> void { let x = 1; \
         let c = |x: i64| with (x = x) x; }",
    );
    let function = fn_named(&file, "main");
    let closure = closure_in_let(function, 1);

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    declare_function_local(
        &mut stack,
        "x",
        let_stmt(function, 0).span,
        BindingMutability::Immutable,
    );

    let error = stack
        .resolve_closure_expr(closure)
        .expect_err("a capture name may not collide with a parameter");
    assert!(
        error
            .message
            .contains("closure parameter `x` conflicts with a capture name"),
        "{error:?}"
    );
}

#[test]
fn capture_names_are_not_visible_in_other_initializers() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "capture-init-scope.lang",
        "fn main() -> void { let c = || with (a = 1, b = a) 0; }",
    );
    let function = fn_named(&file, "main");
    let closure = closure_in_let(function, 0);

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    let error = stack
        .resolve_closure_expr(closure)
        .expect_err("a capture name is not visible in sibling initializers");
    assert_eq!(error.code, DiagnosticCode::Type(TypeCode::UnknownName));
    assert!(error.message.contains("unresolved name `a`"), "{error:?}");
}

#[test]
fn nested_closure_captures_propagate_through_the_enclosing_closure() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "nested-propagate.lang",
        "fn main() -> void { let outside = 1; \
         let outer = || { let inner = || outside; inner }; }",
    );
    let function = fn_named(&file, "main");
    let outer = closure_in_let(function, 1);
    let inner = nested_closure(outer, 0);

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    let outside = declare_function_local(
        &mut stack,
        "outside",
        let_stmt(function, 0).span,
        BindingMutability::Immutable,
    );

    stack.enter_closure_empty().unwrap();
    stack.enter_closure_empty().unwrap();
    stack.resolve_expr(&inner.body).unwrap();
    let inner_captures = stack.finish_closure().unwrap();
    let outer_captures = stack.finish_closure().unwrap();

    assert_eq!(outer_captures.implicit, vec![outside]);
    assert_eq!(outer_captures.uses.len(), 1);
    assert_eq!(
        inner_captures.implicit,
        vec![outer_captures.uses[0].capture],
        "the inner environment initializes from the outer capture field"
    );
}

#[test]
fn an_inner_closure_captures_an_outer_closure_local_without_capturing_it_again() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "nested-local.lang",
        "fn main() -> void { \
         let outer = || { let middle = 2; let inner = || middle; inner }; }",
    );
    let function = fn_named(&file, "main");
    let outer = closure_in_let(function, 0);
    let inner = nested_closure(outer, 1);

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    stack.enter_closure_empty().unwrap();
    let middle = declare_function_local(
        &mut stack,
        "middle",
        outer.body.span,
        BindingMutability::Immutable,
    );

    stack.enter_closure_empty().unwrap();
    stack.resolve_expr(&inner.body).unwrap();
    let inner_captures = stack.finish_closure().unwrap();
    let outer_captures = stack.finish_closure().unwrap();

    assert_eq!(inner_captures.implicit, vec![middle]);
    assert!(
        outer_captures.implicit.is_empty(),
        "a closure local is not re-captured by its own closure"
    );
}

#[test]
fn a_top_level_function_is_not_captured() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "global-not-captured.lang",
        "fn helper() -> void {} fn main() -> void { let c = || helper(); }",
    );
    let function = fn_named(&file, "main");
    let closure = closure_in_let(function, 0);

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    let captures = stack.resolve_closure_expr(closure).unwrap();
    assert!(captures.is_empty(), "{captures:?}");
}

#[test]
fn closure_body_resolves_a_capture_and_then_treats_it_as_local() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "capture-local.lang",
        "fn main() -> void { let x = 1; let c = || x + x; }",
    );
    let function = fn_named(&file, "main");
    let closure = closure_in_let(function, 1);

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    let x = declare_function_local(
        &mut stack,
        "x",
        let_stmt(function, 0).span,
        BindingMutability::Immutable,
    );
    stack.enter_closure_empty().unwrap();

    let first = stack.resolve("x", closure.body.span).unwrap();
    let capture = match first {
        Resolution::Capture { binding, via_depth } => {
            assert_eq!(via_depth, 1);
            binding.id
        }
        other => panic!("first use across the boundary must capture, found {other:?}"),
    };
    assert_ne!(capture, x);

    let second = stack.resolve("x", closure.body.span).unwrap();
    match second {
        Resolution::Local(local) => assert_eq!(local.binding, capture),
        other => panic!("a materialized capture resolves as a local, found {other:?}"),
    }

    let captures = stack.finish_closure().unwrap();
    assert_eq!(captures.implicit, vec![x]);
    assert_eq!(captures.uses[0].capture, capture);
}

// ---------------------------------------------------------------------------
// Parameters, loop items, and determinism
// ---------------------------------------------------------------------------

#[test]
fn duplicate_parameters_are_errors() {
    let (_sources, _file_id, file) = parse("params.lang", "fn f(x: i64, x: i64) -> void {}");
    let function = fn_named(&file, "f");
    let mut stack = ScopeStack::empty();
    stack.enter_function();
    let error = stack
        .declare_params(&function.params)
        .expect_err("duplicate parameters must fail");
    assert!(error.message.contains("duplicate binding `x`"), "{error:?}");
}

#[test]
fn loop_item_binding_is_scoped_to_the_loop_body() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "loop-scope.lang",
        "fn main() -> void { for (item in 0..3) { let _ = item; } item; }",
    );
    let function = fn_named(&file, "main");
    let trailing_span = match &function.body.stmts[1].kind {
        StmtKind::Expr { expr, .. } => match &expr.kind {
            ExprKind::Path(path) => path.segments[0].name_span,
            other => panic!("expected a path, found {other:?}"),
        },
        other => panic!("expected an expression statement, found {other:?}"),
    };

    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    let error = stack
        .resolve_block_expr(&function.body)
        .expect_err("the loop item must not escape its body");
    assert_eq!(error.code, DiagnosticCode::Type(TypeCode::UnknownName));
    assert_eq!(error.primary, trailing_span);
    assert!(error.message.contains("unresolved name `item`"));
}

#[test]
fn a_loop_item_is_visible_inside_the_body() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "loop-inside.lang",
        "fn main() -> void { for (item in 0..3) { let _ = item; } }",
    );
    let function = fn_named(&file, "main");
    let mut stack = ScopeStack::new(&definitions);
    stack.enter_function();
    stack
        .resolve_block_expr(&function.body)
        .expect("the loop item is visible in the body");
}

#[test]
fn binding_ids_and_capture_order_are_deterministic() {
    let (_file_id, file, definitions) = parse_with_definitions(
        "deterministic.lang",
        "fn main() -> void { let a = 1; let b = 2; \
         let c = |x: i64| a + b + x + a; }",
    );
    let function = fn_named(&file, "main");
    let closure = closure_in_let(function, 2);

    let run = || -> Vec<u32> {
        let mut stack = ScopeStack::new(&definitions);
        stack.enter_function();
        let a = declare_function_local(
            &mut stack,
            "a",
            let_stmt(function, 0).span,
            BindingMutability::Immutable,
        );
        let b = declare_function_local(
            &mut stack,
            "b",
            let_stmt(function, 1).span,
            BindingMutability::Immutable,
        );
        let captures = stack.resolve_closure_expr(closure).unwrap();
        let mut ids = vec![a.raw(), b.raw()];
        ids.extend(captures.implicit.iter().map(|id| id.raw()));
        ids.extend(captures.uses.iter().map(|use_| use_.capture.raw()));
        ids
    };

    let first = run();
    let second = run();
    assert_eq!(first, second);
    assert_eq!(first.len(), 6);
}

#[test]
fn a_def_id_identifies_a_global_resolution() {
    let (_file_id, _file, definitions) =
        parse_with_definitions("global-id.lang", "fn main() -> void {}");
    let expected: DefId = definitions.value("main").unwrap().def_id;
    let mut stack = ScopeStack::new(&definitions);
    let span = Span::synthetic();
    assert_eq!(
        stack.resolve("main", span).unwrap(),
        Resolution::Global(expected)
    );
}
