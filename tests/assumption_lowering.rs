//! Local assumptions preserve ordinary access modes, evaluation and cleanup.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::{compile_file, compile_source, dump_program, CompiledProgram};
use some_lang::dump::DumpMode;
use some_lang::ids::LocalId;
use some_lang::mir::{
    Assumption, AssumptionKind, Operation, OperationKind, TypedBody, VerifyContext,
};
use some_lang::source::SourceMap;
use some_lang::types::RefMode;

fn body<'a>(program: &'a CompiledProgram, name: &str) -> &'a TypedBody {
    let id = program::body_id(program, name);
    program.bodies.iter().find(|b| b.id == id).unwrap()
}

fn operations(body: &TypedBody) -> impl Iterator<Item = &Operation> {
    body.iter_blocks().flat_map(|(_, block)| &block.operations)
}

fn claims(body: &TypedBody) -> impl Iterator<Item = (&Operation, &Assumption)> {
    operations(body).flat_map(|op| op.assumptions.iter().map(move |claim| (op, claim)))
}

fn same_lowering(actual: &TypedBody, ordinary: &TypedBody) {
    assert!(actual.iter_places().eq(ordinary.iter_places()));
    assert!(actual.iter_scopes().eq(ordinary.iter_scopes()));
    assert_eq!(actual.locals.len(), ordinary.locals.len());
    assert!(operations(actual)
        .map(|op| &op.kind)
        .eq(operations(ordinary).map(|op| &op.kind)));
    assert!(actual
        .iter_blocks()
        .map(|(_, b)| &b.terminator.kind)
        .eq(ordinary.iter_blocks().map(|(_, b)| &b.terminator.kind)));
}

fn reject(source: &str, message: &str) {
    let errors = compile_source("assumption.lang", source).unwrap_err();
    assert!(
        errors
            .iter()
            .all(|d| matches!(d.code, DiagnosticCode::Type(_)))
            && errors.iter().any(|d| d.message.contains(message)),
        "{source}: {errors:#?}"
    );
}

const BORROW: &str = r#"
fn index() -> usize { 1 }
fn main() -> void {
    let @a = [1, 2, 3];
    let x = &a[0];
    let _ = *x;
    let y = unsafe { assume_disjoint(x, &mut a[index()]) };
    *y = 10;
}
"#;

#[test]
fn metadata_survives_finalization_without_an_extra_use_or_call() {
    let compiled = program::compile("borrow.lang", BORROW);
    let control = program::compile(
        "borrow.lang",
        &BORROW.replace(
            "unsafe { assume_disjoint(x, &mut a[index()]) }",
            "&mut a[index()]",
        ),
    );
    let actual = body(&compiled, "main");
    let ordinary = body(&control, "main");
    // Include last-use drops. Merely naming x must not keep it alive.
    same_lowering(actual, ordinary);
    let mut claims = claims(actual);
    let (borrow, claim) = claims.next().expect("claim on the second borrow");
    assert!(claims.next().is_none());
    assert!(matches!(borrow.kind, OperationKind::Borrow { .. }));
    assert_eq!(claim.kind, AssumptionKind::Disjoint);
    assert_eq!(claim.anchors.len(), 1);
    assert_eq!(
        compiled
            .sources
            .span_text(actual.locals[claim.anchors[0]].source.primary),
        Some("x")
    );
    assert_eq!(
        compiled.sources.span_text(borrow.source.primary),
        Some("&mut a[index()]")
    );
    assert_eq!(
        compiled.sources.span_text(claim.span),
        Some("assume_disjoint(x, &mut a[index()])")
    );
    let mut dump = String::new();
    dump_program(&compiled, DumpMode::Mir, &mut dump).unwrap();
    assert_eq!(dump.matches("assumption assume_disjoint anchor").count(), 1);
}

#[test]
fn several_bindings_keep_their_order_without_adding_uses_or_captures() {
    let source = r#"
        fn main() -> void {
            let index: usize = 3;
            let edit = |a: &mut [i64]| {
                let x = &a[0];
                let y = &a[1];
                let z = &a[2];
                let _ = *x + *y + *z;
                let next = unsafe { assume_disjoint(y, x, z, &mut a[index]) };
                *next = 42;
            };
            let @a = [1, 2, 3, 4];
            edit(&mut a[..]);
        }
    "#;
    let plain = source.replace(
        "unsafe { assume_disjoint(y, x, z, &mut a[index]) }",
        "&mut a[index]",
    );
    let program = program::compile("multi.lang", source);
    let control = program::compile("multi.lang", &plain);
    assert_eq!(program.bodies.len(), control.bodies.len());
    for (actual, ordinary) in program.bodies.iter().zip(&control.bodies) {
        same_lowering(actual, ordinary);
    }
    let mut claims = program
        .bodies
        .iter()
        .flat_map(|body| claims(body).map(move |(_, claim)| (body, claim)));
    let (closure, claim) = claims.next().unwrap();
    assert!(claims.next().is_none());
    let names: Vec<_> = claim
        .anchors
        .iter()
        .map(|&id| {
            program
                .sources
                .span_text(closure.locals[id].source.primary)
                .unwrap()
        })
        .collect();
    assert_eq!(names, ["y", "x", "z"]);
    let mut dump = String::new();
    dump_program(&program, DumpMode::Mir, &mut dump).unwrap();
    assert!(dump.contains(&format!(
        "assumption assume_disjoint anchor {} anchor {} anchor {} span",
        claim.anchors[0], claim.anchors[1], claim.anchors[2]
    )));
}

#[test]
fn claims_preserve_returns_partial_evaluation_and_explicit_scopes() {
    let source = r#"
        fn tail(a: &mut [i64], i: usize, j: usize) -> (&mut i64, &mut i64) {
            let x = &mut a[i];
            (unsafe { (assume_disjoint(x, &mut a[j])) }, move x)
        }
        fn early(a: &mut [i64], i: usize, j: usize) -> (&mut i64, &mut i64) {
            let x = &mut a[i];
            return (unsafe { assume_disjoint(x, &mut a[j]) }, move x);
        }
        fn conditional(a: &mut [i64], done: bool) -> void {
            let x = &mut a[0];
            let y = unsafe { assume_disjoint(x, &mut a[{ if (done) { return; } 1 }]) };
            *x += *y;
        }
        fn scalar(a: Array<i64>, i: usize) -> i64 {
            let s = &a[..];
            let z = unsafe { assume_target(a, &s[i]) };
            *z
        }
        fn main() -> void {
            let @a = [3, 4];
            let x = &mut a[0];
            let y = unsafe { let k: usize = 1; assume_disjoint(x, &mut a[k]) };
            *x += *y;
        }
    "#;
    let ordinary = source
        .replace("unsafe { (assume_disjoint(x, &mut a[j])) }", "&mut a[j]")
        .replace("unsafe { assume_disjoint(x, &mut a[j]) }", "&mut a[j]")
        .replace(
            "unsafe { assume_disjoint(x, &mut a[{ if (done) { return; } 1 }]) }",
            "&mut a[{ if (done) { return; } 1 }]",
        )
        .replace("unsafe { assume_target(a, &s[i]) }", "&s[i]")
        .replace("assume_disjoint(x, &mut a[k])", "&mut a[k]");
    let assumed = program::compile("claim.lang", source);
    let control = program::compile("claim.lang", &ordinary);
    for name in ["tail", "early", "conditional", "scalar", "main"] {
        let actual = body(&assumed, name);
        assert_eq!(
            operations(actual)
                .filter(|op| !op.assumptions.is_empty())
                .count(),
            1
        );
        same_lowering(actual, body(&control, name));
    }
}

#[test]
fn every_access_mode_preserves_the_original_operation_and_index_evaluation() {
    use AssumptionKind::{Disjoint, Initialized, Target};
    let array = "let x = &a[0];";
    let slice = "let s = &mut a[..]; let x = &s[0];";
    let view = "let s = &mut a[..];";
    for (kind, setup, access) in [
        (Initialized, "", "a[index()]"),
        (Initialized, "", "move (a[index()])"),
        (Initialized, "", "&a[index()]"),
        (Initialized, "", "&mut a[index()]"),
        (Disjoint, array, "a[index()]"),
        (Disjoint, array, "move a[index()]"),
        (Disjoint, slice, "s[index()]"),
        (Disjoint, slice, "move (*s)[index()]"),
        (Target, view, "&s[..index()]"),
        (Target, view, "&mut s[index()..]"),
    ] {
        let (bindings, cleanup) = match kind {
            Initialized => ("", ""),
            Disjoint => ("x, ", "drop x;"),
            Target => ("a, ", ""),
        };
        let call = format!("{}({bindings}{access})", kind.name());
        let wrapper = format!("unsafe {{ {call} }}");
        let source = format!(
            "fn index() -> usize {{ 1 }}
             fn main() -> void {{
                 let @a = [1, 2, 3];
                 {setup}
                 let y = {wrapper};
                 drop y;
                 {cleanup}
             }}"
        );
        let compiled = program::compile("access.lang", &source);
        let plain = program::compile("access.lang", &source.replace(&wrapper, access));
        let main = body(&compiled, "main");
        same_lowering(main, body(&plain, "main"));
        let mut claims = claims(main);
        let (op, claim) = claims.next().unwrap();
        assert!(claims.next().is_none());
        assert_eq!(claim.kind, kind);
        assert_eq!(claim.anchors.len(), usize::from(kind != Initialized));
        assert_eq!(compiled.sources.span_text(claim.span), Some(call.as_str()));
        assert_eq!(compiled.sources.span_text(op.source.primary), Some(access));
        match op.kind {
            OperationKind::Copy { .. } => {
                assert!(!access.starts_with('&') && !access.starts_with("move "))
            }
            OperationKind::Move { .. } => assert!(access.starts_with("move ")),
            OperationKind::Borrow {
                mode: RefMode::Shared,
                ..
            } => assert!(access.starts_with('&') && !access.starts_with("&mut")),
            OperationKind::Borrow {
                mode: RefMode::Exclusive,
                ..
            } => assert!(access.starts_with("&mut")),
            _ => panic!("unexpected operation for {call}"),
        }
    }
}

#[test]
fn initialized_preserves_generic_copy_rules_and_closure_captures() {
    let source = r#"
        fn read<T: Copy>(a: Array<T>, i: usize) -> T {
            unsafe { assume_initialized(a[i]) }
        }
        fn take<T>(a: Array<T>, i: usize) -> T {
            unsafe { assume_initialized(move a[i]) }
        }
        fn main() -> void {
            let i: usize = 1;
            let select = || {
                let a: [i64; 2] = [2, 3];
                unsafe { assume_initialized(a[i]) }
            };
            let x = read([1, 2], i);
            let y = take([boxed(3), boxed(4)], i);
            if (select() + x + *y != 9) { abort(); }
        }
    "#;
    let plain = source
        .replace("unsafe { assume_initialized(a[i]) }", "a[i]")
        .replace("unsafe { assume_initialized(move a[i]) }", "move a[i]");
    let program = program::compile("generic.lang", source);
    let control = program::compile("generic.lang", &plain);
    assert_eq!(program.bodies.len(), control.bodies.len());
    for (actual, ordinary) in program.bodies.iter().zip(&control.bodies) {
        same_lowering(actual, ordinary);
    }
    let mut dump = String::new();
    dump_program(&program, DumpMode::Mir, &mut dump).unwrap();
    assert!(dump.contains("assumption assume_initialized span"));
    reject(
        "fn read<T>(a: Array<T>, i: usize) -> T { unsafe { assume_initialized(a[i]) } }
         fn main() -> void {}",
        "move required",
    );
}

#[test]
fn nested_claims_share_one_access_in_either_order() {
    use AssumptionKind::{Disjoint, Initialized, Target};
    let wrap = |kind: AssumptionKind, operand: &str| match kind {
        Disjoint => format!("assume_disjoint(x, {operand})"),
        Initialized => format!("assume_initialized({operand})"),
        Target => format!("assume_target(a, {operand})"),
    };
    for (kind, access) in [
        (Initialized, "a[index()]"),
        (Initialized, "move a[index()]"),
        (Initialized, "&a[index()]"),
        (Initialized, "&mut a[index()]"),
        (Target, "&s[index()]"),
        (Target, "&mut s[index()..]"),
    ] {
        let setup = if kind == Target {
            "let s = &mut a[..]; let x = &mut s[0];"
        } else {
            "let x = &mut a[0];"
        };
        for (first, second) in [(Disjoint, kind), (kind, Disjoint)] {
            let inner = wrap(first, access);
            let outer = wrap(second, &format!("({inner})"));
            let wrapper = format!("unsafe {{ {outer} }}");
            let source = format!(
                "fn index() -> usize {{ 1 }}
                 fn main() -> void {{
                     let @a = [1, 2, 3];
                     {setup}
                     let y = {wrapper};
                     drop y;
                     drop x;
                 }}"
            );
            let annotated = program::compile("nested.lang", &source);
            let plain = program::compile("nested.lang", &source.replace(&wrapper, access));
            let main = body(&annotated, "main");
            same_lowering(main, body(&plain, "main"));
            let mut annotated_ops = operations(main).filter(|op| !op.assumptions.is_empty());
            let op = annotated_ops.next().unwrap();
            assert!(annotated_ops.next().is_none());
            assert_eq!(annotated.sources.span_text(op.source.primary), Some(access));
            assert_eq!(op.assumptions.len(), 2);
            for (claim, (expected, text)) in
                op.assumptions.iter().zip([(first, inner), (second, outer)])
            {
                assert_eq!(claim.kind, expected);
                assert_eq!(op.assumption(expected), Some(claim));
                assert_eq!(annotated.sources.span_text(claim.span), Some(text.as_str()));
            }
            let mut dump = String::new();
            dump_program(&annotated, DumpMode::Mir, &mut dump).unwrap();
            let order: Vec<_> = dump
                .lines()
                .filter_map(|line| {
                    line.trim()
                        .strip_prefix("assumption ")?
                        .split_whitespace()
                        .next()
                })
                .collect();
            assert_eq!(order, [first.name(), second.name()]);
        }
    }
}

#[test]
fn a_nested_access_captures_only_its_ordinary_index() {
    let source = r#"
        fn main() -> void {
            let i: usize = 2;
            let select = || {
                let a = [1, 2, 3];
                let x = &a[0];
                let y = &a[1];
                let z = unsafe { assume_initialized(assume_disjoint(y, x, move a[i])) };
                *x + *y + z
            };
            if (select() != 6) { abort(); }
        }
    "#;
    let plain = source.replace(
        "unsafe { assume_initialized(assume_disjoint(y, x, move a[i])) }",
        "move a[i]",
    );
    let annotated = program::compile("closure.lang", source);
    let control = program::compile("closure.lang", &plain);
    assert_eq!(annotated.bodies.len(), control.bodies.len());
    for (actual, ordinary) in annotated.bodies.iter().zip(&control.bodies) {
        same_lowering(actual, ordinary);
    }
    let mut named = annotated.bodies.iter().flat_map(claims);
    let (access, first) = named.next().unwrap();
    assert!(matches!(access.kind, OperationKind::Move { .. }));
    assert_eq!(first.kind, AssumptionKind::Disjoint);
    assert_eq!(first.anchors.len(), 2);
    assert_eq!(named.next().unwrap().1.kind, AssumptionKind::Initialized);
    assert!(named.next().is_none());
}

#[test]
fn only_compatible_unshadowed_calls_can_describe_one_access() {
    for (call, message) in [
        (
            "assume_initialized(assume_initialized(a[1]))",
            "cannot repeat",
        ),
        (
            "assume_disjoint(x, assume_disjoint(y, a[1]))",
            "cannot repeat",
        ),
        ("assume_target(a, assume_target(a, &s[1]))", "cannot repeat"),
        (
            "assume_initialized(assume_disjoint(x, assume_initialized(a[1])))",
            "cannot repeat",
        ),
        (
            "assume_target(a, assume_initialized(&s[1]))",
            "cannot apply to the same access",
        ),
        (
            "assume_initialized(assume_target(a, &s[1]))",
            "cannot apply to the same access",
        ),
        (
            "assume_initialized(assume_disjoint(x, &a[1..]))",
            "last argument",
        ),
        (
            "assume_target(a, assume_disjoint(x, s[1]))",
            "last argument",
        ),
        (
            "assume_disjoint(x, assume_initialized(missing[0]))",
            "unresolved name",
        ),
        (
            "assume_initialized(assume_disjoint(missing, a[1]))",
            "unresolved name",
        ),
    ] {
        reject(
            &format!(
                "fn main() -> void {{
                let a = [1, 2]; let x = &a[0]; let y = &a[0]; let s = &a[..];
                let _ = unsafe {{ {call} }};
            }}"
            ),
            message,
        );
    }
    reject(
        "fn main() -> void {
            let assume_initialized = |n: i64| n;
            let a = [1, 2]; let x = &a[0];
            let _ = unsafe { assume_disjoint(x, assume_initialized(a[1])) };
        }",
        "last argument",
    );
    let ordinary = program::compile(
        "shadow.lang",
        "fn main() -> void {
            let assume_initialized = |n: i64| n;
            let a = [1, 2]; let x = &a[0];
            let y = unsafe { assume_initialized(assume_disjoint(x, a[1])) };
            if (*x + y != 3) { abort(); }
        }",
    );
    let kinds = claims(body(&ordinary, "main")).map(|(_, claim)| claim.kind);
    assert!(kinds.eq([AssumptionKind::Disjoint]));
}

#[test]
fn only_explicit_lexical_unsafe_blocks_authorize_claims() {
    for expr in [
        "assume_disjoint(x, &a[1])",
        "assume_target(a, &s[0])",
        "assume_initialized(move a[0])",
        "assume_disjoint(x, a[1])",
    ] {
        reject(
            &format!("fn f() -> void {{ let a = [1, 2]; let s = &a[..]; let x = &a[0]; unsafe {{}} let _ = {expr}; }}"),
            "requires an `unsafe` block",
        );
    }
    reject(
        "fn main() -> void { let f = unsafe { || { let a = [1]; let x = &a[0]; let _ = assume_disjoint(x, &a[0]); } }; }",
        "requires an `unsafe` block",
    );
    reject(
        "fn main() -> void { let a = [1]; let x = &a[0]; let f = || { let b = [2]; let _ = unsafe { assume_disjoint(x, &b[0]) }; }; }",
        "local binding or parameter",
    );
    reject(
        "fn main() -> void { let a = [1]; let x = &a[0]; let f = || { let b = [2, 3]; let y = &b[0]; let _ = unsafe { assume_disjoint(y, x, &b[1]) }; }; }",
        "local binding or parameter",
    );
}

#[test]
fn assumptions_require_the_correct_bindings_and_a_direct_access() {
    for expression in [
        "assume_target",
        "(assume_target)(a, &s[0])",
        "assume_target::<i64>(a, &s[0])",
        "(assume_initialized)(a[0])",
        "assume_initialized::<i64>(a[0])",
    ] {
        reject(
            &format!("fn main() -> void {{ let f = || {{ let a = [1]; let s = &a[..]; let _ = unsafe {{ {expression} }}; }}; }}"),
            "requires a direct call",
        );
    }
    for (expression, message) in [
        ("assume_disjoint()", "expects one or more bindings"),
        ("assume_disjoint(x)", "expects one or more bindings"),
        ("assume_disjoint(missing, &a[1])", "unresolved name"),
        ("assume_disjoint(x, missing, &a[1])", "unresolved name"),
        ("assume_disjoint(x, s, x, &a[1])", "duplicate binding `x`"),
        ("assume_disjoint(vacant x, &a[1])", "vacant"),
        ("assume_disjoint(x, vacant s, &a[1])", "vacant"),
        ("assume_disjoint(x, vacant &a[1])", "vacant"),
        ("assume_disjoint(&a[0], &a[1])", "local binding"),
        ("assume_disjoint(move x, &a[1])", "local binding"),
        ("assume_disjoint(x, move s, &a[1])", "local binding"),
        ("assume_disjoint(x, (s), &a[1])", "local binding"),
        ("assume_disjoint(x, x)", "last argument"),
        ("assume_disjoint(x, &a)", "last argument"),
        ("assume_disjoint(x, &a[1] + 1)", "last argument"),
        ("assume_disjoint(x, { &a[1] })", "last argument"),
        ("assume_disjoint(x, s, { &a[1] })", "last argument"),
        ("assume_disjoint(a, &a[1])", "must be a reference"),
        ("assume_disjoint(x, a, &a[1])", "must be a reference"),
        ("assume_target(a, x, &s[1])", "exactly one binding"),
        ("assume_target(x, &s[1])", "must own an Array"),
        ("assume_target(a, &a[1])", "through a slice"),
        ("assume_target(a, s[1])", "last argument"),
        ("assume_target(a, move s[1])", "last argument"),
        ("assume_disjoint(x, move a[..])", "last argument"),
        ("assume_initialized()", "exactly one indexed access"),
        ("assume_initialized(x, a[1])", "exactly one indexed access"),
        ("assume_initialized(vacant a[1])", "vacant"),
        ("assume_initialized(x)", "last argument"),
        ("assume_initialized(&a[..])", "last argument"),
        ("assume_initialized(move a)", "last argument"),
        ("assume_initialized(a[0] + 1)", "last argument"),
        ("assume_initialized({ a[1] })", "last argument"),
        ("assume_initialized(s[1])", "owned array"),
        ("assume_initialized(&s[1])", "owned array"),
        ("assume_initialized(a[0][1])", "last argument"),
    ] {
        reject(
            &format!("fn main() -> void {{ let a = [1, 2]; let x = &a[0]; let s = &a[..]; let _ = unsafe {{ {expression} }}; }}"),
            message,
        );
    }
    reject(
        "fn main() -> void { let a = [boxed(1)]; let s = &a[..]; let _ = unsafe { assume_target(a, &s[0]) }; }",
        "floating-point element",
    );
    reject(
        "fn main() -> void { let a = [1]; let b = [false]; let s = &b[..]; let _ = unsafe { assume_target(a, &s[0]) }; }",
        "matching array and slice",
    );
    reject(
        "fn main() -> void { let a = [boxed(1)]; let _ = unsafe { assume_initialized(a[0]) }; }",
        "move required",
    );
    reject(
        "fn main() -> void { let a = [1]; let _ = unsafe { assume_initialized(&mut a[0]) }; }",
        "immutable binding",
    );
}

#[test]
fn claim_payloads_keep_the_spelling_of_a_direct_borrow() {
    for operand in [
        "&mut a[j]",
        "&mut (a)[j]",
        "&mut (*a)[j]",
        "& mut /* next */ ( (*a)[ j ] )",
    ] {
        let call = format!("assume_disjoint(x, {operand})");
        let source = format!(
            "fn pair<T>(a: &mut [T], i: usize, j: usize) -> (&mut T, &mut T) {{
                 let x = &mut a[i];
                 let y = unsafe {{ {call} }};
                 (move x, move y)
             }}
             fn main() -> void {{}}"
        );
        let p = program::compile("payload.lang", &source);
        let op = operations(body(&p, "pair"))
            .find(|op| !op.assumptions.is_empty())
            .unwrap();
        assert_eq!(p.sources.span_text(op.source.primary), Some(operand));
        assert_eq!(
            p.sources.span_text(op.assumptions[0].span),
            Some(call.as_str())
        );
    }
}

#[test]
fn real_callees_shadow_assumptions() {
    let source = r#"
        fn assume_disjoint<T>(n: T) -> T { move n }
        fn main() -> void {
            let assume_target = |n: i64| n + 1;
            let assume_initialized = |n: i64| n + 2;
            if (assume_initialized(40) != 42) { abort(); }
            if (assume_disjoint(assume_target(41)) != 42) { abort(); }
            let value = unsafe { assume_disjoint::<i64>(42) };
            let f = || unsafe { assume_target(41) };
            if (value != f()) { abort(); }
        }
    "#;
    program::run("ordinary.lang", source);
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("entry.lang");
    std::fs::write(
        dir.path().join("helper.lang"),
        "export fn assume_disjoint() -> void {}",
    )
    .unwrap();
    std::fs::write(
        &entry,
        "import ./helper as h; fn main() -> void { h::assume_disjoint(); }",
    )
    .unwrap();
    let compiled = compile_file(&mut SourceMap::new(), &entry, None).unwrap();
    assert!(compiled
        .bodies
        .iter()
        .flat_map(operations)
        .all(|op| op.assumptions.is_empty()));
}

#[test]
fn inner_bindings_and_generated_calls_resolve_in_their_own_scope() {
    let source = r#"
        import /meta as m;
        fn main() -> void {
            let x = 0;
            let @a = [1, 2];
            {
                let x = &mut a[0];
                let y = @(|input| m::replace(m::text("unsafe { assume_disjoint(x, &mut a[1]) }"))) {};
                *x += *y;
            }
        }
    "#;
    let program = program::compile("generated.lang", source);
    let main = body(&program, "main");
    let claim = operations(main)
        .find_map(|op| op.assumptions.first())
        .unwrap();
    let expanded = program.sources.text(program.file).unwrap();
    assert_eq!(
        main.locals[claim.anchors[0]].source.primary.start as usize,
        expanded.rfind("x = &mut").unwrap()
    );
    reject(
        &source.replace("unsafe { assume_disjoint", "{ assume_disjoint"),
        "requires an `unsafe` block",
    );
}

#[test]
fn the_verifier_rejects_detached_claims_and_malformed_binding_lists() {
    let program = program::compile("borrow.lang", BORROW);
    let verifier = VerifyContext::new(&program.signatures)
        .with_types(&program.types)
        .with_definitions(&program.definitions);
    let mut bad = body(&program, "main").clone();
    let claim = operations(&bad)
        .find_map(|op| op.assumptions.first().cloned())
        .unwrap();
    bad.blocks[bad.entry].operations[0].assumptions = Box::new([claim.clone()]);
    assert!(verifier
        .verify_body(&bad)
        .iter()
        .any(|d| d.message.contains("attached to the matching")));
    let x = claim.anchors[0];
    let missing = LocalId::from_u32(u32::MAX);
    use AssumptionKind::{Disjoint, Initialized, Target};
    let mut duplicate = body(&program, "main").clone();
    duplicate
        .blocks
        .iter_mut()
        .flat_map(|(_, block)| &mut block.operations)
        .find(|op| !op.assumptions.is_empty())
        .unwrap()
        .assumptions = Box::new([claim.clone(), claim]);
    assert!(verifier
        .verify_body(&duplicate)
        .iter()
        .any(|d| d.message.contains("cannot repeat")));
    for (kind, anchors, message) in [
        (Disjoint, vec![], "at least one binding"),
        (Disjoint, vec![missing], "local binding"),
        (Disjoint, vec![x, missing], "local binding"),
        (Disjoint, vec![x, x], "same binding twice"),
        (Target, vec![], "exactly one owner"),
        (Target, vec![x, x], "exactly one owner"),
        (Initialized, vec![x], "only the access"),
    ] {
        let mut bad = body(&program, "main").clone();
        let claim = bad
            .blocks
            .iter_mut()
            .flat_map(|(_, b)| &mut b.operations)
            .find_map(|op| op.assumptions.first_mut())
            .unwrap();
        claim.kind = kind;
        claim.anchors = anchors.into_boxed_slice();
        let issues = verifier.verify_body(&bad);
        assert!(
            issues.iter().any(|d| d.message.contains(message)),
            "{issues:?}"
        );
    }
}
