use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{
    build_runtime_program, check_main, compile_source, execute_checked, CompiledProgram,
};
use some_lang::mir::{OperationKind, TerminatorKind};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;

fn both_backends(program: CompiledProgram) {
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let result = execute_checked(&checked, ExecutionLimits::unlimited());
    assert!(
        matches!(result, ExecutionOutcome::Returned { .. }),
        "{result:?}"
    );
    #[cfg(feature = "native")]
    for optimized in [false, true] {
        let output = native::run(&checked, optimized).unwrap();
        assert!(output.status.success(), "{output:?}");
    }
}

#[test]
fn byte_append_copies_exact_views_and_reuses_cleared_storage() {
    let program = compile_source(
        "byte_append.lang",
        r#"
        import /bytes as bytes;

        fn main() -> void {
            let @out: Array<u8> = [9, 8, 7];
            let @input: [u8; 7] = [1, 0, 2, 3, 4, 255, 5];
            bytes::append(&mut out, &input[1..6]);
            input[3] = 42;
            bytes::append(&mut out, "");
            push(&mut out, 6);
            let check: [u8; 9] = [9, 8, 7, 0, 2, 3, 4, 255, 6];
            if (!bytes::equal(&out[..], &check[..])) { abort(); }
            clear(&mut out);
            bytes::append(&mut out, "abcd");
            bytes::append(&mut out, "efghij");
            if (!bytes::equal(&out[..], "abcdefghij")) { abort(); }
        }
        "#,
    )
    .unwrap();
    both_backends(program);
}

#[test]
fn concrete_layout_survives_vacancy_and_generic_calls() {
    let program = compile_source(
        "layouts.lang",
        r#"
        import /unwrap;
        struct Point { x: i64; }
        struct Slot<T> { value: T; }
        fn roundtrip<T>(x: T) -> T {
            let @s: Slot<(T, i64)>;
            s.value.0 = move x;
            s.value.1 = 17;
            move s.value.0
        }
        fn make_mapper<T>() -> fn(T) -> T {
            |x: T| {
                let @s: Slot<(T, i64)>;
                s.value.0 = move x;
                s.value.1 = 5;
                move s.value.0
            }
        }
        struct Guard<T> { value: T; }
        drop<T>(g: &mut Guard<T>) {
            let @s: Slot<(T, i64)>;
            s.value.1 = 29;
            if (s.value.1 != 29) { abort(); }
        }
        gen one<T>(x: T) -> T {
            let @s: Slot<(T, i64)>;
            s.value.0 = roundtrip(move x);
            s.value.1 = 17;
            yield move s.value.0;
        }
        fn main() -> void {
            let @s: Slot<Point>;
            s.value.x = 42;
            if (s.value.x != 42) { abort(); }
            let @filled = Slot { value: Point { x: 3 } };
            let old = move filled.value;
            filled.value.x = 5;
            let mapper = make_mapper::<i64>();
            let guard = Guard { value: old.x };
            let @g = one(mapper(old.x));
            drop guard;
            if (next(&mut g).unwrap() + filled.value.x != 8) { abort(); }
        }
    "#,
    )
    .unwrap();
    both_backends(program);
}

#[test]
fn restoration_through_the_exclusive_reference_and_disjoint_writes_are_allowed() {
    let program = compile_source(
        "restore.lang",
        r#"
        struct Point { x: i64; y: i64; }
        struct Slot<T> { value: T; }
        enum Wrapped<T> { V(T) }
        fn main() -> void {
            let @w = Wrapped::V(Slot { value: Point { x: 2, y: 3 } });
            match (&mut w) {
                Wrapped::V(s) => {
                    let p = &mut (*s).value;
                    let old = move *p;
                    (*p).x = old.y;
                    (*p).y = old.x;
                    drop p;
                },
            }
            let @s = Slot { value: Point { x: 2, y: 3 } };
            let x = &s.value.x;
            s.value.y = 5;
            if (*x + s.value.y != 7) { abort(); }
        }
    "#,
    )
    .unwrap();
    both_backends(program);
}

// Hand the checked driver the compact form of a call result assigned to a field.
// The source lowerer normally supplies its own carrier, Drop and Move.
fn projected_parse(source: &str) -> CompiledProgram {
    let mut program = compile_source("projected.lang", source).unwrap();
    let main = program.body_of[&program.entry_main().unwrap().def_id];
    let body = program.bodies.iter_mut().find(|b| b.id == main).unwrap();
    let (call, temp, next) = body
        .iter_blocks()
        .find_map(|(id, block)| {
            let TerminatorKind::Call {
                target: some_lang::mir::CallTarget::Intrinsic(intrinsic),
                destination,
                continuation,
                ..
            } = block.terminator.kind
            else {
                return None;
            };
            (program.definitions.intrinsic(intrinsic)?.intrinsic_kind
                == some_lang::types::prelude::IntrinsicKind::ParseI64)
                .then_some((id, destination, continuation))
        })
        .unwrap();
    let ops = &mut body.blocks[next].operations;
    let [drop, moved, ..] = &ops[..] else {
        panic!("missing result assignment")
    };
    let OperationKind::Move {
        source,
        destination,
    } = moved.kind
    else {
        panic!("expected a move")
    };
    assert_eq!(body.places[source], body.places[temp]);
    assert!(
        matches!(drop.kind, OperationKind::Drop { target, .. } if body.places[target] == body.places[destination])
    );
    ops.drain(..2);
    let TerminatorKind::Call {
        destination: result,
        ..
    } = &mut body.blocks[call].terminator.kind
    else {
        unreachable!()
    };
    *result = destination;
    program
}

#[test]
fn projected_result_uses_the_field_layout_and_can_be_read() {
    for (input, pattern) in [
        (
            "42",
            "Result::Ok(n) => { if (n != 42) { abort(); } }, Result::Err(_) => abort()",
        ),
        ("bad", "Result::Err(_) => {}, Result::Ok(_) => abort()"),
    ] {
        let source = format!(
            r#"
            struct Packet {{ r: Result<i64, ParseError>; other: i64; }}
            fn main() -> void {{
                let @p: Packet;
                p.r = parse_i64("{input}");
                match (move p.r) {{ {pattern}, }}
            }}
        "#
        );
        let program = projected_parse(&source);
        let main = program.body_of[&program.entry_main().unwrap().def_id];
        let runtime = build_runtime_program(&program);
        let result = Machine::new(&runtime, ExecutionLimits::unlimited()).execute(main);
        assert!(
            matches!(result, ExecutionOutcome::Returned { .. }),
            "{result:?}"
        );
        both_backends(program);
    }
}

#[test]
fn projected_result_preserves_outstanding_loans_and_sibling_vacancy() {
    for source in [
        r#"struct Packet { r: Result<i64, ParseError>; other: i64; }
           fn main() -> void {
               let @p = Packet { r: Result::Ok(1), other: 2 };
               let loan = &p.r;
               p.r = parse_i64("42");
               drop loan;
           }"#,
        r#"struct Packet { r: Result<i64, ParseError>; other: i64; }
           fn main() -> void {
               let @p: Packet;
               p.r = parse_i64("42");
               if (p.other == 7) { abort(); }
           }"#,
    ] {
        let program = projected_parse(source);
        let errors = check_main(program, &AnalysisLimits::default())
            .expect_err("expected a capability rejection");
        assert!(
            errors
                .iter()
                .any(|e| matches!(e.code, some_lang::diagnostic::DiagnosticCode::Capability(_))),
            "{errors:?}"
        );
    }
}

#[test]
fn rebuilding_generic_storage_preserves_vacancy_and_exclusive_authority() {
    let prefix = "struct Point { x: i64; y: i64; } struct Slot<T> { value: T; }";
    for main in [
        "fn main() -> void { let @s: Slot<Point>; s.value.x = 1; if (s.value.y == 7) { abort(); } }",
        "fn main() -> void {
            let @s = Slot { value: Point { x: 2, y: 3 } };
            let r = &mut s.value;
            let prior = move *r;
            s.value.x = 5;
            *r = move prior;
        }",
    ] {
        let program = compile_source("vacancy.lang", &format!("{prefix} {main}")).unwrap();
        let main = program.body_of[&program.entry_main().unwrap().def_id];
        let runtime = build_runtime_program(&program);
        let result = Machine::new(&runtime, ExecutionLimits::unlimited()).execute(main);
        assert!(matches!(result, ExecutionOutcome::ResourceViolation { .. }), "{result:?}");
        let errors = check_main(program, &AnalysisLimits::default()).expect_err("expected a capability rejection");
        assert!(errors.iter().any(|error| matches!(error.code, some_lang::diagnostic::DiagnosticCode::Capability(_))), "{errors:?}");
    }
}
