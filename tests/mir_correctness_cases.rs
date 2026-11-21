//! Regression tests for confirmed MIR correctness fixes.

mod support;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{
    check_main, compile_mir_test_source, execute_checked, CheckedProgram, CompiledProgram,
};
use some_lang::mir::body::BodyKind;
use some_lang::mir::{BinaryOp, Operand};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};
use support::mir_builder::ProgramBuilder;

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text)
        .unwrap_or_else(|diagnostics| panic!("expected a compiled program: {diagnostics:?}"))
}

fn run(name: &str, text: &str) -> Vec<u8> {
    let program = compile(name, text);
    let checked: CheckedProgram = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program: {diagnostics:?}"));
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Returned { output, .. } => output,
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn errors(name: &str, text: &str) -> Vec<String> {
    compile_mir_test_source(name, text)
        .err()
        .expect("expected source diagnostics")
        .into_iter()
        .flat_map(|diagnostic| std::iter::once(diagnostic.message).chain(diagnostic.notes))
        .collect()
}

fn assert_runs(name: &str, text: &str, expected: &[u8]) {
    assert_eq!(run(name, text), expected, "{name}");
}

#[test]
fn breaking_out_of_a_scope_drops_partially_initialized_reference_fields() {
    assert_runs(
        "partial_record_break.lang",
        r#"
        struct Holder { r: &i64; }
        fn main() -> void {
            let @x = 1;
            while (true) {
                let @h: Holder;
                h.r = &x;
                print_i64(*h.r);
                break;
            }
            x = 2;
            print_i64(x);
        }
    "#,
        b"12",
    );
}

#[test]
fn aggregate_construction_and_reference_copies_order_holder_cleanup() {
    assert_runs(
        "aggregate_holder_cleanup.lang",
        r#"
        struct Holder { r: &i64; }
        fn main() -> void {
            let @h: Holder;
            let @s: &i64;
            let x = 1;
            let r = &x;
            s = r;
            h = Holder { r: s };
            print_i64(*h.r);
        }
    "#,
        b"1",
    );
}

#[test]
fn returning_an_aggregate_preserves_its_reborrowed_parameter() {
    assert_runs(
        "returned_reborrow.lang",
        r#"
        struct Holder { r: &mut i64; }
        fn hold(p: &mut i64) -> Holder { Holder { r: &mut *p } }
        fn main() -> void {
            let @x = 1;
            let @h = hold(&mut x);
            *h.r = 2;
            drop h;
            print_i64(x);
        }
    "#,
        b"2",
    );
}

#[test]
fn closure_literal_can_be_called_without_a_binding() {
    assert_runs(
        "immediate_closure_call.lang",
        "fn main() -> void { print_i64((|x: i64| x + 1)(3)); }",
        b"4",
    );
}

#[test]
fn empty_match_exhausts_an_enum_without_variants() {
    assert_runs(
        "empty_enum_match.lang",
        "enum Empty {} fn f(v: Empty) -> i64 { match (v) {} } fn main() -> void {}",
        b"",
    );
}

#[test]
fn deferred_field_assignment_writes_the_projected_field() {
    assert_runs(
        "deferred_field_assign_call.lang",
        "struct I { a: i64; }\n\
         struct O { inner: I; }\n\
         fn id<T>(x: T) -> T { move x }\n\
         fn main() -> void {\n\
             let @o = id(O { inner: I { a: 1 } });\n\
             o.inner = I { a: 5 };\n\
             print_i64(o.inner.a);\n\
             print(\"\\n\");\n\
         }\n",
        b"5\n",
    );
}

#[test]
fn boolean_equality_of_inferred_bool_locals_uses_branch_form() {
    assert_runs(
        "let_booleq.lang",
        "fn main() -> void {\n\
             let t = (true, true);\n\
             let (x, y) = t;\n\
             print_i64(if (x == y) { 1 } else { 0 });\n\
             print(\"\\n\");\n\
         }\n",
        b"1\n",
    );
}

#[test]
fn invalid_struct_patterns_report_diagnostics_instead_of_panicking() {
    for (name, text) in [
        (
            "struct_pat_unknown.lang",
            "struct S { a: i64; b: i64; }\n\
             fn main() -> void {\n\
                 let s = S { a: 1, b: 2 };\n\
                 match (s) { S { a: x, b: _, c: _ } => { print_i64(x); }, _ => { }, }\n\
             }\n",
        ),
        (
            "struct_pat_dup.lang",
            "struct S { a: i64; b: i64; }\n\
             fn main() -> void {\n\
                 let s = S { a: 1, b: 2 };\n\
                 match (s) { S { a: _, a: _, b: _ } => { }, _ => { }, }\n\
             }\n",
        ),
        (
            "enum_as_struct_pat.lang",
            "enum E { A }\n\
             fn main() -> void {\n\
                 let e = E::A;\n\
                 match (e) { E { x: _ } => { }, _ => { }, }\n\
             }\n",
        ),
    ] {
        let diagnostics = errors(name, text);
        assert!(!diagnostics.is_empty(), "{name} produced no diagnostic");
    }
}

#[test]
fn escaping_reference_from_call_is_dropped_before_the_lender() {
    assert_runs(
        "auto_deref_call_read2.lang",
        "fn get(r: &mut [i64]) -> &mut [i64] { &mut *r }\n\
         fn main() -> void {\n\
             let @a: [i64; 2] = [1, 2];\n\
             print_i64(get(&mut a[..])[0]);\n\
             print(\"\\n\");\n\
         }\n",
        b"1\n",
    );
}

#[test]
fn verifier_rejects_a_reachable_unreachable_terminator() {
    let mut builder = ProgramBuilder::new();
    let unit = builder.void_type();
    let signature = builder.register_signature(Vec::new(), unit, BodyKind::Function);
    builder.build_body(signature, BodyKind::Function, |body| {
        body.return_local(unit, body.root_scope());
        body.block();
        body.unreachable();
    });
    assert!(builder.finish().verify().iter().any(|d| d
        .message
        .contains("reachable control flow ends in Unreachable")));
}

#[test]
fn verifier_rejects_a_boolean_in_an_integer_tuple_field() {
    let mut builder = ProgramBuilder::new();
    let integer = builder.integer_type(some_lang::types::IntType::I64);
    let tuple = builder.tuple_type(vec![integer]);
    let boolean = builder.bool_type();
    let signature = builder.register_signature(Vec::new(), tuple, BodyKind::Function);
    builder.build_body(signature, BodyKind::Function, |body| {
        let scope = body.root_scope();
        let result = body.return_local(tuple, scope);
        let place = body.direct_place(result);
        let field = body.binding(boolean, scope);
        body.block();
        body.emit_construct(
            some_lang::mir::AggregateKind::Tuple(vec![integer]),
            vec![Operand::Local(field)],
            place,
        );
        body.return_();
    });
    assert!(builder
        .finish()
        .verify()
        .iter()
        .any(|d| d.message.contains("aggregate fields do not match")));
}

#[test]
fn verifier_rejects_boolean_binary_equality_and_store_mismatch() {
    let mut builder = ProgramBuilder::new();
    let bool_ty = builder.bool_type();
    let signature = builder.register_signature(Vec::new(), bool_ty, BodyKind::Function);
    builder.build_body(signature, BodyKind::Function, |body| {
        let scope = body.root_scope();
        let return_local = body.return_local(bool_ty, scope);
        let return_place = body.direct_place(return_local);
        body.block();
        let left = body.binding(bool_ty, scope);
        let right = body.binding(bool_ty, scope);
        body.emit_binary(
            BinaryOp::Eq,
            Operand::Local(left),
            Operand::Local(right),
            return_place,
        );
        body.return_();
    });
    let program = builder.finish();
    let diagnostics = program.verify();
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("Boolean equality")),
        "{diagnostics:?}"
    );

    let mut builder = ProgramBuilder::new();
    let i64_ty = builder.integer_type(some_lang::types::IntType::I64);
    let void_ty = builder.void_type();
    let bool_ty = builder.bool_type();
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    builder.build_body(signature, BodyKind::Function, |body| {
        let scope = body.root_scope();
        body.return_local(void_ty, scope);
        body.block();
        let destination = body.binding(i64_ty, scope);
        let boolean = body.binding(bool_ty, scope);
        body.emit_store(destination, Operand::Local(boolean));
        body.return_();
    });
    let program = builder.finish();
    let diagnostics = program.verify();
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("Store operand type")),
        "{diagnostics:?}"
    );
}

#[test]
fn partial_pattern_failure_does_not_leak_moves_or_borrows() {
    assert_runs(
        "pat_partial_fail.lang",
        "fn main() -> void {\n\
             let t = (1, 6);\n\
             let r = match (t) { (x, 5) => x, (y, _) => y, };\n\
             print_i64(r);\n\
             print(\"\\n\");\n\
         }\n",
        b"1\n",
    );
    assert_runs(
        "pat_partial_ref.lang",
        "fn main() -> void {\n\
             let @t = (1, 6);\n\
             match (&mut t) { (v, 5) => { *v = 9; }, _ => { }, }\n\
             print_i64(t.0);\n\
             print(\"\\n\");\n\
         }\n",
        b"1\n",
    );
}

#[test]
fn return_cleanup_orders_a_holder_before_its_lender() {
    assert_runs(
        "cleanup_order_ref.lang",
        "fn f() -> void {\n\
             let @r: &i64;\n\
             let @x: i64 = 5;\n\
             r = &x;\n\
             print_i64(*r);\n\
             print(\"\\n\");\n\
         }\n\
         fn main() -> void { f(); }\n",
        b"5\n",
    );
}

#[test]
fn unannotated_void_if_and_match_bindings_are_accepted() {
    assert_runs(
        "void_if_unannot.lang",
        "fn main() -> void {\n\
             let x = if (true) { } else { };\n\
             print(\"ok\\n\");\n\
         }\n",
        b"ok\n",
    );
    assert_runs(
        "void_match_unannot.lang",
        "fn main() -> void {\n\
             let x = match (true) { true => { }, false => { }, };\n\
             print(\"ok\\n\");\n\
         }\n",
        b"ok\n",
    );
}

#[test]
fn escaping_string_literals_keep_program_lifetime_storage() {
    assert_runs(
        "str_if.lang",
        "fn choose(b: bool) -> &[u8] { if (b) { \"abc\" } else { \"xyz\" } }\n\
         fn main() -> void { print(choose(true)); print(\"\\n\"); }\n",
        b"abc\n",
    );
    assert_runs(
        "str_match.lang",
        "fn choose(b: bool) -> &[u8] {\n\
             match (b) { true => \"abc\", false => \"xyz\", }\n\
         }\n\
         fn main() -> void { print(choose(true)); print(\"\\n\"); }\n",
        b"abc\n",
    );
    assert_runs(
        "str_block.lang",
        "fn choose(b: bool) -> &[u8] { { if (b) { \"abc\" } else { \"xyz\" } } }\n\
         fn main() -> void { print(choose(true)); print(\"\\n\"); }\n",
        b"abc\n",
    );
    assert_runs(
        "str_let.lang",
        "fn choose(b: bool) -> &[u8] {\n\
             let x = if (b) { \"abc\" } else { \"xyz\" };\n\
             x\n\
         }\n\
         fn main() -> void { print(choose(true)); print(\"\\n\"); }\n",
        b"abc\n",
    );
    assert_runs(
        "str_moveret.lang",
        "fn choose() -> &[u8] { let x = \"abc\"; move x }\n\
         fn main() -> void { print(choose()); print(\"\\n\"); }\n",
        b"abc\n",
    );
    assert_runs(
        "str_closure.lang",
        "fn main() -> void {\n\
             let f: fn() -> &[u8] = || \"abc\";\n\
             print(f());\n\
             print(\"\\n\");\n\
         }\n",
        b"abc\n",
    );
}

#[test]
fn string_indexing_and_iteration_keep_array_provenance() {
    assert_runs(
        "string_index.lang",
        "fn main() -> void { let s: &[u8] = \"abc\"; print_i64(s[0] as i64); }\n",
        b"97",
    );
    assert_runs(
        "string_for.lang",
        "fn main() -> void { for (b in \"abc\") { print_i64(*b as i64); } }\n",
        b"979899",
    );
}

#[test]
fn unit_let_patterns_require_a_void_initializer() {
    for (name, text) in [
        ("letunit_i64.lang", "fn main() -> void { let () = 5; }\n"),
        (
            "letunit_box.lang",
            "fn main() -> void { let () = boxed(5); }\n",
        ),
        (
            "let_nested_unit.lang",
            "fn main() -> void { let ((),) = (5,); }\n",
        ),
    ] {
        let diagnostics = errors(name, text);
        assert!(
            diagnostics
                .iter()
                .any(|message| message.contains("tuple pattern")),
            "{name}: {diagnostics:?}"
        );
    }
}

#[test]
fn drop_of_deferred_field_keeps_the_base_initialized() {
    assert_runs(
        "drop_deferred_field.lang",
        "struct R { a: i64; r: &i64; }\n\
         fn main() -> void {\n\
             let @x0: i64 = 5;\n\
             let t = (R { a: 1, r: &x0 },);\n\
             let (@x,) = t;\n\
             drop x.a;\n\
             print_i64(*x.r);\n\
             print(\"\\n\");\n\
         }\n",
        b"5\n",
    );
}

#[test]
fn generic_never_result_is_recognized_as_diverging() {
    let program = compile(
        "generic_never.lang",
        "fn g<T>() -> T { abort() }\n\
         fn f() -> never { g() }\n\
         fn main() -> void { print(\"before\\n\"); f(); }\n",
    );
    let checked =
        check_main(program, &AnalysisLimits::default()).expect("generic never should be accepted");
    match execute_checked(&checked, ExecutionLimits::unlimited()) {
        ExecutionOutcome::Aborted { .. } => {}
        other => panic!("expected abort, got {other:?}"),
    }
}

#[test]
fn duplicate_literal_patterns_compare_values_not_spellings() {
    for (name, text) in [
        (
            "dup_hex.lang",
            "fn main() -> void {\n\
                 let x: i64 = 255;\n\
                 match (x) { 0xff => 1, 255 => 2, _ => 3, };\n\
             }\n",
        ),
        (
            "dup_hex16.lang",
            "fn main() -> void {\n\
                 let x: i64 = 16;\n\
                 match (x) { 16 => 1, 0x10 => 2, _ => 3, };\n\
             }\n",
        ),
        (
            "dup_float.lang",
            "fn main() -> void {\n\
                 let x: f64 = 1.0;\n\
                 match (x) { 1.0 => 1, 1.00 => 2, _ => 3, };\n\
             }\n",
        ),
    ] {
        let diagnostics = errors(name, text);
        assert!(
            diagnostics
                .iter()
                .any(|message| message.contains("unreachable match arm")),
            "{name}: {diagnostics:?}"
        );
    }
}

#[test]
fn unresolved_type_note_does_not_leak_internal_ids() {
    let diagnostics = errors(
        "leak.lang",
        "fn main() -> void { let x = make(); }\nfn make<T>() -> T { abort() }\n",
    );
    let rendered = diagnostics.join("\n");
    assert!(!rendered.contains("TypeVarId"), "{rendered}");
    assert!(rendered.contains("explicit type annotation"), "{rendered}");
}

#[test]
fn standalone_slice_annotation_is_rejected() {
    let diagnostics = errors(
        "slice_local2.lang",
        "fn main() -> void { let @x: [i64]; print_i64(1); }\n",
    );
    assert!(
        diagnostics
            .iter()
            .any(|message| message.contains("slice type must appear behind a reference")),
        "{diagnostics:?}"
    );
}

#[test]
fn writes_through_reference_fields_of_immutable_bindings_are_allowed() {
    assert_runs(
        "autoderef_field_write.lang",
        "struct S { r: &mut [i64]; }\n\
         fn bump(p: &mut i64) -> void { *p = *p + 1; }\n\
         fn main() -> void {\n\
             let @a: [i64; 2] = [1, 2];\n\
             let s = S { r: &mut a[..] };\n\
             s.r[0] = 9;\n\
             bump(&mut s.r[1]);\n\
             print_i64(s.r[0]);\n\
             print_i64(s.r[1]);\n\
             print(\"\\n\");\n\
         }\n",
        b"93\n",
    );
}

#[test]
fn immutable_owned_index_writes_are_still_rejected() {
    let diagnostics = errors(
        "immutable_index_write.lang",
        "fn main() -> void {\n\
             let a: [i64; 2] = [1, 2];\n\
             a[0] = 9;\n\
             print_i64(a[0]);\n\
         }\n",
    );
    assert!(
        diagnostics
            .iter()
            .any(|message| message.contains("immutable binding")),
        "{diagnostics:?}"
    );
}

#[test]
fn inline_arrays_of_tuples_preserve_callable_element_types() {
    assert_runs(
        "inline_arrays_of_tuples_preserve_callable_element_types.lang",
        r#"fn main() -> void {
    let a: [(fn(i64) -> i64, i64); 1] = [(|x: i64| x + 1, 5)];
    print_i64(a[0].0(10) + a[0].1);
    print("\n");
}"#,
        b"16\n",
    );
}

#[test]
fn short_circuit_skips_a_diverging_right_operand() {
    assert_runs(
        "short_circuit_skips_a_diverging_right_operand.lang",
        r#"fn main() -> void {
    let x = false && abort();
    print("after\n");
}"#,
        b"after\n",
    );
}

#[test]
fn a_string_literal_in_a_record_can_be_indexed() {
    assert_runs(
        "a_string_literal_in_a_record_can_be_indexed.lang",
        r#"struct S { s: &[u8]; }
fn main() -> void {
    let x = S { s: "hello" };
    print_i64(x.s[1] as i64);
}"#,
        b"101",
    );
}

#[test]
fn a_string_literal_in_an_array_can_be_indexed() {
    assert_runs(
        "a_string_literal_in_an_array_can_be_indexed.lang",
        r#"fn main() -> void {
    let a = ["ab", "cd"];
    print_i64(a[0][1] as i64);
}"#,
        b"98",
    );
}

#[test]
fn a_returned_string_literal_can_be_sliced() {
    assert_runs(
        "a_returned_string_literal_can_be_sliced.lang",
        r#"fn f() -> &[u8] { "abcdef" }
fn main() -> void {
    let s = f();
    print(&s[2..4]);
}"#,
        b"cd",
    );
}
