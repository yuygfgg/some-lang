//! Regression tests for the confirmed special-case analysis audit defects.
//!
//! Every unsafe repro must fail capability analysis. Valid companions must check
//! and execute normally; no accepted program may reach a concrete resource
//! violation at runtime.

#[path = "support/program.rs"]
pub mod program;
mod support;

use std::collections::BTreeSet;

use some_lang::analysis::{
    definitely_full, may_overlap, root_region, transfer_operation, AbstractState, BaseState,
    CardinalityClass, ContextShape, FamilyMemberKey, FieldStep, InitAlternative, MayFact,
    MissingReason, MustFact, Overlap, PartitionKey,
};
use some_lang::diagnostic::Diagnostic;
use some_lang::driver::{check_main, compile_source, CheckedProgram};
use some_lang::ids::{BlockId, ImplementationId, LocalId, ProgramPoint, SlotId, StorageRoleId};
use some_lang::mir::{BodyKind, CleanupReason, TypedBody};
use some_lang::types::IntType;

use program::{compile, run as accepts_and_runs};
use support::mir_builder::ProgramBuilder;

fn checked(name: &str, source: &str) -> CheckedProgram {
    let program = compile(name, source);
    check_main(program, &some_lang::analysis::AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected `{name}` to check, got {diagnostics:?}"))
}

fn rejects(name: &str, source: &str) -> Vec<Diagnostic> {
    let program = match compile_source(name, source) {
        Ok(program) => program,
        Err(diagnostics) => {
            program::assert_capability(name, &diagnostics);
            return diagnostics;
        }
    };
    let diagnostics = check_main(program, &some_lang::analysis::AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    program::assert_capability(name, &diagnostics);
    diagnostics
}

#[test]
fn mutable_parameter_is_not_a_global_constant() {
    // A literal written on one path must not make a mutable parameter
    // globally constant. The second branch moves s.a twice if accepted.
    rejects(
        "audit_f1_mutable_bool_param.lang",
        "import /fmt/raw as out;\n\
         struct S { a: i64; }\n\
         fn f(@flag: bool, @cond: bool, @s: S) -> i64 {\n\
             if (cond) { flag = true; }\n\
             if (flag) { let x = move s.a; 1 }\n\
             else { let x = move s.a; let y = move s.a; 2 }\n\
         }\n\
         fn main() -> void { let s = S { a: 1 }; out::write_i64(f(false, false, move s)); }\n",
    );

    // A parameter used as an index may be reassigned on one path; the other
    // path still carries an arbitrary caller index.
    rejects(
        "audit_f1_mutable_index_param.lang",
        "fn f(@i: usize, @cond: bool) -> void {\n\
             let @a: Array<i64> = [1, 2, 3];\n\
             if (cond) { i = 0; }\n\
             let x = move a[1];\n\
             drop x;\n\
             let y = remove(&mut a, i);\n\
             drop y;\n\
             drop a;\n\
         }\n\
         fn main() -> void { f(1, false); }\n",
    );
}

#[test]
fn replacing_an_enum_through_an_alias_discards_the_old_payload_evidence() {
    for mutation in [
        "let p = &mut e; *p = E::Empty; drop p;",
        "change(&mut e);",
        "let @f = || with (p = &mut e) { *p = E::Empty; }; f(); drop f;",
        "let hook = Reset { p: &mut e }; drop hook;",
        "let @g = reset(&mut e); let _ = next(&mut g); drop g;",
    ] {
        let source = format!(
            r#"
            import /fmt/raw as out;
            enum E {{ Value(i64), Empty }}
            struct Reset {{ p: &mut E; }}
            drop(s: &mut Reset) {{ *(*s).p = E::Empty; }}
            fn change(p: &mut E) -> void {{ *p = E::Empty; }}
            gen reset(p: &mut E) -> i64 {{ *p = E::Empty; yield 1; }}
            fn main() -> void {{
                let @e = E::Value(3);
                {mutation}
                let x = 7;
                let r = &x;
                match (e) {{ E::Empty => {{ drop x; }}, _ => {{}}, }}
                out::write_i64(*r);
            }}
            "#
        );
        rejects("changed_enum.lang", &source);
        assert_eq!(
            accepts_and_runs(
                "read_enum.lang",
                &source.replace("drop x;", "out::write_bytes(\"E\");")
            ),
            b"E7"
        );
    }
}

#[test]
fn resume_updates_external_conditions_and_preserves_possible_reference_holders() {
    let source = r#"
        import /fmt/raw as out;
        enum Value { Empty, Held(&i64) }
        gen set(slot: &mut Value, changed: &mut bool, x: &i64) -> i64 {
            if (*x > 0) { *slot = Value::Held(x); }
            *changed = true;
            yield 1;
        }
        fn main() -> void {
            let x = 7;
            let @slot = Value::Empty;
            let @changed = false;
            let @g = set(&mut slot, &mut changed, &x);
            let _ = next(&mut g);
            drop g;
            if (changed) { out::write_bytes("Y"); }
        }
    "#;
    assert_eq!(accepts_and_runs("resumed.lang", source), b"Y");
    for check in ["drop x;", "if (changed) { drop x; }"] {
        rejects(
            "installed_reference.lang",
            &source.replace("if (changed) { out::write_bytes(\"Y\"); }", check),
        );
    }
}

#[test]
fn changing_container_elements_invalidates_prior_tag_and_payload_evidence() {
    for (initial, edit, bad) in [
        (
            "Option::None",
            "a[i] = Option::Some(&n);",
            "Option::Some(_)",
        ),
        (
            "Option::None",
            "push(&mut a, Option::Some(&n));",
            "Option::Some(_)",
        ),
        (
            "Option::None",
            "clear(&mut a); push(&mut a, Option::Some(&n));",
            "Option::Some(_)",
        ),
        ("Option::Some(&n)", "a[i] = Option::None;", "Option::None"),
        ("Option::Some(&n)", "empty(&mut a[1]);", "Option::None"),
        (
            "Option::Some(&n)",
            "let @f = || with (p = &mut a) { (*p)[1] = Option::None; }; f(); drop f;",
            "Option::None",
        ),
    ] {
        let source = format!(
            r#"
            import /fmt/raw as out;
            fn empty(p: &mut Option<&i64>) -> void {{ *p = Option::None; }}
            fn test(i: usize) -> void {{
                let n = 7;
                let @a: Array<Option<&i64>> = [{initial}, {initial}];
                {edit}
                let h = 4;
                let held = &h;
                for (v in &a[..]) {{
                    match (*v) {{ {bad} => {{ drop h; }}, _ => {{}}, }}
                }}
                out::write_i64(*held);
            }}
            fn main() -> void {{ test(1); }}
            "#
        );
        rejects("changed_array.lang", &source);
        assert_eq!(
            accepts_and_runs(
                "read_array.lang",
                &source.replace("drop h;", "out::write_bytes(\"!\");")
            ),
            b"!4"
        );
    }
    rejects(
        "changed_box.lang",
        r#"
        import /fmt/raw as out;
        fn main() -> void {
            let n = 3;
            let @b: Box<Option<&i64>> = boxed(Option::None);
            *b = Option::Some(&n);
            let h = 4;
            let r = &h;
            match (*b) { Option::Some(_) => { drop h; }, Option::None => {}, }
            out::write_i64(*r);
        }
        "#,
    );
}

#[test]
fn dropping_a_vacant_declaration_is_distinct_from_dropping_a_tagged_value_twice() {
    let declarations = r#"
        let @unused: Option<Box<i64>>;
        drop unused;
        let none: Option<&i64> = Option::None;
        let some = Option::Some(boxed(3));
        let item: Box<Option<&i64>> = boxed(Option::None);
        let list: Array<Option<&i64>> = [Option::None];
        drop none; drop some; drop item; drop list;
    "#;
    let source = |extra: &str| format!("fn main() -> void {{ {declarations} {extra} }}");
    assert!(accepts_and_runs("vacant_enum.lang", &source("")).is_empty());
    for name in ["none", "some", "item", "list"] {
        rejects("repeated_drop.lang", &source(&format!("drop {name};")));
    }
}

#[test]
fn exclusive_helper_mutation_replaces_caller_element_facts() {
    rejects(
        "audit_f2_helper_punch.lang",
        "fn punch(a: &mut Array<i64>) -> void {\n\
             let x = move a[0];\n\
             drop x;\n\
         }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2];\n\
             punch(&mut a);\n\
             let x = move a[0];\n\
             drop x;\n\
             drop a;\n\
         }\n",
    );
    rejects(
        "audit_f2_helper_clear.lang",
        "fn wipe(a: &mut Array<i64>) -> void { clear(a); }\n\
         fn main() -> void {\n\
             let @a: Array<i64> = [1, 2];\n\
             wipe(&mut a);\n\
             let x = move a[0];\n\
             drop x;\n\
             drop a;\n\
         }\n",
    );

    // A helper that only updates declared fields keeps the sibling fields
    // usable: child replacement is precise, not blanket invalidation.
    accepts_and_runs(
        "audit_f2_helper_field_update.lang",
        "import /fmt/raw as out;\n\
         struct P { x: i64; y: i64; }\n\
         fn set_x(p: &mut P, value: i64) -> void { (*p).x = value; }\n\
         fn main() -> void {\n\
             let @p = P { x: 1, y: 2 };\n\
             set_x(&mut p, 5);\n\
             out::write_i64(p.x + p.y);\n\
         }\n",
    );
}

#[test]
fn recombination_requires_a_source_instance_witness() {
    // Two helper-returned matrices share the constructor call-site port but are
    // distinct source instances.
    rejects(
        "audit_f3_distinct_matrix_sources.lang",
        "fn make(value: i64) -> Matrix<i64> { matrix_from_values(1, 1, [value]) }\n\
         fn view(m: &mut Matrix<i64>) -> RowView<i64> { matrix_rows(m) }\n\
         fn main() -> void {\n\
             let @left = make(1);\n\
             let @right = make(2);\n\
             let a: RowView<i64> = view(&mut left);\n\
             let b: RowView<i64> = view(&mut right);\n\
             let @whole = recombine_rows(move a, move b);\n\
             drop whole;\n\
         }\n",
    );

    // A complete split of one matrix remains recombineable directly and across
    // a helper boundary.
    assert_eq!(
        accepts_and_runs(
            "audit_f3_same_source_recombine.lang",
            "import /fmt/raw as out;\n\
             fn join_row_parts<T>(a: RowView<T>, b: RowView<T>) -> RowView<T> {\n\
                 recombine_rows(move a, move b)\n\
             }\n\
             fn main() -> void {\n\
                 let @m: Matrix<i64> = matrix_from_values(4, 1, [1, 2, 3, 4]);\n\
                 let v = matrix_rows(&mut m);\n\
                 let (a, b) = split_rows(move v, 2);\n\
                 let @whole = join_row_parts(move a, move b);\n\
                 out::write_i64(row_count(&whole) as i64);\n\
                 drop whole;\n\
             }\n",
        ),
        b"4",
    );
}

#[test]
fn overlap_does_not_bridge_slot_ids_to_storage_roles() {
    let key = PartitionKey::empty();
    let slot = |raw| SlotId::from_u32(raw);
    let storage = |raw| StorageRoleId::from_u32(raw);
    let separate = AbstractState::single(
        key.clone(),
        BaseState::reachable(
            BTreeSet::new(),
            [MustFact::separate(slot(1), slot(2))].into_iter().collect(),
        ),
    );
    assert!(matches!(
        may_overlap(&separate, storage(2), storage(1)),
        Overlap::Unknown(MissingReason::NoSeparationOrAlias { .. })
    ));

    let alias = AbstractState::single(
        key,
        BaseState::reachable(
            [MayFact::may_alias(storage(1), storage(2))]
                .into_iter()
                .collect(),
            BTreeSet::new(),
        ),
    );
    assert!(matches!(
        may_overlap(&alias, storage(1), storage(2)),
        Overlap::Possible(_)
    ));
}

#[test]
fn may_abort_covers_aborting_matrix_intrinsics() {
    for (name, source) in [
        (
            "audit_f5_matrix_dimensions.lang",
            "fn main() -> void {\n\
                 let @m = matrix_from_values(2, 2, [1, 2, 3]);\n\
                 drop m;\n\
             }\n",
        ),
        (
            "audit_f5_split_rows_bounds.lang",
            "fn main() -> void {\n\
                 let @m = matrix_from_values(1, 1, [1]);\n\
                 let v = matrix_rows(&mut m);\n\
                 let (a, b) = split_rows(move v, 5);\n\
                 drop a;\n\
                 drop b;\n\
                 drop m;\n\
             }\n",
        ),
        (
            "audit_f5_element_mut_bounds.lang",
            "fn main() -> void {\n\
                 let @m = matrix_from_values(1, 1, [1]);\n\
                 let @v = matrix_rows(&mut m);\n\
                 let cell = element_mut(&mut v, 5, 0);\n\
                 drop cell;\n\
                 drop v;\n\
                 drop m;\n\
             }\n",
        ),
    ] {
        let checked = checked(name, source);
        assert!(
            checked.report.analysis.may_abort,
            "`{name}` can abort at runtime and must be marked may-abort"
        );
    }
}

#[test]
fn generic_generator_instantiations_do_not_share_suspensions() {
    assert_eq!(
        accepts_and_runs(
            "audit_f5_generic_generator.lang",
            "import /fmt/raw as out;\n\
             gen identity<T>(value: T) -> T { yield move value; }\n\
             fn use_i64() -> void {\n\
                 let @g = identity(7);\n\
                 match (next(&mut g)) { Option::Some(v) => { out::write_i64(v); }, Option::None => { out::write_i64(-1); } }\n\
             }\n\
             fn use_bool() -> void {\n\
                 let @g = identity(true);\n\
                 match (next(&mut g)) { Option::Some(v) => { if (v) { out::write_i64(1); } else { out::write_i64(0); } }, Option::None => { out::write_i64(-1); } }\n\
             }\n\
             fn main() -> void { use_i64(); use_bool(); }\n",
        ),
        b"71",
    );
}

#[test]
fn assignment_overwrite_drops_stale_non_loan_may_facts() {
    let mut builder = ProgramBuilder::new();
    let void_ty = builder.void_type();
    let i64_ty = builder.integer_type(IntType::I64);
    let signature = builder.register_signature(Vec::new(), void_ty, BodyKind::Function);
    let mut body = builder.body_builder(signature, BodyKind::Function);
    let body_id = body.body_id();
    let scope = body.root_scope();
    let _return_local = body.return_local(void_ty, scope);
    let x = body.binding(i64_ty, scope);
    let x_place = body.direct_place(x);
    let _block = body.block();
    body.emit_storage_live(x);
    body.emit_drop(x_place, CleanupReason::AssignmentOverwrite);
    body.return_();
    let finished = body.finish();
    builder.add_body(finished);

    let shape = ContextShape::builder()
        .place(x_place, SlotId::from_u32(0))
        .direct_local(x, SlotId::from_u32(0))
        .slot_footprint(SlotId::from_u32(0), [StorageRoleId::from_u32(0)])
        .build();
    let program = builder.finish();
    let body: &TypedBody = program.body(body_id).expect("body");

    let state = AbstractState::single(
        PartitionKey::empty(),
        BaseState::reachable(
            [
                MayFact::implementation(SlotId::from_u32(0), ImplementationId::from_u32(3)),
                MayFact::cardinality(SlotId::from_u32(0), CardinalityClass::Zero),
                MayFact::initialization(SlotId::from_u32(0), InitAlternative::Full),
                MayFact::field_initialization(SlotId::from_u32(0), InitAlternative::Vacant),
                MayFact::family_member_moved(SlotId::from_u32(0), FamilyMemberKey::Constant(0)),
                MayFact::cursor_member_moved(SlotId::from_u32(0), LocalId::from_u32(1)),
            ]
            .into_iter()
            .collect(),
            [
                MustFact::full(SlotId::from_u32(0)),
                MustFact::owns(SlotId::from_u32(0)),
                MustFact::can_read(SlotId::from_u32(0)),
                MustFact::can_write(SlotId::from_u32(0)),
            ]
            .into_iter()
            .collect(),
        ),
    );

    let step = transfer_operation(
        &shape,
        body,
        ProgramPoint::new(BlockId::from_u32(0), 1),
        &state,
    );
    assert!(!step.is_bad(), "overwrite drop should succeed: {step:?}");
    let after = step.into_successor().expect("continuing state");
    let base = after.get(&PartitionKey::empty()).expect("partition");
    let may = base.may().expect("reachable may set");
    assert!(!may.contains(&MayFact::implementation(
        SlotId::from_u32(0),
        ImplementationId::from_u32(3)
    )));
    let x = SlotId::from_u32(0);
    assert!(!may.iter().any(|fact| match fact {
        MayFact::Cardinality(slot, _)
        | MayFact::Initialization(slot, _)
        | MayFact::FieldInitialization(slot, _)
        | MayFact::FamilyMemberMoved(slot, _)
        | MayFact::CursorMemberMoved(slot, _) => *slot == x,
        _ => false,
    }));
    assert!(some_lang::analysis::definitely_vacant(&after, SlotId::from_u32(0)).is_guaranteed());
    assert!(!definitely_full(&after, SlotId::from_u32(0)).is_guaranteed());
}

#[test]
fn cleanup_region_includes_environment_and_element_children() {
    let root = SlotId::from_u32(0);
    let env = SlotId::from_u32(1);
    let element = SlotId::from_u32(2);
    let shape = ContextShape::builder()
        .slot_footprint(root, [StorageRoleId::from_u32(0)])
        .env_field_slots(root, [env])
        .field(root, vec![FieldStep::Element(0)], element, None)
        .build();
    let region = root_region(&shape, root);
    assert!(region.contains(&root));
    assert!(region.contains(&env), "closure environment child omitted");
    assert!(region.contains(&element), "element child omitted");
}

#[test]
fn split_rejects_ambiguous_domain_targets() {
    rejects(
        "audit_f11_ambiguous_split_target.lang",
        "fn pick(cond: bool) -> void {\n\
             let @m1 = matrix_from_values(2, 1, [1, 2]);\n\
             let @m2 = matrix_from_values(2, 1, [3, 4]);\n\
             let v = if (cond) { matrix_rows(&mut m1) } else { matrix_rows(&mut m2) };\n\
             let (a, b) = split_rows(move v, 1);\n\
             drop a;\n\
             drop b;\n\
             drop m1;\n\
             drop m2;\n\
         }\n\
         fn main() -> void { pick(true); }\n",
    );
}

#[test]
fn a_slice_write_through_reborrows_keeps_the_callers_array_field_alive() {
    accepts_and_runs(
        "reborrowed_field.lang",
        r#"
struct State { bytes: Array<u8>; }
fn byte() -> u8 { 7 }
fn fill(dst: &mut [u8]) -> void {
    for (i in 0..len(&*dst)) { dst[i] = byte(); }
}
fn relay(dst: &mut [u8]) -> void { fill(&mut *dst); }
fn flush(dst: &mut [u8]) -> void { relay(&mut *dst); }
fn main() -> void {
    let @bytes = array::<u8>();
    for (i in 0..4) { push(&mut bytes, 0); }
    let @s = State { bytes: move bytes };
    flush(&mut s.bytes[..]);
    if (s.bytes[2] != 7) { abort(); }
}
"#,
    );
}

#[test]
fn appending_to_a_borrowed_members_array_preserves_external_loans() {
    let source = r#"
struct Endpoint { actions: Array<&i64>; }
fn extend(endpoints: &mut Array<Endpoint>, n: &i64) -> void {
    for (entry in &mut (*endpoints)[..]) {
        push(&mut (*entry).actions, n);
    }
}
fn main() -> void {
    let @xs = array::<Endpoint>();
    let @n: i64 = 11;
    for (i in 0..2) { push(&mut xs, Endpoint { actions: array::<&i64>() }); }
    extend(&mut xs, &n);
    drop xs;
    n = 7;
}
"#;
    accepts_and_runs("nested_append.lang", source);
    rejects("nested_append_live.lang", &source.replace("drop xs;", ""));
    accepts_and_runs(
        "nested_clear.lang",
        &source.replace(
            "push(&mut (*entry).actions, n);",
            "clear(&mut (*entry).actions);",
        ),
    );
}

#[test]
fn clearing_one_borrowed_row_does_not_release_the_other_rows_loans() {
    let source = r#"
struct Endpoint { actions: Array<&i64>; }
fn empty_first(endpoints: &mut Array<Endpoint>) -> void {
    for (entry in &mut (*endpoints)[..]) {
        clear(&mut (*entry).actions);
        break;
    }
}
fn main() -> void {
    let @n = 11;
    let @xs = [Endpoint { actions: [&n] }, Endpoint { actions: [&n] }];
    empty_first(&mut xs);
    WRITE
    if (len(&xs[0].actions[..]) != 0 || *xs[1].actions[0] != 11) { abort(); }
    drop xs;
    n = 7;
}
"#;
    accepts_and_runs("cleared_row.lang", &source.replace("WRITE", ""));
    rejects("borrowed_neighbor.lang", &source.replace("WRITE", "n = 3;"));
}
