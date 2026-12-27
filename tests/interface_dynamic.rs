use some_lang::analysis::AnalysisLimits;
use some_lang::driver::{check_main, compile_source, execute_checked};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome};

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;

#[path = "interface_dynamic/projection.rs"]
mod projection;

fn expect_output(source: &str, expected: &[u8]) {
    let program = compile_source("views.lang", source).unwrap();
    let checked = check_main(program, &AnalysisLimits::default()).unwrap();
    let outcome = execute_checked(&checked, ExecutionLimits::default());
    assert!(
        matches!(&outcome, ExecutionOutcome::Returned { output, .. } if output == expected),
        "{outcome:?}"
    );
    #[cfg(feature = "native")]
    for optimize in [false, true] {
        let output = native::run(&checked, optimize).unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, expected);
    }
}

const MEASURE: &str = r#"
    interface<T> fn measure(value: &T) -> i64;
    struct Point { x: i64; }
    impl measure(value: &i64) -> i64 { *value }
    impl measure(value: &Point) -> i64 { (*value).x }
"#;

#[test]
fn boxed_interface_owns_each_concrete_payload_and_drops_it_once() {
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
            {MEASURE}
            interface Measured = measure;
            drop(p: &mut Point) {{ out::write_i64((*p).x); }}
            fn erase<T: measure>(x: T) -> Box<dyn Measured> {{ boxed(move x) }}
            fn main() -> void {{
                let first = erase(Point {{ x: 7 }});
                let items: Array<Box<dyn Measured>> = [move first, boxed(9)];
                for (item in &items[..]) {{
                    let v = &**item;
                    out::write_i64(measure(v));
                }}
            }}"#
        ),
        b"797",
    );
}

#[test]
fn indexed_boxed_receivers_support_exclusive_dispatch() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<T> fn bump(x: &mut T) -> i64;
        struct Meter { n: i64; }
        impl bump(x: &mut i64) -> i64 { *x += 1; *x }
        impl bump(x: &mut Meter) -> i64 { (*x).n += 2; (*x).n }
        fn apply(xs: &mut [Box<dyn bump>], index: usize) -> i64 {
            bump(&mut *xs[index])
        }
        fn main() -> void {
            let @xs: Array<Box<dyn bump>> = [boxed(3), boxed(Meter { n: 5 })];
            for (i in 0..len(&xs[..])) {
                out::write_i64(apply(&mut xs[..], i));
                out::write_i64(apply(&mut xs[..], i));
            }
        }
        "#,
        b"4579",
    );
}

#[test]
fn exclusive_dispatch_follows_the_selected_box_payload_across_calls() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<T> fn bump(x: &mut T) -> i64;
        struct Meter { n: i64; }
        impl bump(x: &mut i64) -> i64 { *x += 1; *x }
        impl bump(x: &mut Meter) -> i64 { (*x).n += 2; (*x).n }
        fn consume(@item: Box<dyn bump>) -> i64 { bump(&mut *item) }
        fn main() -> void {
            let xs: Array<Box<dyn bump>> = [boxed(3), boxed(Meter { n: 5 })];
            for (item in move xs) {
                let @v = move item;
                out::write_i64(bump(&mut *v));
                out::write_i64(bump(&mut *v));
            }
            out::write_i64(consume(boxed(1)));
        }
        "#,
        b"45792",
    );
}

#[test]
fn boxed_interface_preserves_loans_in_both_directions() {
    let header = r#"
        interface<T> fn value(v: &T) -> &i64;
        struct Label { n: &i64; }
        impl value(v: &Label) -> &i64 { (*v).n }
        impl value(v: &i64) -> &i64 { v }
    "#;
    for body in [
        "let b: Box<dyn value> = boxed(7); let v = value(&*b); drop b; let _ = *v;",
        "let @x = 7; let b: Box<dyn value> = boxed(Label { n: &x }); x = 8; let _ = value(&*b);",
    ] {
        let source = format!("{header} fn main() -> void {{ {body} }}");
        let program = compile_source("loan.lang", &source).unwrap();
        let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| matches!(e.code, some_lang::diagnostic::DiagnosticCode::Capability(_))),
            "{errors:?}"
        );
    }
}

#[test]
fn boxed_interface_checks_the_exposed_thread_contract() {
    let source = format!(
        r#"import /fmt/raw as out;
        {MEASURE}
        interface Worker = measure + Send;
        fn main() -> void {{
            let b: Box<dyn Worker> = boxed(7);
            let t = spawn(|| with (v = move b) measure(&*v));
            out::write_i64(join(move t));
        }}"#
    );
    expect_output(&source, b"7");
    let local = source.replace("dyn Worker", "dyn measure");
    let program = compile_source("local.lang", &local).unwrap();
    let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains("Send")),
        "{errors:?}"
    );
}

#[test]
fn boxed_interface_requires_a_concrete_payload_at_construction() {
    let header = format!("{MEASURE} interface Measured = measure;");
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
            {header}
            fn main() -> void {{
                let b = boxed(Point {{ x: 6 }});
                let owner: Box<dyn Measured> = boxed(unbox(move b));
                out::write_i64(measure(&*owner));
            }}"#
        ),
        b"6",
    );
    for (body, reason) in [
        (
            "let plain: dyn Measured = 7;",
            "requires a reference or Box",
        ),
        (
            "let b = boxed(7); let e: Box<dyn Measured> = move b;",
            "construct the interface box",
        ),
        (
            "let b: Box<dyn Measured> = boxed(7); let x = *b;",
            "borrow the interface payload",
        ),
        (
            "let b: Box<dyn Measured> = boxed(7); let x = unbox(move b);",
            "borrow the interface payload",
        ),
    ] {
        let source = format!("{header} fn main() -> void {{ {body} }}");
        let errors = compile_source("boxed.lang", &source).unwrap_err();
        assert!(
            errors.iter().any(|e| e.message.contains(reason)),
            "{errors:?}"
        );
    }
}

#[test]
fn borrowed_slice_iteration_preserves_dynamic_element_receivers() {
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
            {MEASURE}
            interface Measured = measure;
            impl measure(value: &bool) -> i64 {{ if (*value) {{ 1 }} else {{ 0 }} }}
            fn total(items: &[&dyn Measured]) -> i64 {{
                let @sum = 0;
                for (item in items) {{ sum += measure(*item); }}
                sum
            }}
            fn main() -> void {{
                let flag = true;
                let other: &dyn Measured = &flag;
                let raw = 12;
                let p = Point {{ x: 8 }};
                out::write_i64(total(&[&raw, &p]));
                out::write_i64(total(&[]));
                out::write_i64(total(&[&p]));
            }}"#
        ),
        b"2008",
    );
}

#[test]
fn immutable_array_literals_preserve_distinct_dynamic_receivers() {
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
            {MEASURE}
            interface Measured = measure;
            fn total(items: &[&dyn Measured]) -> i64 {{
                let @sum = 0;
                for (item in items) {{ sum += measure(*item); }}
                sum
            }}
            fn main() -> void {{
                let raw = 3;
                let p = Point {{ x: 7 }};
                let first: Array<&dyn Measured> = [&raw];
                let second: Array<&dyn Measured> = [&p];
                let empty: Array<&dyn Measured> = [];
                out::write_i64(total(&empty[..]));
                out::write_i64(total(&first[..]));
                out::write_i64(total(&second[..]));
                out::write_i64(total(&empty[..]));
            }}"#
        ),
        b"0370",
    );
}

#[test]
fn shared_dynamic_receivers_carry_their_declared_thread_guarantees() {
    let header = r#"
        interface<T> fn read(x: &T) -> i64;
        interface Worker = read + Sync;
        interface Local = Worker - Sync;
        struct Packet { value: &dyn Worker; }
        impl read(x: &i64) -> i64 { *x }
        fn transferable<T: Send>(x: &T) -> void {}
    "#;
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
        {header}
        fn main() -> void {{
            let n = 41;
            let v: &dyn Worker = &n;
            let packet = Packet {{ value: v }};
            transferable(&packet);
            transferable(&v);
            let t = spawn(|| with (value=v) read(value));
            out::write_i64(join(move t));
        }}"#
        ),
        b"41",
    );
    let source = format!(
        "{header} fn bad(v: &dyn Local) -> void {{ transferable(&v); }} fn main() -> void {{}}"
    );
    let diagnostics = compile_source("view.lang", &source).unwrap_err();
    assert!(
        diagnostics.iter().any(|d| d.message.contains("Send")),
        "{diagnostics:?}"
    );
}

#[test]
fn generic_aggregate_fields_preserve_dynamic_arguments() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<T, U> fn op(v:&T, other:U)->i64;
        impl op<i64>(v:&i64, n:i64)->i64 { *v+n }
        impl op<bool>(v:&bool, n:bool)->i64 { if (*v && n) { 1 } else { 0 } }
        interface Both<U> = op<U>;
        struct Holder<U> { view:&dyn op<U>; }
        enum Choice<U> { Held(Holder<U>), Direct(&dyn op<U>) }
        fn make<U,T:op<U>>(x:&T)->Holder<U> {
            let wide:&dyn Both<U> = x;
            Holder { view:wide }
        }
        fn run<U>(choice:Choice<U>, other:U)->i64 {
            match (move choice) {
                Choice::Held(h) => op(h.view,move other),
                Choice::Direct(v) => op(v,move other)
            }
        }
        fn main()->void {
            let n:i64=4; let flag=true;
            let h:Holder<i64> = Holder { view:&n };
            let a:Choice<i64> = Choice::Held(h);
            let b:Choice<bool> = Choice::Direct(&flag);
            out::write_i64(run(move a,3)); out::write_i64(run(move b,true));
            let other=make::<bool,bool>(&flag);
            out::write_i64(op(other.view,false));
        }
        "#,
        b"710",
    );
}

#[test]
fn moved_reference_is_erased_after_the_move() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<T> fn bump(v:&mut T)->void;
        impl bump(v:&mut i64)->void { *v+=1; }
        fn main()->void {
            let @n:i64=0;
            { let x=&mut n; let v:&mut dyn bump=move x; bump(v); }
            out::write_i64(n);
        }
        "#,
        b"1",
    );
}

#[test]
fn mutable_dispatch_evaluates_a_temporary_receiver_once() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<T> fn bump(v:&mut T)->&mut i64;
        impl bump(v:&mut i64)->&mut i64 { *v+=1; &mut *v }
        fn erase(v:&mut i64)->&mut dyn bump { out::write_i64(9); &mut *v }
        fn main()->void {
            let @n:i64=0;
            { let borrowed=bump(erase(&mut n)); *borrowed+=2; }
            out::write_i64(n);
        }
        "#,
        b"93",
    );
}

#[test]
fn generic_erasure_selects_the_callers_concrete_implementation() {
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
        {MEASURE}
        fn erase<T:measure>(x:&T)->&dyn measure {{ x }}
        fn forward<T:measure>(x:&T)->i64 {{ measure(erase(x)) }}
        fn main()->void {{
            let n:i64=3; let p=Point{{x:5}};
            out::write_i64(forward(&n)); out::write_i64(forward(&p));
        }}"#
        ),
        b"35",
    );
}

#[test]
fn an_enclosing_type_parameter_fixes_a_dynamic_slot() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<T, U> fn add_to(value:&T, more:U)->i64;
        impl add_to<i64>(v:&i64,n:i64)->i64 { *v+n }
        fn run<U>(v:&dyn add_to<U>, more:U)->i64 { add_to(v,move more) }
        fn main()->void {
            let n:i64=3;
            out::write_i64(run::<i64>(&n,4));
        }
    "#,
        b"7",
    );
}

#[test]
fn a_dynamic_result_cannot_expose_a_type_hidden_by_its_receiver() {
    let source = r#"
        interface<I -> O> fn project(x:&I)->O;
        interface<I:project<Output = _>> fn derived(x:&I)->Output;
        fn invalid(x:&dyn derived)->void {}
        fn main()->void {}
    "#;
    let errors = compile_source("hidden.lang", source).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("uses hidden type `Output`")),
        "{errors:?}"
    );
}

#[test]
fn immutable_dynamic_parameter_cannot_be_reassigned() {
    let source = r#"
        interface<T> fn bump(value: &mut T) -> void;
        impl bump(value:&mut i64)->void { *value+=1; }
        fn invalid(x:&mut dyn bump, y:&mut dyn bump)->void { x=move y; }
        fn main()->void {}
    "#;
    let diagnostics = compile_source("immutable.lang", source).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("immutable binding")),
        "{diagnostics:?}"
    );
}

#[test]
fn heterogeneous_dynamic_slice_dispatches_to_the_selected_receiver() {
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
        {MEASURE}
        interface Measure = measure;
        fn total(values: &[&dyn Measure]) -> i64 {{
            let @i: usize = 0;
            let @sum: i64 = 0;
            while (i < len(values)) {{
                sum += measure(values[i]);
                i += 1;
            }}
            sum
        }}
        fn main() -> void {{
            let n: i64 = 4;
            let p = Point {{ x: 8 }};
            let args: [&dyn Measure; 3] = [&p, &n, &p];
            out::write_i64(total(&args[..]));
        }}
    "#
        ),
        b"20",
    );
}

#[test]
fn erased_reference_keeps_its_lender_alive() {
    let source = format!(
        r#"import /fmt/raw as out;
        {MEASURE}
        fn main() -> void {{
            let @n: i64 = 3;
            let view: &dyn measure = &n;
            n = 4;
            out::write_i64(measure(view));
        }}
    "#
    );
    let program = compile_source("loan.lang", &source).unwrap();
    let diagnostics = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .any(|d| matches!(d.code, some_lang::diagnostic::DiagnosticCode::Capability(_))),
        "{diagnostics:?}"
    );
}

#[test]
fn mutable_dynamic_view_can_dispatch_twice() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<T> fn bump(value: &mut T) -> void;
        impl bump(value: &mut i64) -> void { *value += 1; }
        fn twice(v: &mut dyn bump) -> void { bump(v); bump(v); }
        fn main() -> void {
            let @n: i64 = 0;
            twice(&mut n);
            out::write_i64(n);
        }
    "#,
        b"2",
    );
}

const MUTABLE_VIEW: &str = r#"
    interface<T> fn bump(value: &mut T) -> void;
    interface<T> fn read(value: &T) -> i64;
    interface Counter = bump + read;
    impl bump(value: &mut i64) -> void { *value += 1; }
    impl read(value: &i64) -> i64 { *value }
    fn once(v: &mut dyn bump) -> void = .once { bump(v); }
    fn relay(v: &mut dyn bump) -> &mut dyn bump { move v }
"#;

#[test]
fn exclusive_view_parameters_reborrow_at_direct_selector_and_indirect_calls() {
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
            {MUTABLE_VIEW}
            fn consume<T>(value: T) -> void {{ drop value; }}
            fn forward(v: &mut dyn bump, @op: fn(&mut dyn bump) -> void) -> void {{
                once(v);
                v.once();
                op(v);
                let child = relay(v);
                once(move child);
                once((v));
                consume::<&mut dyn bump>(move v);
            }}
            fn concrete<T: bump>(v: &mut T) -> void {{ once(v); once(v); }}
            fn main() -> void {{
                let @n: i64 = 0;
                concrete(&mut n);
                forward(&mut n, |v: &mut dyn bump| {{ once(v); once(v); }});
                out::write_i64(n);
            }}"#
        ),
        b"8",
    );
}

#[test]
fn generic_value_parameters_do_not_reborrow_exclusive_references() {
    for target in ["i64", "dyn bump"] {
        let source = format!(
            r#"{MUTABLE_VIEW}
            fn consume<T>(value: T) -> void {{ drop value; }}
            fn bad(v: &mut {target}) -> void {{ consume::<&mut {target}>(v); }}
            fn main() -> void {{ let @n = 0; bad(&mut n); }}"#
        );
        let errors = compile_source("consume.lang", &source).unwrap_err();
        assert!(
            errors.iter().any(|d| d.message.contains("move required")),
            "{target}: {errors:?}"
        );
    }
}

#[test]
fn exclusive_fields_can_lend_narrower_shared_and_mutable_views() {
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
            {MUTABLE_VIEW}
            struct Data {{ counter: &mut dyn Counter; }}
            fn inspect(v: &dyn read) -> i64 {{ read(v) }}
            fn step(data: &mut Data) -> void {{
                once((*data).counter);
                once((*data).counter);
            }}
            fn main() -> void {{
                let @n: i64 = 5;
                let view: &mut dyn Counter = &mut n;
                once(&mut *view);
                out::write_i64(inspect(&*view));
                let @data = Data {{ counter: move view }};
                step(&mut data);
                drop data;
                out::write_i64(n);
            }}"#
        ),
        b"68",
    );
}

#[test]
fn generic_view_parameters_can_infer_slot_types_before_or_after_the_receiver() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<T, U> fn add(value: &mut T, n: U) -> void;
        impl add<i64>(value: &mut i64, n: i64) -> void { *value += n; }
        fn apply<U>(v: &mut dyn add<U>, n: U) -> void { add(v, move n); }
        fn relay<U>(v: &mut dyn add<U>) -> &mut dyn add<U> { move v }
        fn twice<U>(v: &mut dyn add<U>, a: U, b: U) -> void {
            let first = relay(v);
            apply(move first, move a);
            apply(v, move b);
        }
        fn main() -> void {
            let @n: i64 = 0;
            twice(&mut n, 2, 3);
            out::write_i64(n);
        }
        "#,
        b"5",
    );
}

#[test]
fn reborrowed_views_keep_their_owner_and_exclusivity() {
    use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

    for (body, code) in [
        ("pair(v, v); move v", CapabilityCode::ConflictingBorrow),
        (
            "let child = relay(v); once(v); move child",
            CapabilityCode::ConflictingBorrow,
        ),
        ("once(move v); relay(v)", CapabilityCode::UseAfterMove),
        (
            "let @n = 0; let r: &mut dyn bump = &mut n; &mut *r",
            CapabilityCode::SurvivingDependency,
        ),
    ] {
        let source = format!(
            r#"{MUTABLE_VIEW}
            fn pair(a: &mut dyn bump, b: &mut dyn bump) -> void {{ once(a); once(b); }}
            fn bad(v: &mut dyn bump) -> &mut dyn bump {{ {body} }}
            fn main() -> void {{ let @n = 0; once(bad(&mut n)); }}"#
        );
        let program = compile_source("loan.lang", &source).unwrap();
        let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|d| d.code == DiagnosticCode::Capability(code)),
            "{body}: {errors:?}"
        );
    }
}

#[test]
fn reborrowing_does_not_strengthen_shared_views_or_copy_locals() {
    for (body, message) in [
        ("let r: &mut dyn bump = &mut n; once(r);", "move required"),
        (
            "let r: &dyn read = &n; let w: &mut dyn read = &mut *r;",
            "shared reference",
        ),
        (
            "let r: &mut dyn bump = &mut n; let w: &mut dyn Counter = &mut *r;",
            "does not guarantee",
        ),
    ] {
        let source = format!("{MUTABLE_VIEW} fn main() -> void {{ let @n = 0; {body} }}");
        let errors = compile_source("invalid.lang", &source).unwrap_err();
        assert!(
            errors.iter().any(|d| d.message.contains(message)),
            "{body}: {errors:?}"
        );
    }
}

#[test]
fn indexed_exclusive_views_keep_each_receivers_loan_across_calls() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<T> fn bump(value: &mut T) -> void;
        impl bump(value: &mut i64) { *value += 1; }
        struct Pair { number: i64; }
        impl bump(value: &mut Pair) { (*value).number += 2; }
        fn once(v: &mut dyn bump) -> void { bump(v); }
        fn apply(views: &mut [&mut dyn bump]) -> void {
            for (i in 0..len(&*views)) {
                once(views[i]);
                bump(views[i]);
            }
        }
        fn main() -> void {
            let @a = 0;
            let @b = 2;
            let @c = Pair { number: 3 };
            {
                let @views: Array<&mut dyn bump> = [&mut a, &mut b, &mut c];
                bump(views[0]);
                apply(&mut views[..]);
            }
            out::write_i64(a);
            out::write_i64(b);
            out::write_i64(c.number);
        }
        "#,
        b"347",
    );
}

#[test]
fn shared_projections_of_indexed_views_end_before_exclusive_dispatch() {
    use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

    let source = format!(
        r#"import /fmt/raw as out;
        {MUTABLE_VIEW}
        fn inspect(view: &dyn read) -> i64 {{ read(view) }}
        fn visit(items: &mut [&mut dyn Counter]) -> i64 {{
            let @total = 0;
            for (i in 0..len(&*items)) {{
                let shared: &dyn read = &*items[i];
                total += inspect(shared);
                bump(items[i]);
            }}
            total
        }}
        fn main() -> void {{
            let @x = 2;
            let @y = 4;
            {{
                let @views: Array<&mut dyn Counter> = [&mut x, &mut y];
                out::write_i64(visit(&mut views[..]));
            }}
            out::write_i64(x);
            out::write_i64(y);
        }}"#
    );
    expect_output(&source, b"635");
    for (invalid, expected) in [
        (
            source.replace(
                "bump(items[i]);",
                "bump(items[i]); total += inspect(shared);",
            ),
            CapabilityCode::ConflictingBorrow,
        ),
        (
            source
                .replace("&mut [", "&[")
                .replace("&mut views", "&views"),
            CapabilityCode::MissingPermission,
        ),
    ] {
        let program = compile_source("access.lang", &invalid).unwrap();
        let errors = check_main(program, &AnalysisLimits::default()).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|d| d.code == DiagnosticCode::Capability(expected)),
            "{errors:?}"
        );
    }
}

#[test]
fn dynamic_dispatch_forwards_owned_and_vacant_arguments() {
    expect_output(
        r#"
        import /fmt/raw as out;
        interface<T> fn replace(value:&T, input:Box<i64>, vacant slot:&mut i64)->Result<void,void>;
        impl replace(value:&i64, input:Box<i64>, vacant slot:&mut i64)->Result<void,void> {
            *slot=unbox(move input)+*value;
            Result::Ok(())
        }
        fn main()->void {
            let n:i64=2; let v:&dyn replace=&n;
            let @slot:i64=0; let owned=boxed(5);
            match (replace(v,move owned,vacant &mut slot)) {
                Result::Ok(())=>out::write_i64(slot), Result::Err(())=>{}
            }
        }
    "#,
        b"7",
    );
}

const VIEWS: &str = r#"
    interface<T> fn read_val(value: &T) -> i64;
    interface<T> fn is_zero(value: &T) -> bool;
    interface Both = read_val + is_zero;
    interface ReadOnly = Both - is_zero;
    interface NoZero = read_val + !is_zero;
    impl read_val(value: &i64) -> i64 { *value }
    impl is_zero(value: &i64) -> bool { *value == 0 }
"#;

#[test]
fn narrower_view_preserves_the_receiver_and_its_borrow() {
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
        {VIEWS}
        fn narrow(v: &dyn Both) -> &dyn ReadOnly {{ v }}
        fn main() -> void {{
            let n: i64 = 9;
            let wide: &dyn Both = &n;
            out::write_i64(read_val(narrow(wide)));
        }}"#
        ),
        b"9",
    );
}

#[test]
fn narrowing_cannot_introduce_negative_facts_or_recover_removed_operations() {
    for (function, message) in [
        (
            "fn bad(v: &dyn ReadOnly) -> bool { is_zero(v) }",
            "absent from the dynamic interface",
        ),
        (
            "fn bad(v: &dyn ReadOnly) -> &dyn NoZero { v }",
            "does not guarantee",
        ),
        (
            "fn bad(v: &dyn ReadOnly) -> &dyn Both { v }",
            "does not guarantee",
        ),
    ] {
        let source = format!("{VIEWS} {function} fn main() -> void {{}}");
        let diagnostics = compile_source("views.lang", &source).unwrap_err();
        assert!(
            diagnostics.iter().any(|d| d.message.contains(message)),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn returning_a_shared_reference_keeps_the_original_field_live() {
    expect_output(
        r#"
        import /fmt/raw as out;
        struct Point { x: i64; }
        interface<T> fn coordinate(point: &T) -> &i64;
        impl coordinate(point: &Point) -> &i64 { &(*point).x }
        fn main() -> void {
            let p = Point {x: 7};
            let borrowed: &i64 = { let view: &dyn coordinate = &p; coordinate(view) };
            out::write_i64(*borrowed);
        }
    "#,
        b"7",
    );
}

#[test]
fn dynamic_exclusive_operation_can_return_a_field_loan() {
    expect_output(
        r#"
        import /fmt/raw as out;
        struct Point { x: i64; }
        interface<T> fn coordinate(point: &mut T) -> &mut i64;
        impl coordinate(point: &mut Point) -> &mut i64 { &mut (*point).x }
        fn main() -> void {
            let @p = Point {x: 7};
            { let @v: &mut dyn coordinate = &mut p;
              { let x = coordinate(v); *x += 1; }
              { let x = coordinate(v); *x += 2; }
            }
            out::write_i64(p.x);
        }
    "#,
        b"10",
    );
}

#[test]
fn a_view_may_expose_only_one_receiver_from_a_larger_dispatch_table() {
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
        {MEASURE}
        fn keep(p: &Point) -> &dyn measure {{ p }}
        fn main() -> void {{
            let a:i64=4; let b:i64=5;
            let v:[&dyn measure;2]=[&a,&b];
            let @i:usize=0;
            while (i<2) {{ out::write_i64(measure(v[i])); i+=1; }}
        }}"#
        ),
        b"45",
    );
}

#[test]
fn dynamic_slot_preserves_its_type_arguments() {
    let declaration = r#"
        interface<T,U> fn operate(value: &T, other: U) -> i64;
        impl operate<bool>(value: &i64, other: bool) -> i64 { if (other) { *value } else { 0 } }
        impl operate<u8>(value: &i64, other: u8) -> i64 { *value + (other as i64) }
        interface Both = operate<bool> + operate<u8>;
    "#;
    expect_output(
        &format!(
            r#"import /fmt/raw as out;
        {declaration}
        fn main() -> void {{
            let n:i64=3; let d: &dyn Both=&n;
            out::write_i64(operate::<bool>(d, true));
            out::write_i64(operate::<u8>(d, 1));
        }}"#
        ),
        b"34",
    );
    let source=format!("{declaration} fn bad(v: &dyn operate<u8>) -> i64 {{ operate::<bool>(v, 1) }} fn main()->void {{}}");
    let diagnostics = compile_source("views.lang", &source).unwrap_err();
    assert!(
        diagnostics.iter().any(|d| d.message.contains("absent")),
        "{diagnostics:?}"
    );
}

#[test]
fn a_copy_of_an_indexed_enum_owns_its_payload_loan() {
    let program = compile_source(
        "indexed.lang",
        r#"
        import /fmt/raw as out;
        enum Ref { N(&i64), P(&i64) }
        fn main() -> void {
            let @n:i64=5;
            let @k:usize=0;
            let selected = {
                let refs:[Ref;2]=[Ref::N(&n), Ref::P(&n)];
                if (n==5) { k=1; }
                refs[k]
            };
            n=9;
            match (selected) { Ref::N(x)=>out::write_i64(*x), Ref::P(x)=>out::write_i64(*x) }
        }
    "#,
    )
    .unwrap();
    let diagnostics = check_main(program, &AnalysisLimits::default()).unwrap_err();
    assert!(
        diagnostics
            .iter()
            .any(|d| matches!(d.code, some_lang::diagnostic::DiagnosticCode::Capability(_))),
        "{diagnostics:?}"
    );
}
