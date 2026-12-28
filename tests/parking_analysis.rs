use some_lang::driver::{check_main, compile_source, CheckedProgram};
use some_lang::ids::{BodyId, CallSiteId};
use some_lang::mir::{CallTarget, TerminatorKind};
use std::collections::BTreeSet;

fn checked(source: &str) -> CheckedProgram {
    let program = compile_source("park.lang", source).unwrap();
    check_main(program, &Default::default()).unwrap()
}

fn body(program: &CheckedProgram, name: &str) -> BodyId {
    program.program.body_of[&program.program.entry_value(name).unwrap().def_id]
}

fn direct_sites(program: &CheckedProgram, caller: BodyId, target: BodyId) -> Vec<CallSiteId> {
    program
        .program
        .bodies
        .iter()
        .find(|body| body.id == caller)
        .unwrap()
        .iter_blocks()
        .filter_map(|(_, block)| match block.terminator.kind {
            TerminatorKind::Call {
                target: CallTarget::Direct(callee),
                site,
                ..
            } if callee == target => Some(site),
            _ => None,
        })
        .collect()
}

fn callback_effects(source: &str) -> BTreeSet<bool> {
    let program = checked(source);
    let visit = body(&program, "visit");
    program
        .report
        .analysis
        .contexts
        .iter()
        .filter(|(_, data)| data.key().body == visit)
        .map(|(_, data)| data.body_may_park)
        .collect()
}

#[test]
fn a_parking_child_does_not_make_its_spawner_park() {
    let program = checked(
        r#"
        fn enroll(g: &mut TaskGroup) -> void {
            spawn_in(g, || { let t = spawn(|| {}); join(move t); });
            spawn_in(g, || {});
        }
        fn main() -> void {
            let @group = task_group();
            enroll(&mut group);
            join_group(move group);
        }
    "#,
    );
    let parent = body(&program, "main");
    let helper = body(&program, "enroll");
    let analysis = &program.report.analysis;
    let synchronous = analysis.no_park_calls();
    let call = direct_sites(&program, parent, helper)[0];
    assert!(synchronous[&parent].contains(&call));
    let children = program
        .program
        .bodies
        .iter()
        .find(|b| b.id == helper)
        .unwrap()
        .iter_blocks()
        .filter_map(|(_, block)| match block.terminator.kind {
            TerminatorKind::Call {
                target: CallTarget::SpawnIn,
                site,
                ..
            } => Some(site),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(children.len(), 2);
    assert!(!synchronous[&helper].contains(&children[0]));
    assert!(synchronous[&helper].contains(&children[1]));
}

#[test]
fn an_erased_callback_checks_only_its_own_captures() {
    let source = r#"
        extern "C" fn visit(f: fn(i64) -> i64) -> i64 no_park model { f(1) }
        struct Guard {}
        drop(g: &mut Guard) { let task = spawn(|| 1); let n = join(move task); }
        fn plus_one(n: i64) -> i64 { n + 1 }
        fn main() -> void {
            let guard = Guard {};
            let other = |n: i64| with (g = move guard) { n + 2 };
            let n = unsafe { visit(plus_one) };
            let m = other(n);
        }
    "#;
    assert_eq!(callback_effects(source), BTreeSet::from([false]));
    let different_capture =
        source.replace("let m = other(n);", "let m = unsafe { visit(move other) };");
    assert_eq!(
        callback_effects(&different_capture),
        BTreeSet::from([false, true])
    );
}

#[test]
fn callback_cleanup_follows_the_specific_destructor_and_owned_fields() {
    let source = r#"
        extern "C" fn visit(f: fn() -> i64) -> i64 no_park model { f() }
        struct Simple {}
        drop(s: &mut Simple) {}
        struct Other {}
        drop(o: &mut Other) { let task = spawn(|| 1); let n = join(move task); }
        struct Outer<T> { inner: T; }
        drop<T>(o: &mut Outer<T>) {}
        fn main() -> void {
            let n = unsafe { visit(|| { let guard = [Outer { inner: Simple {} }]; 1 }) };
        }
    "#;
    assert_eq!(callback_effects(source), BTreeSet::from([false]));
    let parking_field = source.replace("inner: Simple", "inner: Other");
    assert_eq!(callback_effects(&parking_field), BTreeSet::from([true]));
}

#[test]
fn generic_callbacks_use_instantiated_local_types_for_cleanup() {
    let source = r#"
        extern "C" fn visit(f: fn(i64) -> i64) -> i64 no_park model { f(1) }
        struct Guard {}
        drop(g: &mut Guard) { let _ = join(spawn(|| 1)); }
        fn apply<T>(x: T, f: fn(T) -> T) -> T { f(move x) }
        fn fast(x: i64) -> i64 { x + 1 }
        fn slow(x: i64) -> i64 { join(spawn(|| x + 1)) }
        fn main() -> void {
            let guard = Guard {};
            let n = unsafe { visit(|x: i64| apply(x, fast)) };
            let _ = apply(n, slow);
        }
    "#;
    assert_eq!(callback_effects(source), BTreeSet::from([false]));
    let parking = source.replace("apply(x, fast)", "apply(x, slow)");
    assert_eq!(callback_effects(&parking), BTreeSet::from([true]));
}

#[test]
fn a_destructor_can_park_after_c_returns_from_its_callback() {
    let source = r#"
        extern "C" fn visit(f: fn(i64) -> i64, n: i64) -> i64 no_park model { f(n) }
        struct Guard { n: i64; }
        drop(g: &mut Guard) {
            let captured = (*g).n;
            let n = unsafe { visit(|x: i64| x + captured, captured) };
            let task = spawn(|| 1);
            let m = join(move task);
        }
        fn main() -> void { let guard = [Guard { n: 7 }]; }
    "#;
    assert_eq!(callback_effects(source), BTreeSet::from([false]));
    let parking_callback = source.replace("x + captured", "{ let t = spawn(|| 1); join(move t) }");
    assert_eq!(callback_effects(&parking_callback), BTreeSet::from([true]));
}

#[test]
fn an_opaque_destructor_cannot_forward_an_unproven_callback_to_c() {
    let source = r#"
        extern "C" fn visit(f: fn() -> i64) -> i64 no_park model { f() }
        struct Guard { callback: fn() -> i64; }
        drop(g: &mut Guard) { let n = unsafe { visit((*g).callback) }; }
        fn safe() -> i64 { 1 }
        fn parks() -> i64 { let task = spawn(|| 1); join(move task) }
        fn main() -> void {
            let @guards = [Guard { callback: safe }];
            guards[0].callback = parks;
        }
    "#;
    assert_eq!(callback_effects(source), BTreeSet::from([true]));
}

#[test]
fn each_invocation_of_the_same_callback_consumer_has_its_own_summary() {
    let program = checked(include_str!("support/parking_callbacks.lang"));
    let caller = body(&program, "exercise");
    let retry = body(&program, "retry");
    let analysis = &program.report.analysis;
    let effects: BTreeSet<_> = analysis
        .contexts
        .iter()
        .filter(|(_, data)| data.key().body == retry)
        .map(|(_, data)| data.may_park)
        .collect();
    assert_eq!(effects, BTreeSet::from([false, true]));
    let sites = direct_sites(&program, caller, retry);
    assert_eq!(sites.len(), 2);
    let no_park = analysis.no_park_calls();
    assert!(no_park[&caller].contains(&sites[0]));
    assert!(!no_park[&caller].contains(&sites[1]));
    assert!(no_park[&retry].is_empty());
}

#[test]
fn foreign_parking_defaults_and_callback_effects_are_independent() {
    let program = checked(
        r#"
        extern "C" fn wait_event() -> void;
        extern "C" fn clock_value() -> i64 no_park;
        extern "C" fn sync_visit(f: fn() -> i64) -> i64 model { f() }
        extern "C" fn visit(f: fn() -> void) -> void no_park;
        struct CloseOnDrop { id: i64; }
        drop(g: &mut CloseOnDrop) { unsafe { wait_event(); } }
        fn wrapper() -> void { unsafe { wait_event(); } }
        fn main() -> void {
            let n = unsafe { clock_value() };
            let result = unsafe { sync_visit(|| n + 1) };
            let guard = CloseOnDrop { id: result };
            wrapper();
            unsafe { visit(|| {}); visit(|| { wrapper(); }); }
        }
    "#,
    );
    let effects = |name: &str| {
        program
            .report
            .analysis
            .contexts
            .iter()
            .filter(|(_, ctx)| ctx.key().body == body(&program, name))
            .map(|(_, ctx)| (ctx.may_park, ctx.body_may_park))
            .collect::<BTreeSet<_>>()
    };
    assert_eq!(effects("wait_event"), BTreeSet::from([(true, false)]));
    assert_eq!(effects("wrapper"), BTreeSet::from([(true, true)]));
    assert_eq!(effects("sync_visit"), BTreeSet::from([(true, false)]));
    assert_eq!(effects("clock_value"), BTreeSet::from([(false, false)]));
    assert_eq!(
        effects("visit"),
        BTreeSet::from([(false, false), (true, true)])
    );
}

#[test]
fn implicit_cleanup_and_erased_container_elements_propagate_parking() {
    let program = checked(
        r#"
        import /fmt/raw as out;
        struct Guard { id: i64; }
        drop(g: &mut Guard) { let task = spawn(|| 1); out::write_i64(join(move task)); }
        fn clean() -> void { let g = Guard { id: 1 }; }
        fn clear_guards() -> void { let @a = [Guard { id: 2 }]; clear(&mut a); }
        fn main() -> void { clean(); clear_guards(); }
    "#,
    );
    let main = body(&program, "main");
    for name in ["clean", "clear_guards"] {
        let callee = body(&program, name);
        let sites = direct_sites(&program, main, callee);
        assert_eq!(sites.len(), 1);
        assert!(!program.report.analysis.no_park_calls()[&main].contains(&sites[0]));
    }
}

#[test]
fn a_new_publication_revisits_earlier_claims_before_classifying_parking() {
    let source = r#"
        import /fmt/raw as out;
        import /unwrap;
        struct Action { call: fn() -> i64; }
        fn fast() -> i64 { 3 }
        fn slow() -> i64 { join(spawn(|| 5)) }
        fn visit(p: &mut Action) -> i64 { (*p).call() }
        fn main() -> void {
            let f = shared(Action { call: fast });
            for (i in 0..2) {
                let @c = try_claim(&f).unwrap();
                out::write_i64(visit(claim_mut(&mut c)));
                (*claim_mut(&mut c)).call = slow;
                publish(move c);
            }
        }
    "#;
    assert!(callback_effects(source).contains(&true));
    assert_eq!(
        callback_effects(&source.replace("= slow;", "= fast;")),
        BTreeSet::from([false])
    );
}
