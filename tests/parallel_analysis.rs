//! Capability checks across frame completion and shared-package handoff.

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{check_main, compile_source};

fn check(source: &str) -> Vec<String> {
    let program = compile_source("parallel.lang", source).expect("typed MIR");
    match check_main(program, &AnalysisLimits::default()) {
        Ok(_) => Vec::new(),
        Err(errors) => errors.into_iter().map(|d| d.message).collect(),
    }
}

fn accepts(source: &str) {
    assert_eq!(check(source), Vec::<String>::new());
}

fn rejects(source: &str, reason: &str) {
    let diagnostics = check(source);
    assert!(
        diagnostics.iter().any(|d| d.contains(reason)),
        "{diagnostics:?}"
    );
}

#[test]
fn child_return_transfers_a_loan_through_a_join_helper() {
    let source = r#"
import /fmt/raw as out;
fn wait(t: Task<&mut i64>) -> &mut i64 { join(move t) }
fn main() -> void {
    let @x: i64 = 0;
    let t = spawn(|| with (p = &mut x) move p);
    { let p = wait(move t); *p = 3; }
    out::write_i64(x);
}"#;
    accepts(source);
    rejects(
        &source.replace("*p = 3", "out::write_i64(x); *p = 3"),
        "readable",
    );
}

#[test]
fn nested_worker_releases_the_grandparents_loan_at_completion() {
    accepts(
        r#"
import /fmt/raw as out;
fn main() -> void {
    let @x: i64 = 0;
    let worker = spawn(|| with (p = &mut x) {
        let nested = spawn(|| with (p = move p) { *p = 4; });
        join(move nested);
    });
    join(move worker);
    out::write_i64(x);
}"#,
    );
}

#[test]
fn cleanup_and_return_check_task_obligations() {
    rejects("fn main() -> void { let t = spawn(|| 1); }", "destroy");
    rejects(
        "fn main() -> void { let m = matrix_from_values(1, 1, [spawn(|| 1)]); drop m; }",
        "join this task",
    );
    rejects(
        r#"
import /fmt/raw as out;
fn leak() -> Task<i64> { spawn(|| 1) }
fn main() -> void { let t = leak(); out::write_i64(join(move t)); }
"#,
        "join this task",
    );
}

#[test]
fn removing_an_array_member_transfers_its_join_obligation() {
    accepts("fn main() -> void { let @tasks = [spawn(|| 1)]; let t = remove(&mut tasks, 0); let _ = join(move t); }");
    rejects(
        "fn main() -> void { let @tasks = [spawn(|| 1)]; clear(&mut tasks); }",
        "Clear",
    );
}

#[test]
fn child_failure_reaches_nonreturning_parent_without_a_join() {
    rejects(
        r#"
fn main() -> void {
    let worker = spawn(|| {
        let @x: i64 = 1;
        let a = &mut x;
        let b = &mut x;
        *a = *b;
    });
    while (true) {}
}"#,
        "borrow",
    );
}

#[test]
fn retained_handle_keeps_an_external_borrow_alive() {
    accepts(
        r#"
import /fmt/raw as out;
import /unwrap;
fn main() -> void {
    let x: i64 = 9;
    let first = shared(&x);
    let second = retain(&first);
    release(move first);
    let @claim = try_claim(&second).unwrap();
    { let p = claim_mut(&mut claim); out::write_i64(**p); }
    publish(move claim);
    release(move second);
}"#,
    );
    rejects(
        r#"
fn leak() -> Shared<&i64> {
    let x: i64 = 9;
    let group = shared(&x);
    let other = retain(&group);
    release(move group);
    move other
}
fn main() -> void { let g = leak(); release(move g); }
"#,
        "storage",
    );
}

#[test]
fn publisher_cannot_export_a_new_local_loan_to_existing_handles() {
    rejects(
        r#"
fn main() -> void {
    let x: i64 = 0;
    let group = shared(&x);
    let other = retain(&group);
    {
        let short: i64 = 1;
        match (try_claim(&group)) {
            Option::Some(@c) => {
                { let p = claim_mut(&mut c); *p = &short; }
                publish(move c);
            },
            Option::None => {},
        }
    }
    release(move group);
    release(move other);
}"#,
        "publish",
    );
}

#[test]
fn ownership_and_shared_access_cross_task_boundaries_independently() {
    let definitions = r#"
        struct Decoder { value: i64; }
        impl !Sync for Decoder;
        struct Observer { value: i64; }
        impl !Send for Observer;
    "#;
    let program = |kind: &str, capture: &str| {
        format!(
            "{definitions}
             fn main() -> void {{
                 let @value = {kind} {{ value: 7 }};
                 let task = spawn(|| with (x = {capture} value) {{ drop x; }});
                 join(move task);
             }}"
        )
    };
    accepts(&program("Decoder", "move"));
    accepts(&program("Decoder", "&mut"));
    rejects(&program("Decoder", "&"), "Sync");
    accepts(&program("Observer", "&"));
    rejects(&program("Observer", "&mut"), "Send");
    rejects(&program("Observer", "move"), "Send");
    rejects(
        &format!("{definitions} fn main() -> void {{ let task = spawn(|| Observer {{ value: 7 }}); let _ = join(move task); }}"),
        "thread-bound",
    );
}

#[test]
fn unsafe_foreign_contract_applies_to_its_wrapper_and_preserves_other_loans() {
    let binding = r#"
        extern "C" type Raw;
        extern "C" fn acquire() -> Raw model { model_unknown() }
        struct Decoder { private handle: Raw; }
        unsafe impl Send for Decoder;
        impl !Sync for Decoder;
        fn make() -> Decoder { Decoder { handle: unsafe { acquire() } } }
    "#;
    let program = |body: &str| format!("{binding} fn main() -> void {{ {body} }}");
    accepts(&program("let d = make(); let task = spawn(|| with (x = move d) { ffi_is_null(x.handle) }); let _ = join(move task);"));
    rejects(&program("let d = make(); let task = spawn(|| with (x = &d) { ffi_is_null((*x).handle) }); let _ = join(move task);"), "thread-bound");
    accepts(&program("let owner = boxed(make()); let task = spawn(|| with (d = move owner) { ffi_is_null((*d).handle) }); let _ = join(move task);"));
    accepts(&program("let @owners = array::<Decoder>(); push(&mut owners, make()); let task = spawn(|| with (ds = move owners) { drop ds; }); join(move task);"));
    accepts(&program("let group = shared(make()); let task = spawn(|| with (g = &group) { let other = retain(g); release(move other); }); join(move task); release(move group);"));
    accepts(&program("let group = shared(make()); let task = spawn(|| with (g = move group) { release(move g); }); join(move task);"));
    rejects(&program("let d = make(); let raw = d.handle; let t = spawn(|| with (p = raw) { ffi_is_null(p) }); let _ = join(move t);"), "thread-bound");
    rejects(&program("let d = make(); let a = (move d, unsafe { acquire() }); let t = spawn(|| with (p = move a) { ffi_is_null(p.1) }); let _ = join(move t);"), "thread-bound");
}

#[test]
fn erasing_a_nested_callback_preserves_the_captures_public_contract() {
    let source = r#"
        extern "C" type Raw;
        extern "C" fn acquire() -> Raw model { model_unknown() }
        struct Pool { raw: Raw; }
        unsafe impl Send for Pool;
        struct Handle { pool: Pool; }
        fn wrap(f: fn() -> bool) -> fn() -> bool {
            || with (inner = move f) inner()
        }
        fn main() -> void {
            let value = Handle { pool: Pool { raw: unsafe { acquire() } } };
            let job = wrap(|| with (h = move value) ffi_is_null(h.pool.raw));
            let t = spawn(|| with (f = move job) f());
            let _ = join(move t);
        }
    "#;
    accepts(source);
    rejects(
        &source.replace("unsafe impl Send for Pool;", ""),
        "thread-bound",
    );
}

#[test]
fn a_foreign_owner_can_admit_shared_access_without_admitting_transfer() {
    let declarations = r#"
        extern "C" type Raw;
        extern "C" fn acquire() -> Raw model { model_unknown() }
        struct Monitor { private handle: Raw; }
        unsafe impl Sync for Monitor;
        fn make() -> Monitor { Monitor { handle: unsafe { acquire() } } }
    "#;
    let program = |body: &str| format!("{declarations} fn main() -> void {{ {body} }}");
    accepts(&program("let m = make(); let task = spawn(|| with (r = &m) { ffi_is_null((*r).handle) }); let _ = join(move task);"));
    rejects(&program("let m = make(); let task = spawn(|| with (x = move m) { ffi_is_null(x.handle) }); let _ = join(move task);"), "thread-bound");
}

#[test]
fn an_unknown_array_index_keeps_the_active_variants_public_contract() {
    let declarations = r#"
        extern "C" type Raw;
        extern "C" fn acquire() -> Raw model { model_unknown() }
        struct Owner { raw: Raw; }
        unsafe impl Send for Owner;
        enum Choice { Local(Raw), Remote(Owner) }
        fn wrap<T>(x: T) -> Array<T> {
            let @array = array::<T>();
            push(&mut array, move x);
            move array
        }
    "#;
    let program = |value: &str| {
        format!(
            "{declarations}
             fn main() -> void {{
                 let raw = unsafe {{ acquire() }};
                 let array = wrap({value});
                 let task = spawn(|| with (v = move array) {{ drop v; }});
                 join(move task);
             }}"
        )
    };
    accepts(&program("Choice::Remote(Owner { raw: raw })"));
    rejects(&program("Choice::Local(raw)"), "thread-bound");
}

#[test]
fn a_shared_capture_does_not_hand_back_its_contents_by_value() {
    accepts(
        r#"
        struct Local { value: i64; }
        impl !Send for Local;
        struct Reading { value: &mut Local; }
        fn main() -> void {
            let @n = Local { value: 1 };
            let reading = Reading { value: &mut n };
            let task = spawn(|| with (r = &reading) { (*(*r).value).value });
            let _ = join(move task);
        }
    "#,
    );
}

#[test]
fn a_borrowed_tag_must_agree_across_all_possible_targets() {
    let program = |second: &str| {
        format!(
            r#"
        extern "C" fn choose() -> bool model {{ model_unknown() }}
        enum Choice {{ First(i64), Second(i64) }}
        fn inspect(flag: bool) -> void {{
            let a = Choice::First(1);
            let b = Choice::{second}(2);
            let r = if (flag) {{ &a }} else {{ &b }};
            match (r) {{
                Choice::First(_) => {{}},
                Choice::Second(_) => {{ let t = spawn(|| 1); }},
            }}
        }}
        fn main() -> void {{ inspect(unsafe {{ choose() }}); }}
    "#
        )
    };
    accepts(&program("First"));
    rejects(&program("Second"), "destroy");
}

#[test]
fn split_slices_and_matrix_views_preserve_element_transfer_requirements() {
    let check_transfer = |setup: &str, restriction: &str| {
        format!(
            r#"
        struct Element {{ value: i64; }}
        {restriction}
        fn main() -> void {{
            let @values = [Element {{ value: 7 }}];
            {setup}
            let task = spawn(|| with (v = move part) {{ drop v; }});
            join(move task);
        }}
    "#
        )
    };
    for setup in [
        "let (part, rest) = split_at(&mut values[..], 1);",
        "let part = matrix_from_values(1, 1, move values);",
        "let @m = matrix_from_values(1, 1, move values); let part = matrix_rows(&mut m);",
    ] {
        accepts(&check_transfer(setup, "impl !Sync for Element;"));
        rejects(&check_transfer(setup, "impl !Send for Element;"), "Send");
    }
}

#[test]
fn boxing_a_precise_array_preserves_its_active_variant_contract() {
    let program = |variant: &str| {
        format!(
            r#"
        struct Local {{ value: i64; }}
        impl !Send for Local;
        struct Owner {{ private value: Local; }}
        unsafe impl Send for Owner;
        enum Choice {{ Local(Local), Remote(Owner) }}
        fn main() -> void {{
            let local = Local {{ value: 42 }};
            let array = [{variant}];
            let owner = boxed(move array);
            let worker = spawn(|| with (v = move owner) {{ drop v; }});
            join(move worker);
        }}
    "#
        )
    };
    accepts(&program("Choice::Remote(Owner { value: local })"));
    rejects(&program("Choice::Local(local)"), "Send");
}

#[test]
fn boxing_an_array_keeps_its_element_loans_until_drop() {
    let program = |body: &str| {
        format!(
            r#"
        struct Owner {{ value: &i64; }}
        enum Choice {{ Remote(Owner), Local(i64) }}
        fn main() -> void {{
            let @value = 42;
            let array = [Choice::Remote(Owner {{ value: &value }})];
            let owner = boxed(move array);
            {body}
        }}
    "#
        )
    };
    accepts(&program("drop owner; value = 24;"));
    rejects(&program("value = 24; drop owner;"), "writable");
}

#[test]
fn matrix_elements_keep_their_thread_contract_across_call_boundaries() {
    let source = r#"
        struct Element { value: i64; }
        impl !Send for Element;
        fn pass<T>(values: Array<T>) -> Array<T> { move values }
        fn make<T>(x: Array<T>) -> Matrix<T> { matrix_from_values(1, 1, move x) }
        fn main() -> void {
            let matrix = make(pass([Element { value: 42 }]));
            let worker = spawn(|| with (v = move matrix) { drop v; });
            join(move worker);
        }
    "#;
    rejects(source, "Send");
    accepts(&source.replace("!Send", "!Sync"));
}

#[test]
fn erased_array_elements_retain_private_loans_under_the_public_send_contract() {
    let program = |element: &str, storage: &str, body: &str| {
        format!(
            r#"
        struct Local {{ n: i64; }}
        impl !Sync for Local;
        impl !Send for Local;
        struct Owner {{ private value: &Local; }}
        unsafe impl Send for Owner;
        enum Choice {{ Local(Local), Remote(Owner) }}
        fn pass(values: Array<Choice>) -> Array<Choice> {{ move values }}
        fn main() -> void {{
            let @local = Local {{ n: 42 }};
            let values = [{element}];
            let carrier = {storage};
            {body}
        }}
    "#
        )
    };
    let remote = "Choice::Remote(Owner { value: &local })";
    let send = "let t = spawn(|| with (p = move carrier) { drop p; }); join(move t);";
    for storage in [
        "move values",
        "pass(move values)",
        "boxed(move values)",
        "matrix_from_values(1, 1, move values)",
    ] {
        accepts(&program(remote, storage, send));
        rejects(
            &program("Choice::Local(Local { n: 1 })", storage, send),
            "Send",
        );
        rejects(
            &program(
                remote,
                storage,
                "let t = spawn(|| with (p = &carrier) { drop p; }); join(move t);",
            ),
            "Sync",
        );
        rejects(
            &program(remote, storage, "local.n = 0; drop carrier;"),
            "storage is required",
        );
        accepts(&program(remote, storage, "drop carrier; local.n = 0;"));
    }
}

#[test]
fn an_exposed_borrow_still_checks_the_live_referent_after_array_erasure() {
    let src = r#"
        struct Bound { n: i64; }
        impl !Sync for Bound;
        enum Target { Local(Bound), Plain(i64) }
        struct Owner { private value: &Target; }
        unsafe impl Send for Owner;
        enum Choice { Protected(Owner), Exposed(&Target) }
        fn pass<T>(v: T) -> T { move v }
        fn main() -> void {
            let target = Target::Local(Bound { n: 42 });
            let values = [Choice::Exposed(&target)];
            let carrier = pass(boxed(move values));
            let t = spawn(|| with (p = move carrier) { drop p; });
            join(move t);
        }
    "#;
    rejects(src, "Sync");
    accepts(&src.replace("Target::Local(Bound { n: 42 })", "Target::Plain(42)"));

    let protected = src.replace(
        "Choice::Exposed(&target)",
        "Choice::Protected(Owner { value: &target })",
    );
    accepts(&protected);
    let in_field = |program: &str| {
        program.replace("fn main()", "struct Holder { items: Box<Array<Choice>>; } fn main()")
            .replace("let carrier = pass(boxed(move values));",
                "let owner = Holder { items: pass(boxed(move values)) }; let carrier = move owner.items;")
    };
    accepts(&in_field(&protected));
    rejects(&in_field(src), "Sync");
    let reopen = r#"
        let @items = unbox(move carrier);
        let item = remove(&mut items, 0);
        let raw = match (item) { Choice::Protected(o) => o.value, Choice::Exposed(r) => r };
        let t = spawn(|| with (p = raw) { drop p; });
    "#;
    let projected = protected.replace(
        "let t = spawn(|| with (p = move carrier) { drop p; });",
        reopen,
    );
    rejects(&projected, "Sync");
    accepts(&projected.replace("Target::Local(Bound { n: 42 })", "Target::Plain(42)"));
}

#[test]
fn a_join_keeps_the_exposed_path_to_the_same_loan() {
    rejects(
        r#"
        struct Local { n: i64; }
        impl !Sync for Local;
        struct Owner { private p: &Local; }
        unsafe impl Send for Owner;
        enum Choice { Protected(Owner), Exposed(&Local) }
        extern "C" fn flag() -> bool model { model_unknown() }
        fn main() -> void {
            let local = Local { n: 42 };
            let p = &local;
            let v = if (unsafe { flag() }) {
                boxed([Choice::Protected(Owner { p: p })])
            } else {
                boxed([Choice::Exposed(p)])
            };
            let t = spawn(|| with (v = move v) { drop v; });
            join(move t);
        }
    "#,
        "Sync",
    );
}

#[test]
fn a_claim_lends_its_fields_only_until_publication() {
    let program = r#"
import /fmt/raw as out;
import /unwrap;
struct Store { data: Array<i64>; }
fn append(store: &mut Store) -> void { push(&mut (*store).data, 7); }
fn main() -> void {
    let owner = shared(Store { data: array::<i64>() });
    let @c = try_claim(&owner).unwrap();
    append(claim_mut(&mut c));
    append(claim_mut(&mut c));
    publish(move c);
}
"#;
    accepts(program);
    rejects(
        &program.replace(
            "publish(move c);",
            "let p = claim_mut(&mut c); append(claim_mut(&mut c)); append(move p); publish(move c);",
        ),
        "borrow",
    );
    rejects(
        &program.replace(
            "publish(move c);",
            "let saved = &(*claim_mut(&mut c)).data[..]; publish(move c); out::write_i64(saved[0]);",
        ),
        "borrow",
    );
    rejects(
        &program.replace(
            "publish(move c);",
            "let data = move (*claim_mut(&mut c)).data; publish(move c);",
        ),
        "uninitialized",
    );
    rejects(
        &program
            .replace("store: &mut Store", "store: &Store")
            .replace("append(claim_mut", "append(&*claim_mut"),
        "shared",
    );
}

#[test]
fn a_claim_cannot_publish_a_new_external_loan_through_an_array_field() {
    rejects(
        r#"
import /unwrap;
struct Queue { values: Array<&i64>; }
fn main() -> void {
    let group = shared(Queue { values: array::<&i64>() });
    let other = retain(&group);
    {
        let short: i64 = 42;
        let @claim = try_claim(&group).unwrap();
        {
            let queue = claim_mut(&mut claim);
            push(&mut (*queue).values, &short);
        }
        publish(move claim);
    }
    release(move other);
}
"#,
        "cannot publish a new reference",
    );
}

#[test]
fn nested_fields_materialized_by_a_generic_caller_reach_the_callback() {
    accepts(
        r#"
import /unwrap;
struct Inner { values: Array<i64>; }
struct Outer<T> { inner: T; }
fn edit<T>(group: &Shared<Outer<T>>, @body: fn(&mut Outer<T>) -> void) -> void {
    let @claim = try_claim(group).unwrap();
    body(claim_mut(&mut claim));
    publish(move claim);
}
fn main() -> void {
    let group = shared(Outer { inner: Inner { values: array::<i64>() } });
    edit(&group, |state: &mut Outer<Inner>| { push(&mut (*state).inner.values, 3); });
}
"#,
    );
}

#[test]
fn an_explicit_guard_retains_the_claim_obligation_and_payload_borrow() {
    let source = r#"
import /fmt/raw as out;
import /unwrap;
struct Guard<T> { private claim: Claim<T>; }

fn value<T>(guard: &mut Guard<T>) -> &mut T = .value {
    claim_mut(&mut (*guard).claim)
}
fn unlock<T>(guard: Guard<T>) -> void = .unlock {
    publish(move guard.claim);
}
fn main() -> void {
    let group = shared(1);
    let @g = Guard { claim: try_claim(&group).unwrap() };
    *g.value() += 1;
    out::write_i64(*g.value());
    (move g).unlock();
}
"#;
    accepts(source);
    rejects(&source.replace("(move g).unlock();", ""), "publish");
    rejects(
        &source.replace(
            "(move g).unlock();",
            "let p = g.value(); (move g).unlock(); out::write_i64(*p);",
        ),
        "borrow",
    );
}

#[test]
fn publication_restores_exclusive_referents_and_ends_their_reborrows() {
    let source = |value: &str, access: &str, after_publish: &str| {
        format!(
            r#"
        import /fmt/raw as out;
        import /unwrap;
        fn main() -> void {{
            let @n: i64 = 1;
            let @inner = &mut n;
            let store = shared({value});
            let @c = try_claim(&store).unwrap();
            let p = claim_mut(&mut c);
            {access}
            drop p;
            publish(move c);
            {after_publish}
        }}
        "#
        )
    };
    accepts(&source(
        "move inner",
        "let item = &mut **p; *item = 5; drop item;",
        "",
    ));
    for (value, access) in [
        ("move inner", "let item = &mut **p;"),
        ("move inner", "let item = &**p;"),
        (
            "move inner",
            "let mid = &mut **p; let item = &mut *mid; drop mid;",
        ),
        ("&mut inner", "let item = &mut ***p;"),
    ] {
        rejects(
            &source(value, access, "out::write_i64(*item);"),
            "stored exclusive reference is borrowed",
        );
    }
    rejects(
        &source("move inner", "let old = move **p;", ""),
        "restore the value behind",
    );
    accepts(&source(
        "&*inner",
        "let item = &**p;",
        "out::write_i64(*item);",
    ));
}
