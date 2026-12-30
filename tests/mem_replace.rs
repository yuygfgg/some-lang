//! Ownership and cleanup across /mem transfers.

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

fn returns(source: &str, expected: &[u8]) {
    #[cfg(feature = "native")]
    native::expect(
        &program::checked("mem.lang", source),
        &[false, true],
        0,
        expected,
    );
    #[cfg(not(feature = "native"))]
    assert_eq!(program::run("mem.lang", source), expected);
}

fn rejects(source: &str, expected: CapabilityCode) {
    let errors = program::capability_rejection("mem.lang", source);
    assert!(
        errors
            .iter()
            .any(|d| d.code == DiagnosticCode::Capability(expected)),
        "{errors:?}"
    );
}

#[test]
fn replacement_preserves_both_destructors_and_evaluates_the_input_first() {
    returns(
        r#"
        import /fmt/raw as out;
        import /mem as mem;
        struct Token { id: i64; }
        drop(t: &mut Token) { out::write_i64((*t).id); }
        struct Owner { token: Token; }
        drop(o: &mut Owner) { out::write_bytes("owner"); }
        fn make() -> Token { out::write_bytes("make"); Token { id: 2 } }
        fn fail() -> Result<Token, void> { Result::Err(()) }
        fn attempt(o: &mut Owner) -> Result<void, void> {
            let old = mem::replace(&mut (*o).token, fail()?);
            Result::Ok(())
        }
        fn main() -> void {
            let @o = Owner { token: Token { id: 1 } };
            let _ = attempt(&mut o);
            let old = mem::replace(&mut o.token, make());
            out::write_bytes("|");
            drop old;
            out::write_bytes("|");
            drop o;
        }
        "#,
        b"make|1|owner2",
    );
}

#[test]
fn take_leaves_a_complete_empty_option_and_can_run_twice() {
    returns(
        r#"
        import /fmt/raw as out;
        import /iter;
        import /mem as mem;
        import /unwrap;
        fn main() -> void {
            let @v = Option::Some(boxed(4));
            out::write_i64(unbox(mem::take(&mut v).unwrap()));
            match (mem::take(&mut v)) {
                Option::Some(x) => abort(),
                Option::None => out::write_bytes("empty"),
            }
            let _ = mem::replace(&mut v, Option::Some(boxed(9)));
            out::write_i64(unbox((move v).unwrap()));
        }
        "#,
        b"4empty9",
    );
}

const GUARD: &str = r#"
    import /fmt/raw as out;
    import /mem;
    import /unwrap;
    struct Guard<T> { held: Option<Claim<T>>; }
    fn value<T>(g: &mut Guard<T>) -> &mut T = .value {
        match (&mut (*g).held) {
            Option::Some(claim) => claim_mut(move claim),
            Option::None => abort(),
        }
    }
    drop<T>(g: &mut Guard<T>) {
        match ((*g).held.take()) {
            Option::Some(claim) => publish(move claim),
            Option::None => out::write_bytes("empty"),
        }
    }
"#;

fn guard_program(body: &str) -> String {
    [GUARD, body].concat()
}

#[test]
fn guard_releases_a_claim_on_error_and_cannot_drop_while_borrowed() {
    let source = guard_program(
        r#"
    fn update(store: &Shared<i64>) -> Result<void, void> {
        let @g = Guard { held: try_claim(store) };
        *g.value() = 7;
        let other = Guard { held: try_claim(store) };
        Result::Err(())
    }
    fn main() -> void {
        let store = shared(5);
        let _ = update(&store);
        let @reader = try_claim(&store).unwrap();
        out::write_i64(*claim_mut(&mut reader));
        publish(move reader);
    }
    "#,
    );
    returns(&source, b"empty7");
    rejects(
        &source.replace("*g.value() = 7;", "let p = g.value(); drop g; *p = 7;"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn early_exit_releases_a_payload_reborrow_before_publishing_the_guard() {
    let source = guard_program(
        r#"
        gen lend<T>(handle: &mut Shared<Option<T>>) -> &mut T {
            let @g = Guard { held: try_claim(&*handle) };
            match (g.value()) {
                Option::Some(item) => { yield move item; },
                Option::None => abort(),
            }
        }
        fn main() -> void {
            let @handle = shared(Option::Some(7));
            {
                let @items = lend(&mut handle);
                for (item in &mut items) { *item += 1; break; }
            }
            let @claim = try_claim(&handle).unwrap();
            out::write_i64((*claim_mut(&mut claim)).unwrap());
            publish(move claim);
        }
        "#,
    );
    returns(&source, b"8");
    let escape = source.replace(
        "for (item in &mut items) { *item += 1; break; }",
        "let item = items.next().unwrap(); drop items; *item += 1;",
    );
    rejects(&escape, CapabilityCode::ConflictingBorrow);
}

#[test]
fn dropping_a_frame_cannot_skip_an_explicit_publish_after_yield() {
    rejects(
        r#"
        import /unwrap;
        gen pending(h: &Shared<i64>) -> i64 {
            let claim = try_claim(h).unwrap();
            yield 1;
            publish(move claim);
        }
        fn main() -> void {
            let handle = shared(1);
            let @items = pending(&handle);
            let _ = items.next();
            drop items;
        }
        "#,
        CapabilityCode::InvalidClaim,
    );
}

#[test]
fn a_scoped_loan_ends_before_the_guard_releases_its_claim() {
    let source = guard_program(
        r#"
        fn main() -> void {
            let store = shared(3);
            {
                let @g = Guard { held: try_claim(&store) };
                let p = g.value();
                *p += 4;
            }
            let @reader = try_claim(&store).unwrap();
            out::write_i64(*claim_mut(&mut reader));
            publish(move reader);
        }
    "#,
    );
    returns(&source, b"7");
    let escape = source
        .replace("let store", "let @p: &mut i64; let store")
        .replace("let p = g.value();", "p = g.value();")
        .replace("let @reader", "*p += 1; let @reader");
    rejects(&escape, CapabilityCode::ConflictingBorrow);
}

#[test]
fn a_guard_can_lend_external_storage_only_until_publication() {
    let source = guard_program(
        r#"
        fn update(store: &Shared<&mut i64>) -> void {
            let @g = Guard { held: try_claim(store) };
            let p = g.value();
            **p += 1;
        }
        fn main() -> void {
            let @n: i64 = 4;
            {
                let store = shared(&mut n);
                let child = spawn(|| with (s = &store) update(s));
                join(move child);
                update(&store);
            }
            out::write_i64(n);
        }
    "#,
    );
    returns(&source, b"6");
    rejects(
        &source.replace(
            "**p += 1;",
            "let out = &mut **p; drop p; drop g; *out += 1;",
        ),
        CapabilityCode::InvalidClaim,
    );
}

#[test]
fn the_last_claim_returns_access_to_the_external_lender() {
    let source = guard_program(
        r#"
        import /fmt/raw as out;
        fn main() -> void {
            let @n: i64 = 4;
            let store = shared(&mut n);
            let @g = Guard { held: try_claim(&store) };
            drop store;
            **g.value() += 2;
            drop g;
            out::write_i64(n);
        }
    "#,
    );
    returns(&source, b"6");
    rejects(
        &source.replace("drop store;", ""),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn a_boxed_guard_runs_the_hook_before_destroying_its_claim() {
    let source = r#"
        import /fmt/raw as out;
        import /mem;
        import /unwrap;
        struct Guard<T> { held: Option<Claim<T>>; }
        drop<T>(g: &mut Guard<T>) {
            let owner = (*g).held.take().unwrap();
            publish(move owner);
        }
        fn main() -> void {
            let store = shared(6);
            let g = boxed(Guard { held: Option::Some(try_claim(&store).unwrap()) });
            drop g;
            let @reader = try_claim(&store).unwrap();
            out::write_i64(*claim_mut(&mut reader));
            publish(move reader);
        }
    "#;
    returns(source, b"6");
    rejects(
        &source.replace("publish(move owner);", "drop owner;"),
        CapabilityCode::InvalidClaim,
    );
}

#[test]
fn completion_obligations_follow_the_value_even_when_the_slot_becomes_empty() {
    let source = r#"
        import /fmt/raw as out;
        import /mem;
        import /unwrap;
        fn main() -> void {
            let store = shared(1);
            let @v = try_claim(&store);
            let c = v.take().unwrap();
            publish(move c);
            let @work = Option::Some(spawn(|| 5));
            let h = work.take().unwrap();
            out::write_i64(join(move h));
        }
    "#;
    returns(source, b"5");
    rejects(
        &source.replace("publish(move c);", "drop c;"),
        CapabilityCode::InvalidClaim,
    );
    rejects(
        &source.replace("out::write_i64(join(move h));", "drop h;"),
        CapabilityCode::UnjoinedTask,
    );
    rejects(
        "import /mem; fn main() -> void {
            let s = shared(1);
            let @v = Option::None;
            let _ = replace(&mut v, try_claim(&s));
            drop v;
        }",
        CapabilityCode::InvalidClaim,
    );
}

#[test]
fn each_mutable_reference_keeps_its_own_loan() {
    let source = r#"
        import /fmt/raw as out;
        import /mem;
        fn main() -> void {
            let @a: i64 = 1;
            let @b: i64 = 2;
            let @v = &mut a;
            let old = replace(&mut v, &mut b);
            *old = 3;
            *v = 4;
            drop old;
            a = 5;
            drop v;
            out::write_i64(a);
            out::write_i64(b);
        }
    "#;
    returns(source, b"54");
    for write in ["a = 8;", "b = 8;"] {
        rejects(
            &source.replace("*old = 3;", write),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn a_replacement_cannot_move_a_suspended_self_borrow() {
    rejects(
        "import /mem;
         gen phases() -> i64 {
            let @n = 40;
            let saved = &mut n;
            yield *saved;
            drop saved;
         }
         fn main() -> void {
            let @g = phases();
            let item = g.next();
            let old = replace(&mut g, phases());
         }",
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn neither_the_active_receiver_nor_an_ordinary_move_gets_the_field_exception() {
    rejects(
        "import /mem;
         struct G { n: i64; }
         fn update<T>(slot: &mut T, value: T) -> T { replace(slot, move value) }
         drop(g: &mut G) { let old = update(g, G { n: 2 }); }
         fn main() -> void { let g = G { n: 1 }; }",
        CapabilityCode::DestructorRestriction,
    );
    rejects(
        "struct G { n: Box<i64>; }
         drop(g: &mut G) {}
         fn replace<T>(slot: &mut T, value: T) -> T {
             let old = move *slot;
             *slot = move value;
             move old
         }
         fn main() -> void {
             let @g = G { n: boxed(1) };
             let old = replace(&mut g.n, boxed(2));
         }",
        CapabilityCode::DestructorRestriction,
    );
}

#[test]
fn replacement_requires_a_complete_exclusive_target() {
    let source = "import /fmt/raw as out;
        import /mem;
        struct Pair { a: i64; b: i64; }
        fn main() -> void {
            let @v = Pair { a: 1, b: 2 };
            drop v.a;
            let old = replace(&mut v, Pair { a: 3, b: 4 });
            out::write_i64(old.a);
        }";
    rejects(source, CapabilityCode::PartialInitialization);
    rejects(
        &source
            .replace("drop v.a;", "let r = &v;")
            .replace("out::write_i64(old.a);", "out::write_i64((*r).a);"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn a_loan_moves_out_of_an_option_without_leaving_an_extra_holder() {
    let source = r#"
        import /fmt/raw as out;
        import /mem;
        import /unwrap;
        fn main() -> void {
            let @n: i64 = 1;
            let @value = Option::Some(&mut n);
            let old = value.take().unwrap();
            *old = 3;
            drop old;
            n = 7;
            drop value;
            out::write_i64(n);
        }
    "#;
    returns(source, b"7");
    rejects(
        &source
            .replace("drop old;", "")
            .replace("out::write_i64(n);", "out::write_i64(*old);"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn indexed_target_is_evaluated_once_and_each_loop_iteration_returns_its_own_value() {
    returns(
        r#"
        import /fmt/raw as out;
        import /mem;
        fn index() -> usize { out::write_bytes("i"); 1 }
        fn main() -> void {
            let @values = [boxed(1), boxed(2)];
            for (i in 0..3) {
                let old = replace(&mut values[index()], boxed(8));
                out::write_i64(unbox(move old));
            }
            out::write_i64(*values[0]);
            out::write_i64(*values[1]);
        }
        "#,
        b"i2i8i818",
    );
}

#[test]
fn generic_array_field_replacement_returns_each_destructor_to_its_owner() {
    returns(
        r#"
        import /fmt/raw as out;
        import /mem;
        import /unwrap;

        struct Token { n: i64; }
        drop(t: &mut Token) { out::write_i64((*t).n); }
        struct Group<T> { items: Array<Option<T>>; count: i64; }

        fn exchange<T>(g: &mut Group<T>, i: usize, item: T) -> Option<T> {
            replace(&mut (*g).items[i], Option::Some(move item))
        }
        fn extract<T>(g: &mut Group<T>, i: usize) -> Option<T> {
            take(&mut (*g).items[i])
        }
        fn main() -> void {
            let @g = Group { items: array::<Option<Token>>(), count: 42 };
            push(&mut g.items, Option::Some(Token { n: 3 }));
            let old = exchange(&mut g, 0, Token { n: 5 }).unwrap();
            out::write_bytes("|");
            drop old;
            let last = extract(&mut g, 0).unwrap();
            out::write_bytes("|");
            drop last;
            out::write_bytes("|");
            out::write_i64(g.count);
        }
        "#,
        b"|3|5|42",
    );
}

#[test]
fn returning_a_borrow_of_an_indexed_field_keeps_the_original_storage_pinned() {
    let source = r#"
        import /fmt/raw as out;
        struct Entry { n: i64; }
        fn field(v: &mut Entry) -> &mut i64 { &mut (*v).n }
        fn get(a: &mut Array<Entry>, i: usize) -> &mut i64 { field(&mut (*a)[i]) }
        fn main() -> void {
            let @xs = array::<Entry>();
            push(&mut xs, Entry { n: 1 });
            let item = get(&mut xs, 0);
            *item += 1;
            out::write_i64(*item);
        }
    "#;
    returns(source, b"2");
    rejects(
        &source.replace("*item += 1;", "clear(&mut xs); *item += 1;"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn replacing_a_table_moves_empty_callback_rows_with_their_owner() {
    let source = r#"
        import /fmt/raw as out;
        import /mem;
        struct Row { actions: Array<fn() -> i64>; }
        struct Table { rows: Array<Row>; }

        fn exchange(table: &mut Table, rows: Array<Row>) -> Array<Row> {
            replace(&mut (*table).rows, move rows)
        }

        fn show(@row: Row) -> void {
            if (len(&row.actions[..]) == 0) { out::write_i64(0); }
            else { out::write_i64(row.actions[0]()); }
        }

        fn main() -> void {
            let @table = Table { rows: [Row { actions: array() }] };
            let next = Row { actions: [|| with (n = boxed(5)) unbox(move n)] };
            let @first = exchange(&mut table, [move next]);
            show(remove(&mut first, 0));
            let @second = exchange(&mut table, [Row { actions: array() }]);
            show(remove(&mut second, 0));
            show(remove(&mut table.rows, 0));
        }
    "#;
    returns(source, b"050");
    rejects(
        &source.replace(
            "row.actions[0]());",
            "row.actions[0]()); let _ = row.actions[0]();",
        ),
        CapabilityCode::ConsumedCapture,
    );
}
