//! Exercise /sync with real task parking, shared storage and automatic cleanup.

#[path = "support/native.rs"]
mod native;

use native::Backend;
use some_lang::driver::{check_main, compile_source, EXIT_SOURCE_ABORT};

fn returns(source: &str, expected: &[u8]) {
    native::for_each_command(source, &[false, true], |backend, mut command| {
        let workers: &[_] = match backend {
            Backend::Interpreter => &["1"],
            Backend::Native => &["1", "4"],
        };
        for count in workers {
            let result = native::run_command(command.env("SOME_WORKERS", count)).unwrap();
            assert!(
                result.status.success(),
                "{backend:?}, {count} workers: {result:?}"
            );
            assert_eq!(result.stdout, expected, "{backend:?}, {count} workers");
        }
    });
}

fn rejects(source: &str, code: &str) {
    let errors = compile_source("sync_check.lang", source)
        .and_then(|program| check_main(program, &Default::default()))
        .expect_err("invalid synchronization program");
    assert!(
        errors.iter().any(|e| e.code.code() == code),
        "{source}\n{errors:?}"
    );
}

#[test]
fn shared_callbacks_exclude_other_handles_only_until_return() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        import /unwrap;

        fn main() -> void {
            let h = shared(4);
            let before = h.try_with(|n| with (peer = h.clone()) {
                let t = spawn(|| with (other = move peer) {
                    let read = other.try_with(|x| *x);
                    let write = other.try_with_mut(|x| { *x = 0; true });
                    if (read.unwrap_or(0) != 0 || write.unwrap_or(false)) { abort(); }
                });
                join(move t);
                *n
            }).unwrap();
            out::write_i64(before);
            out::write_i64(h.try_with_mut(|n| { *n += 1; *n }).unwrap());
        }
        "#,
        b"45",
    );
}

#[test]
fn shared_callbacks_publish_on_error_and_return_owned_results() {
    returns(
        r#"
        import /fmt/raw as out;
        import /mem as mem;
        import /sync;
        import /unwrap;

        struct Data { item: Box<i64>; }
        impl !Sync for Data;
        fn fail() -> Result<void, i64> { Result::Err(3) }
        fn update(d: &mut Data) -> Result<void, i64> {
            *(*d).item += 2;
            fail()?;
            Result::Ok(())
        }

        fn main() -> void {
            let h = shared(Data { item: boxed(5) });
            let child = spawn(|| with (peer = h.clone()) {
                peer.try_with_mut(update).unwrap().unwrap_err()
            });
            out::write_i64(join(move child));
            let old = h.try_with_mut(|d| mem::replace(&mut (*d).item, boxed(9))).unwrap();
            out::write_i64(unbox(move old));
            out::write_i64(h.try_with(|d| *(*d).item).unwrap());
        }
        "#,
        b"379",
    );
}

#[test]
fn shared_callbacks_preserve_borrow_and_publication_checks() {
    for (operation, code) in [
        ("let _ = h.try_with(|n| { *n = 0; });", "C001"),
        ("let _ = h.try_with_mut(|n| move *n);", "C010"),
        (
            "let p = h.try_with(|n| n).unwrap(); out::write_i64(*p);",
            "C008",
        ),
        (
            "let p = h.try_with_mut(|n| move n).unwrap(); *p = 9;",
            "C008",
        ),
        (
            "let @r = &x;
             h.try_with(|n| with (dest = &mut r) { *dest = n; }).unwrap();
             out::write_i64(*r);",
            "C008",
        ),
        (
            "let slot = shared(&mut x);
             let p = slot.try_with_mut(|p| &mut **p).unwrap();
             *p += 1;",
            "C015",
        ),
        (
            "let local = shared(Local { n: 1 });
             let _ = local.try_with(|p| (*p).n);",
            "C016",
        ),
    ] {
        rejects(
            &format!(
                "import /fmt/raw as out;
                 import /sync;
                 import /unwrap;
                 struct Local {{ n: i64; }}
                 impl !Send for Local;
                 fn main() -> void {{
                     let @x: i64 = 0;
                     let h = shared(4);
                     {operation}
                 }}"
            ),
            code,
        );
    }
}

#[test]
fn a_failed_try_lock_leaves_a_unit_mutex_held_by_its_owner() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        import /unwrap;

        fn main() -> void {
            let m = mutex(());
            let g = m.lock();
            let t = spawn(|| with (p = &m) {
                match (p.try_lock()) {
                    Option::None => 1,
                    Option::Some(unexpected) => 0,
                }
            });
            out::write_i64(join(move t));
            match (m.try_lock()) {
                Option::None => {},
                Option::Some(unexpected) => abort(),
            }
            drop g;
            let again = m.try_lock().unwrap();
            out::write_bytes(" released");
        }
        "#,
        b"1 released",
    );
}

#[test]
fn publication_precedes_wakeup_and_cancellation_cannot_lose_a_grant() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        import /wait as w;
        import /unwrap;

        fn main() -> void {
            let m = mutex(0);
            let @first = m.lock();
            let started = w::event();
            let t = spawn(|| with (peer = &m, ready = &started) {
                w::signal(ready);
                let @next = peer.lock();
                if (!cancel_requested()) { abort(); }
                let n = next.value();
                if (*n != 37) { abort(); }
                *n += 5;
            });
            w::wait(&started);
            request_cancel(&t);
            *first.value() = 37;
            drop first;
            join(move t);
            let @g = m.try_lock().unwrap();
            out::write_i64(*g.value());
        }
        "#,
        b"42",
    );
}

#[test]
fn cloned_mutex_handles_serialize_updates_under_contention() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        struct Counter { n: i64; }
        impl !Sync for Counter;

        fn increment(m: &Mutex<Counter>) -> void {
            for (i in 0..16) {
                let @g = m.lock();
                (*g.value()).n += 1;
            }
        }
        fn main() -> void {
            let m = mutex(Counter { n: 0 });
            let @group = task_group();
            for (i in 0..8) {
                spawn_in(&mut group, || with (peer = m.clone()) increment(&peer));
            }
            join_group(move group);
            let @g = m.lock();
            out::write_i64((*g.value()).n);
        }
        "#,
        b"128",
    );
}

#[test]
fn the_last_handle_and_guard_restore_access_to_borrowed_storage() {
    let source = r#"
        import /fmt/raw as out;
        import /sync;
        struct Stats { n: i64; total: i64; }
        fn record(m: &Mutex<&mut Stats>, x: i64) -> void {
            let @g = m.lock();
            let p = g.value();
            (**p).n += 1;
            (**p).total += x;
        }
        fn main() -> void {
            let @stats = Stats { n: 0, total: 0 };
            {
                let m = mutex(&mut stats);
                let t = spawn(|| with (peer = m.clone()) record(&peer, 7));
                join(move t);
                record(&m, 5);
            }
            out::write_i64(stats.n);
            out::write_bytes(" ");
            out::write_i64(stats.total);
        }
    "#;
    returns(source, b"2 12");
    rejects(
        &source.replace("record(&m, 5);", "stats.n = 9; record(&m, 5);"),
        "C008",
    );
}

#[test]
fn error_propagation_releases_both_guards_and_preserves_updates() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        import /unwrap;
        fn fail() -> Result<void, i64> { Result::Err(3) }
        fn change(m: &Mutex<i64>, s: &Semaphore) -> Result<void, i64> {
            let permit = s.acquire();
            let @g = m.lock();
            *g.value() += 5;
            fail()?;
            Result::Ok(())
        }
        fn main() -> void {
            let m = mutex(2);
            let s = semaphore(1);
            out::write_i64(change(&m, &s).unwrap_err());
            let permit = s.try_acquire().unwrap();
            let @g = m.try_lock().unwrap();
            out::write_i64(*g.value());
        }
        "#,
        b"37",
    );
}

#[test]
fn a_guard_keeps_the_data_alive_after_all_mutex_handles_are_gone() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        import /mem as mem;
        struct Value { data: Box<i64>; }
        drop(v: &mut Value) { out::write_i64(*(*v).data); }
        fn main() -> void {
            let m = mutex(Value { data: boxed(3) });
            let copy = m.clone();
            let @g = m.lock();
            drop m;
            drop copy;
            *(*g.value()).data += 1;
            let old = mem::replace(&mut (*g.value()).data, boxed(5));
            out::write_i64(unbox(move old));
            out::write_bytes("|");
            drop g;
        }
        "#,
        b"4|5",
    );
}

#[test]
fn replacing_a_noncopyable_payload_returns_the_old_owner() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        import /mem as mem;
        import /unwrap;
        fn main() -> void {
            let m = mutex(boxed(3));
            let old = {
                let @g = m.lock();
                mem::replace(g.value(), boxed(5))
            };
            out::write_i64(unbox(move old));
            let @g = m.try_lock().unwrap();
            out::write_i64(**g.value());
        }
        "#,
        b"35",
    );
}

#[test]
fn moving_a_permit_allows_the_only_worker_to_run_the_releaser() {
    // No I/O or other events can contribute to the event park counter.
    let source = r#"
        import /sync;
        fn share_worker() -> void {
            let s = semaphore(1);
            let first = s.acquire();
            let t = spawn(|| with (p = move first) { drop p; });
            let second = s.acquire();
            join(move t);
        }
        fn main() -> void { join(spawn(|| share_worker())); }
    "#;
    native::for_each_command(source, &[false, true], |backend, mut command| {
        let result = native::run_command(
            command
                .env("SOME_WORKERS", "1")
                .env("SOME_SCHEDULER_STATS", "1"),
        )
        .unwrap();
        assert!(result.status.success(), "{backend:?}: {result:?}");
        if matches!(backend, Backend::Native) {
            let stats = String::from_utf8(result.stderr).unwrap();
            let count = |key: &str| {
                stats
                    .split_whitespace()
                    .find_map(|entry| entry.strip_prefix(key))
                    .unwrap()
                    .parse::<usize>()
                    .unwrap()
            };
            assert!(count("event_parks=") > 0, "{stats}");
            assert_eq!(count("parks="), count("wakes="), "{stats}");
        }
    });
}

#[test]
fn semaphore_clones_share_a_bounded_pool_across_suspensions() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        import /wait as w;
        import /unwrap;

        fn work(s: &Semaphore, count: &Atomic<i64>) -> void {
            let p = s.acquire();
            if (atomic_fetch_add(count, 1) >= 2) { abort(); }
            w::sleep_ms(1);
            if (atomic_fetch_sub(count, 1) < 1) { abort(); }
        }
        fn main() -> void {
            let s = semaphore(2);
            let @group = task_group();
            let active: Atomic<i64> = atomic(0);
            for (i in 0..10) {
                spawn_in(&mut group, || with (pool = s.clone(), count = &active) work(&pool, count));
            }
            join_group(move group);
            let a = s.try_acquire().unwrap();
            let b = s.try_acquire().unwrap();
            match (s.try_acquire()) {
                Option::Some(bad) => abort(),
                Option::None => out::write_i64(atomic_load(&active)),
            }
            drop s;
        }
        "#,
        b"0",
    );
}

#[test]
fn a_single_party_completes_every_round_immediately() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        fn main() -> void {
            let b = barrier(1);
            if (!b.wait()) { abort(); }
            if (!barrier_wait(&b)) { abort(); }
            out::write_bytes("ready");
        }
        "#,
        b"ready",
    );
}

#[test]
fn a_reusable_barrier_releases_all_parties_with_one_leader_per_round() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        fn worker(b: &Barrier, arrivals: &Atomic<i64>, leaders: &Atomic<i64>) -> void {
            for (i in 0..8) {
                let round = i as i64;
                let _ = atomic_fetch_add(arrivals, 1);
                if (b.wait()) {
                    if (atomic_fetch_add(leaders, 1) != 2 * round) { abort(); }
                }
                // Everyone must see all arrivals before any task adds the next one.
                if (atomic_load(arrivals) != 6 * (round + 1)) { abort(); }
                if (b.wait()) {
                    if (atomic_fetch_add(leaders, 1) != 2 * round + 1) { abort(); }
                }
            }
        }
        fn main() -> void {
            let gate = barrier(6);
            let arrivals: Atomic<i64> = atomic(0);
            let leaders: Atomic<i64> = atomic(0);
            let @group = task_group();
            for (i in 0..6) {
                spawn_in(&mut group, || with (b = gate.clone(), a = &arrivals, n = &leaders) {
                    worker(&b, a, n);
                });
            }
            drop gate;
            join_group(move group);
            out::write_i64(atomic_load(&arrivals));
            out::write_bytes(" ");
            out::write_i64(atomic_load(&leaders));
        }
        "#,
        b"48 16",
    );
}

#[test]
fn zero_capacity_aborts_at_construction() {
    for constructor in ["semaphore(0)", "barrier(0)"] {
        let source = format!("import /sync; fn main() -> void {{ let s = {constructor}; }}");
        native::for_each_command(&source, &[false], |backend, mut command| {
            let result = native::run_command(&mut command).unwrap();
            assert_eq!(
                result.status.code(),
                Some(EXIT_SOURCE_ABORT),
                "{backend:?}: {result:?}"
            );
        });
    }
}

#[test]
fn private_state_and_owned_grants_cannot_be_copied_or_bypassed() {
    for operation in [
        "let m = mutex(1); let raw = try_claim(&m.state);",
        "let m = mutex(1); let p = m.gate.acquire();",
        "let g = mutex(1).lock(); let other = g.clone();",
        "let p = semaphore(1).acquire(); let other = p.clone();",
        "let p = semaphore(1).acquire(); let other = p;",
    ] {
        rejects(
            &format!("import /sync; fn main() -> void {{ {operation} }}"),
            "T001",
        );
    }
}

#[test]
fn a_guard_cannot_publish_while_the_payload_is_borrowed() {
    for operation in [
        "let p = g.value(); drop g; *p = 2;",
        "let p = g.value(); let q = g.value(); *p = 1; *q = 2;",
    ] {
        rejects(
            &format!("import /sync; fn main() -> void {{ let m = mutex(1); let @g = m.lock(); {operation} }}"),
            "C008",
        );
    }
    rejects(
        "import /sync;
         fn main() -> void {
             let @n: i64 = 1;
             let m = mutex(&mut n);
             let @g = m.lock();
             let p = g.value();
             let child = &mut **p;
             drop p;
             drop g;
             *child += 1;
         }",
        "C015",
    );
}

#[test]
fn a_mutex_does_not_grant_cross_thread_access_to_a_thread_bound_value() {
    for capture in ["&m", "m.clone()"] {
        rejects(
            &format!(
                "import /sync;
                 struct Local {{ n: i64; }}
                 impl !Send for Local;
                 fn main() -> void {{
                     let m = mutex(Local {{ n: 0 }});
                     let t = spawn(|| with (peer = {capture}) {{ let g = peer.lock(); }});
                     join(move t);
                 }}"
            ),
            "C016",
        );
    }
}

#[test]
fn mutex_guards_allow_map_growth_and_transfer_deque_items_between_tasks() {
    returns(include_str!("fixtures/collection_sync.lang"), b"12 264");
}

#[test]
fn a_guard_can_publish_an_array_after_restoring_the_moved_element() {
    let source = r#"
        import /sync;
        fn main() -> void {
            let m = mutex(array::<Array<i64>>());
            {
                let @g = m.lock();
                push(g.value(), [4, 5]);
                push(g.value(), [6]);
            }
            {
                let @g = m.lock();
                let rows = g.value();
                let row = move rows[0];
                rows[0] = move row;
            }
            let @g = m.lock();
            if (g.value()[0][1] != 5) { abort(); }
        }
    "#;
    returns(source, b"");
    for edit in [
        "let other = move rows[0]; rows[0] = move row;",
        "rows[1] = move row;",
    ] {
        rejects(&source.replace("rows[0] = move row;", edit), "C007");
    }
}

#[test]
fn a_guard_cannot_publish_an_incomplete_payload_or_release_a_live_entry() {
    rejects(
        r#"
        import /sync;
        fn main() -> void {
            let m = mutex([boxed(3)]);
            let @g = m.lock();
            let lost = move (*g.value())[0];
            drop g;
        }
        "#,
        "C007",
    );
    rejects(
        r#"
        import /sync;
        import /collections;
        import /unwrap;
        fn main() -> void {
            let m = mutex(map::<i64, i64>());
            let @g = m.lock();
            let _ = (*g.value()).insert(3, 5);
            let entry = (*g.value()).get_mut(3).unwrap();
            drop g;
            *entry = 6;
        }
        "#,
        "C008",
    );
}

#[test]
fn a_worker_can_drop_a_captured_guard_and_lock_a_send_only_value_again() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        struct State { n: i64; }
        impl !Sync for State;

        fn bump(m: &Mutex<State>) -> void {
            let @guard = m.lock();
            (*guard.value()).n += 1;
        }
        fn main() -> void {
            let m = mutex(State { n: 0 });
            let g = m.lock();
            let t = spawn(|| with (owned = move g, peer = &m) {
                drop owned;
                bump(peer);
            });
            bump(&m);
            join(move t);
            let @reader = m.lock();
            out::write_i64((*reader.value()).n);
        }
        "#,
        b"2",
    );
}

#[test]
fn a_heap_comparator_keeps_its_borrow_and_implementation_across_workers() {
    let source = r#"
        import /fmt/raw as out;
        import /sync;
        import /collections;
        import /unwrap;
        fn main() -> void {
            let @comparisons: i64 = 0;
            {
                let jobs = mutex(heap::<i64>(|left, right| with (n = &mut comparisons) {
                    *n += 1;
                    *left < *right
                }));
                let child = spawn(|| with (peer = jobs.clone()) {
                    let @g = peer.lock();
                    (*g.value()).push(8);
                    (*g.value()).push(3);
                });
                join(move child);
                let @g = jobs.lock();
                out::write_i64((*g.value()).pop().unwrap());
                out::write_i64((*g.value()).pop().unwrap());
            }
            out::write_i64(comparisons);
        }
    "#;
    returns(source, b"381");
    rejects(
        &source.replace("join(move child);", "join(move child); comparisons = 0;"),
        "C008",
    );
}

#[test]
fn a_shared_heap_drops_its_items_and_owned_comparator_once() {
    returns(
        r#"
        import /fmt/raw as out;
        import /collections;
        import /sync;
        import /unwrap;

        struct Item { n: i64; }
        drop(t: &mut Item) { out::write_bytes("i"); }
        struct Order { descending: bool; }
        drop(t: &mut Order) { out::write_bytes("o"); }

        fn main() -> void {
            {
                let queue = heap_from::<Item>(
                    [Item { n: 8 }, Item { n: 2 }, Item { n: 5 }],
                    |a, b| with (order = Order { descending: true }) {
                        if (order.descending) { (*a).n > (*b).n } else { (*a).n < (*b).n }
                    }
                );
                let jobs = mutex(move queue);
                let t = spawn(|| with (peer = jobs.clone()) {
                    let @g = peer.lock();
                    (*g.value()).push(Item { n: 9 });
                    let top = (*g.value()).pop().unwrap();
                    out::write_i64(top.n);
                });
                join(move t);
                let @g = jobs.lock();
                let top = (*g.value()).pop().unwrap();
                out::write_i64(top.n);
                drop top;
                out::write_bytes("|");
                (*g.value()).clear();
                out::write_bytes("|");
            }
            out::write_bytes(".");
        }
        "#,
        b"9i8i|ii|o.",
    );
}

#[test]
fn calling_a_closure_through_a_guard_preserves_mutable_state() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        fn main() -> void {
            let counter = mutex(|| with (n = 0) { n += 1; n });
            for (i in 0..3) {
                let @g = counter.lock();
                let p = g.value();
                out::write_i64((*p)());
            }
        }
        "#,
        b"123",
    );
}

#[test]
fn a_worker_can_call_the_closure_in_a_cloned_mutex() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        fn main() -> void {
            let counter = mutex(|| with (n = 0) { n += 1; n });
            let child = spawn(|| with (c = counter.clone()) {
                let @g = c.lock();
                let p = g.value();
                (*p)()
            });
            out::write_i64(join(move child));
            let @g = counter.lock();
            let p = g.value();
            out::write_i64((*p)());
        }
        "#,
        b"12",
    );
}

#[test]
fn an_update_through_another_handle_changes_the_possible_returned_borrow() {
    let source = r#"
        import /fmt/raw as out;
        import /sync;
        fn first(a: &i64, b: &i64) -> &i64 { a }
        fn second(a: &i64, b: &i64) -> &i64 { b }
        struct Picker { pick: fn(&i64, &i64) -> &i64; }
        fn main() -> void {
            let m = mutex(Picker { pick: first });
            let x: i64 = 1;
            let @y: i64 = 3;
            let peer = m.clone();
            let child = spawn(|| with (writer = move peer) {
                let @g = writer.lock();
                (*g.value()).pick = second;
            });
            join(move child);
            let @reader = m.lock();
            let item = (*reader.value()).pick(&x, &y);
            out::write_i64(*item);
        }
    "#;
    for program in [
        source.to_owned(),
        source.replace(
            "let peer = m.clone();",
            "let @handles = array::<Mutex<Picker>>();
             push(&mut handles, m.clone());
             let peer = remove(&mut handles, 0);",
        ),
    ] {
        returns(&program, b"3");
        rejects(
            &program.replace("out::write_i64(*item);", "y = 7; out::write_i64(*item);"),
            "C008",
        );
    }
}

#[test]
fn replacing_a_mutex_transfers_the_old_and_new_callback_origins_separately() {
    let source = r#"
        import /fmt/raw as out;
        import /mem;
        import /sync;
        fn first(a: &i64, b: &i64) -> &i64 { a }
        fn second(a: &i64, b: &i64) -> &i64 { b }
        struct Picker { select: fn(&i64, &i64) -> &i64; }
        struct Slot { held: Mutex<Picker>; }
        fn main() -> void {
            let @slot = Slot { held: mutex(Picker { select: first }) };
            let next = mutex(Picker { select: second });
            let old = replace(&mut slot.held, move next);
            let @x: i64 = 1;
            let @y: i64 = 3;
            {
                let @g = old.lock();
                let p = (*g.value()).select(&x, &y);
                y = 5;
                out::write_i64(*p);
            }
            let @g = slot.held.lock();
            let q = (*g.value()).select(&x, &y);
            x = 7;
            out::write_i64(*q);
        }
    "#;
    returns(source, b"15");
    rejects(&source.replace("y = 5;", "x = 5;"), "C008");
    rejects(&source.replace("x = 7;", "y = 7;"), "C008");
}

#[test]
fn distinct_handles_and_distinct_fields_keep_their_own_callbacks() {
    returns(
        r#"
        import /fmt/raw as out;
        import /sync;
        fn first(a: &i64, b: &i64) -> &i64 { a }
        fn second(a: &i64, b: &i64) -> &i64 { b }
        struct Pair {
            left: fn(&i64, &i64) -> &i64;
            right: fn(&i64, &i64) -> &i64;
        }
        fn main() -> void {
            let a = mutex(Pair { left: first, right: second });
            let b = mutex(Pair { left: second, right: first });
            let x: i64 = 1;
            let @y: i64 = 3;
            let @g = a.lock();
            let item = (*g.value()).left(&x, &y);
            y = 7;
            out::write_i64(*item);
            let @other = b.lock();
            out::write_i64(*(*other.value()).left(&x, &y));
        }
        "#,
        b"17",
    );
}

#[test]
fn a_replacement_heap_can_use_a_comparator_with_a_larger_environment() {
    returns(
        r#"
        import /fmt/raw as out;
        import /collections;
        import /mem;
        import /sync;
        import /unwrap;

        fn main() -> void {
            let jobs = mutex(heap::<i64>(|a, b| *a < *b));
            {
                let @g = jobs.lock();
                (*g.value()).push(3);
                (*g.value()).push(8);
                out::write_i64((*g.value()).pop().unwrap());
                let largest_first = true;
                let next = heap::<i64>(|a, b| {
                    if (largest_first) { *a > *b } else { *a < *b }
                });
                let _ = replace(g.value(), move next);
            }
            let @g = jobs.lock();
            (*g.value()).push(3);
            (*g.value()).push(8);
            out::write_i64((*g.value()).pop().unwrap());
        }
        "#,
        b"38",
    );
}
