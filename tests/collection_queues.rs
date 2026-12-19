//! Validate both ends of a deque and the ordering and ownership of a heap.

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

fn returns(name: &str, source: &str, expected: &[u8]) {
    #[cfg(feature = "native")]
    native::expect(&program::checked(name, source), &[false, true], 0, expected);
    #[cfg(not(feature = "native"))]
    assert_eq!(program::run(name, source), expected);
}

#[test]
fn deque_wraps_before_growth_and_reuses_storage_after_clear() {
    returns(
        "wrapped_deque.lang",
        r#"
        import /fmt/raw as out;
        import /collections;
        import /unwrap;

        fn main() -> void {
            let @q = deque_from([10, 20, 30]);
            if (q.pop_front().unwrap() != 10) { abort(); }
            q.push_back(40);
            q.push_front(5);
            q.push_front(4);
            if (q.len() != 5 || *q.front().unwrap() != 4 || *q.back().unwrap() != 40) {
                abort();
            }
            *q.front_mut().unwrap() = 9;
            *q.back_mut().unwrap() = 8;
            *q.get_mut(2).unwrap() = 7;
            let expected = [9, 5, 7, 30, 8];
            for (i in 0..q.len()) {
                if (*q.get(i).unwrap() != expected[i]) { abort(); }
            }
            match (q.get(5)) { Option::None => {}, _ => abort(), }
            match (q.get_mut(99)) { Option::None => {}, _ => abort(), }
            if (q.pop_front().unwrap() != 9 || q.pop_back().unwrap() != 8) { abort(); }
            q.clear();
            q.clear();
            if (!q.is_empty() || q.len() != 0) { abort(); }
            match (q.front()) { Option::None => {}, _ => abort(), }
            match (q.back_mut()) { Option::None => {}, _ => abort(), }
            match (q.pop_front()) { Option::None => {}, _ => abort(), }
            match (q.pop_back()) { Option::None => {}, _ => abort(), }
            q.push_front(6);
            out::write_i64(q.pop_back().unwrap());
            q.push_back(1);
            out::write_i64(q.pop_front().unwrap());
        }
        "#,
        b"61",
    );
}

#[test]
fn deque_rotations_move_boxes_and_traverse_them_in_logical_order() {
    returns(
        "deque_owners.lang",
        r#"
        import /fmt/raw as out;
        import /collections;
        import /unwrap;

        fn main() -> void {
            let @q = deque::<Box<i64>>();
            for (i in 0..19) {
                q.push_back(boxed(i));
                q.push_front(boxed(-i - 1));
            }
            // Rotate by one full length in total. Each end crosses slot zero.
            for (i in 0..51) {
                let item = q.pop_front().unwrap();
                q.push_back(move item);
            }
            for (i in 0..13) {
                let item = q.pop_back().unwrap();
                q.push_front(move item);
            }
            {
                let @view = q.iter();
                let @expected: i64 = -19;
                for (item in &mut view) {
                    if (**item != expected) { abort(); }
                    expected += 1;
                }
                if (expected != 19) { abort(); }
            }
            {
                let @view = q.iter_mut();
                for (item in &mut view) { **item += 19; }
            }
            let @owners = (move q).into_iter();
            let @count: i64 = 0;
            for (item in &mut owners) {
                if (unbox(move item) != count) { abort(); }
                count += 1;
            }
            out::write_i64(count);
        }
        "#,
        b"38",
    );
}

#[test]
fn taking_a_reference_keeps_its_lender_borrowed_after_the_deque_drops() {
    returns(
        "borrowed_item.lang",
        r#"
        import /fmt/raw as out;
        import /collections;
        import /unwrap;

        fn main() -> void {
            let @a: i64 = 1;
            let @b: i64 = 2;
            let @q = deque::<&mut i64>();
            q.push_back(&mut a);
            q.push_front(&mut b);
            let front = q.pop_front().unwrap();
            let back = q.pop_back().unwrap();
            drop q;
            *front += 3;
            *back += 7;
            drop front;
            drop back;
            out::write_i64(a);
            out::write_i64(b);
        }
        "#,
        b"85",
    );
}

#[test]
fn heap_retains_the_comparator_and_moves_each_box_to_the_caller() {
    returns(
        "box_heap.lang",
        r#"
        import /fmt/raw as out;
        import /collections;
        import /unwrap;

        fn main() -> void {
            let @calls: i64 = 0;
            {
                let @h = heap::<Box<i64>>(|a, b| with (n = &mut calls) {
                    *n += 1;
                    **a < **b
                });
                match (h.peek()) { Option::None => {}, _ => abort(), }
                match (h.pop()) { Option::None => {}, _ => abort(), }
                for (i in 0..65) { h.push(boxed((i * 11) % 65)); }
                if (h.len() != 65) { abort(); }
                for (i in 0..65) {
                    if (**h.peek().unwrap() != i || unbox(h.pop().unwrap()) != i) { abort(); }
                }
                if (!h.is_empty()) { abort(); }
                h.push(boxed(-7));
                h.clear();
                h.push(boxed(9));
                h.push(boxed(2));
                out::write_i64(unbox(h.pop().unwrap()));
                out::write_i64(unbox(h.pop().unwrap()));
            }
            // One comparison per level up and at most two per level down.
            if (calls == 0 || calls > 3 * 67 * 7) { abort(); }
        }
        "#,
        b"29",
    );
}

#[test]
fn heap_construction_uses_bottom_up_sifting() {
    returns(
        "heapify.lang",
        r#"
        import /collections;
        import /unwrap;

        fn main() -> void {
            let @calls: i64 = 0;
            {
                let @items = array::<i64>();
                for (i in 0..128) { push(&mut items, i); }
                let h = heap_from(move items, |a, b| with (n = &mut calls) {
                    *n += 1;
                    *a > *b
                });
                if (h.len() != 128 || *h.peek().unwrap() != 127) { abort(); }
            }
            if (calls == 0 || calls >= 2 * 128) { abort(); }
        }
        "#,
        b"",
    );
}

#[test]
fn heap_view_preserves_items_and_consumption_obeys_priority_with_ties() {
    returns(
        "ranked.lang",
        r#"
        import /fmt/raw as out;
        import /collections;
        import /iter;

        fn main() -> void {
            let h = heap_from([4, 7, 2, 7, 1], |a, b| *a > *b);
            {
                let @items = h.iter();
                let @total: i64 = 0;
                for (item in &mut items) { total += *item; }
                if (total != 21) { abort(); }
            }
            let ordered = (move h).into_iter().collect();
            for (score in move ordered) { out::write_i64(score); }
        }
        "#,
        b"77421",
    );
}

#[test]
fn growth_and_sifting_transfer_cleanup_without_destroying_live_items() {
    returns(
        "queue_cleanup.lang",
        r#"
        import /fmt/raw as out;
        import /collections;
        import /unwrap;

        struct Token { n: i64; }
        drop(t: &mut Token) { out::write_bytes("x"); }

        fn main() -> void {
            let @q = deque::<Token>();
            for (i in 0..6) { q.push_front(Token { n: i }); }
            let front = q.pop_front().unwrap();
            let back = q.pop_back().unwrap();
            out::write_i64(front.n);
            out::write_i64(back.n);
            drop front;
            drop back;
            out::write_bytes("|");
            q.clear();
            out::write_bytes("|");

            let @h = heap::<Token>(|a, b| (*a).n < (*b).n);
            for (i in 0..5) { h.push(Token { n: 4 - i }); }
            let first = h.pop().unwrap();
            out::write_i64(first.n);
            drop first;
            out::write_bytes("|");
            h.clear();
            out::write_bytes("|");
        }
        "#,
        b"50xx|xxxx|0x|xxxx|",
    );
}

#[test]
fn live_item_loans_prevent_reordering_or_lending_twice() {
    for (case, expected) in [
        (
            "let @q = deque_from([2, 3]); let p = q.front().unwrap();
             q.push_front(1); out::write_i64(*p);",
            CapabilityCode::ConflictingBorrow,
        ),
        (
            "let @q = deque_from([2, 3]); let p = q.get_mut(1).unwrap();
             q.clear(); *p += 1;",
            CapabilityCode::ConflictingBorrow,
        ),
        (
            "let @n: i64 = 1; let @q = deque::<&i64>(); q.push_back(&n);
             let p = q.pop_front().unwrap(); drop q; n = 8; out::write_i64(*p);",
            CapabilityCode::ConflictingBorrow,
        ),
        (
            "let @n: i64 = 1; let @q = deque::<&mut i64>(); q.push_front(&mut n);
             let p = q.pop_back().unwrap(); drop q; n = 8; *p += 1;",
            CapabilityCode::ConflictingBorrow,
        ),
        (
            "let @h = heap_from([1, 2], |a, b| *a < *b); let p = h.peek().unwrap();
             h.push(3); out::write_i64(*p);",
            CapabilityCode::ConflictingBorrow,
        ),
        (
            "let @q = deque_from([2, 3]); let @items = q.iter_mut();
             let p = items.next().unwrap(); let other = items.next().unwrap(); *p += *other;",
            CapabilityCode::GeneratorBorrow,
        ),
    ] {
        let source = format!("import /fmt/raw as out; import /collections; import /unwrap; fn main() -> void {{ {case} }}");
        let errors = program::capability_rejection("borrowed_queue.lang", &source);
        assert!(
            errors
                .iter()
                .any(|d| d.code == DiagnosticCode::Capability(expected)),
            "{case}\n{errors:?}"
        );
    }
}
