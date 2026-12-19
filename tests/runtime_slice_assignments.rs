//! An empty view retains its source without pinning sibling elements.

#[path = "support/program.rs"]
pub mod program;

use some_lang::driver::{build_runtime_program, check_main};
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine, ResourceErrorKind};

#[test]
fn overwriting_the_first_record_of_a_view_runs_each_hook_once() {
    let source = r#"
        import /fmt/raw as out;
        struct Slot { value: i64; }
        drop(item: &mut Slot) { out::write_i64((*item).value); }
        fn overwrite(items: &mut [Slot], v: i64) -> void {
            items[0] = Slot { value: v };
        }
        fn main() -> void {
            let @items = [Slot { value: 1 }, Slot { value: 2 }];
            overwrite(&mut items[..], 3);
            overwrite(&mut items[1..], 4);
            out::write_bytes("|");
            out::write_i64(items[0].value);
            out::write_i64(items[1].value);
            out::write_bytes("|");
            drop items;
        }
    "#;
    assert_eq!(program::run("overwrite.lang", source), b"12|34|34");
}

#[test]
fn selecting_another_element_preserves_the_vacant_first_element() {
    let source = r#"
        import /fmt/raw as out;
        struct Slot { value: i64; }
        fn swap(items: &mut [Slot]) -> void {
            let first = move items[0];
            items[0] = move items[1];
            items[1] = move first;
        }
        fn main() -> void {
            let @a = [Slot { value: 1 }, Slot { value: 2 }];
            swap(&mut a[..]);
            out::write_i64(a[0].value);
            out::write_i64(a[1].value);
        }
    "#;
    assert_eq!(program::run("swap.lang", source), b"21");
}

#[test]
fn removal_detaches_owned_fields_from_every_enclosing_array_borrow() {
    let source = r#"
        import /fmt/raw as out;
        struct Entry { key: Box<i64>; value: Box<i64>; }
        fn remove_value(items: &mut Array<Entry>, i: usize) -> Box<i64> {
            let removed = remove(items, i);
            move removed.value
        }
        fn remove_pair(items: &mut Array<Entry>) -> (Box<i64>, Box<i64>) {
            let removed = remove(items, 0);
            (move removed.key, move removed.value)
        }
        fn drain(items: &mut Array<Entry>) -> void {
            let a = remove_value(&mut *items, 1);
            out::write_i64(*a);
            drop a;
            let (key, value) = remove_pair(&mut *items);
            out::write_i64(*value);
            drop key;
            drop value;
            let b = remove_value(&mut *items, 0);
            out::write_i64(*b);
        }
        fn main() -> void {
            let @items = [
                Entry { key: boxed(1), value: boxed(4) },
                Entry { key: boxed(2), value: boxed(5) },
                Entry { key: boxed(3), value: boxed(6) },
            ];
            drain(&mut items);
            out::write_i64(len(&items[..]) as i64);
        }
    "#;
    assert_eq!(program::run("remove.lang", source), b"5460");
}

#[test]
fn empty_prefix_and_suffix_allow_moves_through_the_other_half() {
    let source = r#"
        import /fmt/raw as out;
        import /mem;
        import /unwrap;
        fn main() -> void {
            let @items = [Option::Some(boxed(7))];
            let (empty, whole) = split_at(&mut items[..], 0);
            let old = take(&mut whole[0]);
            out::write_i64(unbox((move old).unwrap()));
            out::write_i64(len(&*empty) as i64);
            match (recombine_slices(move empty, move whole)) {
                Result::Ok(v) => {
                    let (head, tail) = split_at(move v, 1);
                    let old = replace(&mut head[0], Option::Some(boxed(9)));
                    match (move old) {
                        Option::Some(bad) => abort(),
                        Option::None => out::write_i64(len(&*tail) as i64),
                    }
                    drop head;
                    drop tail;
                },
                Result::Err(pair) => abort(),
            }
            out::write_i64(unbox((move items[0]).unwrap()));
        }
    "#;
    assert_eq!(program::run("halves.lang", source), b"7009");
}

#[test]
fn a_surviving_empty_half_still_blocks_relocation_of_the_inline_source() {
    for (at, empty, other) in [(0, "left", "right"), (2, "right", "left")] {
        let source = format!(
            "import /fmt/raw as out;
            fn main() -> void {{
                let @items: [i64; 2] = [7, 9];
                let (left, right) = split_at(&mut items[..], {at});
                drop {other};
                let moved = move items;
                out::write_i64(len(&*{empty}) as i64);
            }}"
        );
        let program = program::compile("live_empty_half.lang", &source);
        let body = program::body_id(&program, "main");
        let runtime = build_runtime_program(&program);
        assert!(check_main(program, &Default::default()).is_err());

        // Exercise concrete loan checks independently of the static rejection.
        let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
        let outcome = machine.execute(body);
        assert!(
            matches!(&outcome, ExecutionOutcome::ResourceViolation { violation, .. }
                if violation.kind == ResourceErrorKind::MoveBlockedByLoan),
            "{source}\n{outcome:?}"
        );
    }
}
