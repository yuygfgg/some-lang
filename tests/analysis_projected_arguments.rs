//! Field borrows after a function returns an aggregate without a precise layout.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, run};

#[test]
fn a_field_of_a_record_initialized_through_a_callback_can_be_borrowed() {
    let source = r#"
        import /unwrap;
        struct Record { size: i64; }
        fn read() -> Record {
            let @result: Option<Record> = Option::None;
            let @save = || with (out = &mut result) {
                *out = Option::Some(Record { size: 42 });
            };
            save();
            result.unwrap()
        }
        fn inspect(size: &i64) -> void { if (*size != 42) { abort(); } }
        fn main() -> void {
            let item = read();
            inspect(&item.size);
        }
    "#;
    run("record_field.lang", source);
    rejects(
        "vacant_field.lang",
        &source.replace(
            "inspect(&item.size);",
            "drop item.size; inspect(&item.size);",
        ),
    );
}

#[test]
fn a_callback_can_store_a_borrow_in_a_record_that_outlives_the_callback() {
    let source = r#"
        import /unwrap;
        struct Record { value: &i64; }
        fn read(input: &i64) -> Record {
            let @result: Option<Record> = Option::None;
            let @save = || with (out = &mut result, data = input) {
                *out = Option::Some(Record { value: data });
            };
            save();
            result.unwrap()
        }
        fn main() -> void {
            let @n = 42;
            let item = read(&n);
            if (*item.value != 42) { abort(); }
            n = 1;
        }
    "#;
    run("read_stored_borrow.lang", source);
    rejects(
        "invalidate_stored_borrow.lang",
        &source.replace("if (*item.value != 42) { abort(); }", "n = 1; drop item;"),
    );
}

#[test]
fn a_borrow_of_one_collected_element_can_cross_a_call() {
    let source = r#"
        import /iter;
        gen words() -> &[u8] { yield "a"; yield "b"; }
        fn inspect(word: &&[u8]) -> void { if ((*word)[0] != 98) { abort(); } }
        fn main() -> void {
            let fields = words().collect();
            inspect(&fields[1]);
        }
    "#;
    run("collected_element.lang", source);
    rejects(
        "vacant_element.lang",
        &source.replace(
            "inspect(&fields[1]);",
            "drop fields[1]; inspect(&fields[1]);",
        ),
    );
}
