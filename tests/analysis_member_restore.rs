//! A helper can move a value out of an array inside a borrowed record.
//! Only a write to the same position restores that member.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

fn rejects(source: &str, code: CapabilityCode) {
    let errors = program::capability_rejection("invalid_member.lang", source);
    assert!(
        errors
            .iter()
            .any(|error| error.code == DiagnosticCode::Capability(code)),
        "{source}\n{errors:?}"
    );
}

#[test]
fn a_nested_write_keeps_the_callers_array_and_its_other_fields() {
    let source = r#"
struct Row { items: Array<i64>; emit: fn() -> i64; }
struct Table { rows: Array<Row>; }
fn write(rows: &mut Array<Row>, i: usize, j: usize) -> void { rows[i].items[j] = 7; }
fn set(t: &mut Table, i: usize, j: usize) -> void { (*t).rows[i].items[j] = 8; }
fn main() -> void {
    let @n = 42;
    let @t = Table { rows: [
        Row { items: [1, 2], emit: || with (p = &n) *p },
        Row { items: [3], emit: || 9 },
    ] };
    write(&mut t.rows, 0, 1);
    set(&mut t, 1, 0);
    WRITE
    if (t.rows[0].items[1] != 7 || t.rows[1].items[0] != 8) { abort(); }
    if (t.rows[0].emit() != 42 || t.rows[1].emit() != 9) { abort(); }
}
"#;
    program::run("nested_update.lang", &source.replace("WRITE", ""));
    rejects(
        &source.replace("WRITE", "n = 3;"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn a_projected_array_or_its_parent_can_restore_a_moved_element() {
    let source = r#"
struct Bag { items: Array<Option<Box<i64>>>; }
struct Row { bag: Bag; }
fn take(items: &mut Array<Option<Box<i64>>>, i: usize) -> Option<Box<i64>> {
    let value = move items[i];
    REPAIR
    move value
}
fn pop(bag: &mut Bag) -> Option<Box<i64>> { take(&mut (*bag).items, 0) }
fn visit(rows: &mut Array<Row>, i: usize) -> Option<Box<i64>> {
    CALL
}
fn main() -> void {
    let @rows = [Row { bag: Bag { items: [Option::Some(boxed(7)), Option::Some(boxed(8))] } }];
    match (visit(&mut rows, 0)) {
        Option::Some(n) => { if (unbox(move n) != 7) { abort(); } },
        Option::None => abort(),
    }
    match (visit(&mut rows, 0)) {
        Option::Some(_) => abort(),
        Option::None => {},
    }
}
"#;
    for call in ["take(&mut rows[i].bag.items, 0)", "pop(&mut rows[i].bag)"] {
        let case = source.replace("CALL", call);
        program::run(
            "restored_member.lang",
            &case.replace("REPAIR", "items[i] = Option::None;"),
        );
        for repair in [
            "",
            "items[1] = Option::None;",
            "if (i != 0) { items[i] = Option::None; }",
        ] {
            rejects(
                &case.replace("REPAIR", repair),
                CapabilityCode::VacancyViolation,
            );
        }
    }
}

#[test]
fn a_projected_record_keeps_the_array_and_the_index_of_a_vacancy() {
    let source = r#"
struct Pair { left: Array<i64>; right: Array<i64>; }
struct Row { pair: Pair; }
fn replace(pair: &mut Pair, i: usize) -> i64 {
    let value = move (*pair).left[i];
    (*pair).left[i] = 8;
    value
}
fn visit(rows: &mut Array<Row>, i: usize) -> i64 {
    replace(&mut rows[i].pair, 0)
}
fn main() -> void {
    let @rows = [Row { pair: Pair { left: [7], right: [9] } }];
    if (visit(&mut rows, 0) != 7 || visit(&mut rows, 0) != 8) { abort(); }
    if (rows[0].pair.right[0] != 9) { abort(); }
}
"#;
    program::run("restored_left.lang", source);
    for write in ["(*pair).right[i] = 8;", "drop (*pair).left;"] {
        rejects(
            &source.replace("(*pair).left[i] = 8;", write),
            CapabilityCode::VacancyViolation,
        );
    }
}

#[test]
fn a_repaired_array_keeps_the_sibling_task_and_its_loan() {
    let source = r#"
struct Row { values: Array<i64>; job: Task<i64>; }
fn replace(items: &mut Array<i64>, index: usize) -> i64 {
    let item = move items[index];
    items[index] = 0;
    item
}
fn visit(rows: &mut Array<Row>, i: usize) -> i64 { replace(&mut rows[i].values, 0) }
fn main() -> void {
    let @n = 4;
    let @rows = [Row { values: [1], job: spawn(|| with (p = &n) *p) }];
    if (visit(&mut rows, 0) != 1) { abort(); }
    WRITE
    for (row in move rows) {
        if (join(move row.job) != 4) { abort(); }
    }
}
"#;
    let valid = source.replace("WRITE", "");
    program::run("repaired_task_row.lang", &valid);
    rejects(
        &source.replace("WRITE", "n = 5;"),
        CapabilityCode::ConflictingBorrow,
    );
    rejects(
        &valid.replace("if (join(move row.job) != 4) { abort(); }", ""),
        CapabilityCode::UnjoinedTask,
    );
}
