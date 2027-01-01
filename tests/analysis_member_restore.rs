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
fn an_explicit_field_drop_through_an_element_grant_requires_repair() {
    let source = r#"
        struct R { x: i64; y: i64; }
        fn edit(j: usize) -> void {
            let @values = [R { x: 1, y: 4 }, R { x: 3, y: 6 }];
            let item = &mut values[j];
            drop (*item).x;
            let other = (*item).y;
            (*item).x = other + 1;
            if ((*item).x != other + 1) { abort(); }
        }
        fn main() -> void { edit(0); edit(1); }
    "#;
    program::run("restore_dropped_field.lang", source);
    for wrong in ["", "(*item).y = other + 1;", "drop (*item).x;"] {
        rejects(
            &source.replace("(*item).x = other + 1;", wrong),
            CapabilityCode::VacancyViolation,
        );
    }
}

#[test]
fn copying_an_optional_reference_keeps_the_callers_member_path() {
    let source = r#"
struct Item { r: Option<&i64>; }
struct Outer { item: Item; other: Item; }
fn get(x: &Item) -> Option<&i64> { (*x).r }
fn index() -> usize { 0 }
fn copy(p: &i64) -> Option<&i64> {
    let a = 1;
    let row = Outer { item: Item { r: Option::Some(&a) }, other: Item { r: Option::Some(p) } };
    ROWS
    get(&xs[index()].FIELD)
}
fn main() -> void {
    let n = 7;
    match (copy(&n)) {
        Option::Some(r) => { if (*r != 7) { abort(); } },
        Option::None => abort(),
    }
}
"#;
    for rows in [
        "let @xs = array::<Outer>(); push(&mut xs, move row);",
        "let xs = [move row];",
    ] {
        let case = source.replace("ROWS", rows);
        rejects(
            &case.replace("FIELD", "item"),
            CapabilityCode::SurvivingDependency,
        );
        let joined = case.replace(
            "get(&xs[index()].FIELD)",
            "let x = if (index() == 0) { &xs[index()].item } else { &xs[index()].other }; get(x)",
        );
        rejects(&joined, CapabilityCode::SurvivingDependency);
        program::run("copied_member.lang", &case.replace("FIELD", "other"));
    }
}

#[test]
fn a_compound_update_keeps_the_original_grant_during_a_partial_move() {
    let source = r#"
        struct Entry { item: Box<i64>; hits: i64; name: &i64; }
        fn update(row: &mut Entry) -> void {
            let item = move (*row).item;
            (*row).hits += 1;
            (*row).item = move item;
        }
        fn index() -> usize { 0 }
        fn main() -> void {
            let name = 1;
            let @rows = array::<Entry>();
            push(&mut rows, Entry { item: boxed(2), hits: 0, name: &name });
            update(&mut rows[index()]);
            if (rows[0].hits != 1 || *rows[0].item != 2) { abort(); }
        }
    "#;
    program::run("update_sibling.lang", source);
}

#[test]
fn disjoint_moves_through_one_grant_leave_separate_vacancies() {
    let source = r#"
struct Row { a: Box<i64>; b: Box<i64>; name: &i64; }
fn index() -> usize { 1 }
fn swap(row: &mut Row) -> void {
    let a = move (*row).a;
    let b = move (*row).b;
    (*row).a = move b;
    (*row).b = move a;
}
fn main() -> void {
    let @n = 3;
    let @rows = array::<Row>();
    push(&mut rows, Row { a: boxed(4), b: boxed(5), name: &n });
    push(&mut rows, Row { a: boxed(6), b: boxed(7), name: &n });
    swap(&mut rows[index()]);
    if (*rows[0].a != 4 || *rows[1].a != 7 || *rows[1].b != 6) { abort(); }
    drop rows;
    n = 8;
}
"#;
    program::run("swap_siblings.lang", source);
    for invalid in [
        source.replace("let b = move (*row).b;", "let b = move (*row).a;"),
        source.replace("(*row).a = move b;", ""),
        source.replace("(*row).b = move a;", "(*row).a = move a;"),
        source.replace(
            "(*row).a = move b;",
            "let _ = *(*row).b; (*row).a = move b;",
        ),
    ] {
        rejects(&invalid, CapabilityCode::VacancyViolation);
    }
    rejects(
        &source.replace("drop rows;", "n = 9; drop rows;"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn swapping_boxed_links_keeps_the_loans_on_the_row_not_on_scalar_reads() {
    let source = r#"
struct Link { r: &i64; }
struct Row { a: Box<Link>; b: Box<Link>; }
fn index() -> usize { 0 }
fn swap(row: &mut Row) -> void {
    let a = move (*row).a;
    let b = move (*row).b;
    (*row).b = move a;
    (*row).a = move b;
}
fn main() -> void {
    let @x = 1;
    let @y = 2;
    let @rows = array::<Row>();
    push(&mut rows, Row { a: boxed(Link { r: &x }), b: boxed(Link { r: &y }) });
    swap(&mut rows[index()]);
    if (*(*rows[0].a).r != 2 || *(*rows[0].b).r != 1) { abort(); }
    drop rows;
    x = 3;
    y = 4;
}
"#;
    program::run("swap_boxed_links.lang", source);
    for write in ["x = 3;", "y = 4;"] {
        rejects(
            &source.replace("drop rows;", &format!("{write} drop rows;")),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn array_field_loans_follow_the_branches_that_supply_elements() {
    let source = r#"
struct Item { n: &mut i64; }
struct Node { item: Option<Item>; }
struct List { root: Node; children: Array<Node>; }
fn leaf(value: Node) -> List { List { root: move value, children: array() } }
fn append(list: &mut List, child: List) -> void {
    push(&mut (*list).children, move child.root);
    for (n in move child.children) { push(&mut (*list).children, move n); }
}
fn group(input: Array<List>) -> List {
    let @list = leaf(Node { item: Option::None });
    for (item in move input) { append(&mut list, move item); }
    move list
}
fn flatten(list: List) -> Array<Node> {
    let @nodes = [move list.root];
    for (n in move list.children) { push(&mut nodes, move n); }
    move nodes
}
fn main() -> void {
    let @x = 9;
    let child = leaf(Node { item: Option::Some(Item { n: &mut x }) });
    let items = flatten(group([move child]));
    drop items;
    x = 7;
}
"#;
    program::checked("array_field_loan.lang", source);
    rejects(
        &source.replace("drop items;", "x = 8; drop items;"),
        CapabilityCode::ConflictingBorrow,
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
fn an_independent_row_uses_its_own_indices_for_repairs() {
    let source = r#"
fn replace(data: &mut Array<i64>, index: usize) -> i64 {
    let old = move data[index];
    data[index] = 10;
    old
}
fn edit(rows: &mut Array<Array<i64>>, i: usize) -> i64 {
    replace(&mut rows[i], 2)
}
fn main() -> void {
    let @rows = [[1, 2, 3], [4, 5, 6]];
    if (edit(&mut rows, 1) != 6 || rows[1][2] != 10 || rows[0][2] != 3) { abort(); }
}
"#;
    program::run("row_repair.lang", source);
    rejects(
        &source.replace("data[index] = 10", "data[1] = 10"),
        CapabilityCode::VacancyViolation,
    );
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

#[test]
fn a_borrowed_member_requires_the_original_grant_and_path_on_every_exit() {
    let source = r#"
struct Row { value: Box<i64>; backup: Box<i64>; }
fn relay<T>(item: T) -> T { move item }
fn visit(row: &mut Row) -> void { *(*row).value += 1; }
fn edit(@row: &mut Row) -> void {
    let item = move (*row).value;
    REPAIR
}
fn make(n: i64) -> Box<Row> {
    boxed(Row { value: boxed(n), backup: boxed(n + 10) })
}
fn main() -> void {
    let @rows = [make(1), make(2)];
    for (i in 0..len(&rows[..])) { edit(&mut *rows[i]); }
    if (*(*rows[0]).value != 1 || *(*rows[1]).value != 5) { abort(); }
    if (*(*rows[0]).backup != 12 || *(*rows[1]).backup != 13) { abort(); }
}
"#;
    program::run(
        "repaired_member.lang",
        &source.replace(
            "REPAIR",
            r#"
            let n = *(*row).backup;
            (*row).backup = boxed(n + 1);
            let value = relay(move item);
            if (*value == 1) { (*row).value = move value; }
            else { (*row).value = boxed(5); }
            "#,
        ),
    );
    for repair in [
        "drop item;",
        "(*row).backup = move item;",
        "if (*item == 1) { (*row).value = move item; }",
        "if (*item == 1) { return; } (*row).value = move item;",
        "let n = *(*row).value; (*row).value = move item;",
        "let p = &(*row).value; drop p; (*row).value = move item;",
        "let p = move (*row).value; (*row).value = move item;",
        "visit(row); (*row).value = move item;",
        "let p = relay(move row); (*p).value = move item;",
        "let p = move row; (*p).value = move item;",
        "let @other = make(4); row = &mut *other; (*row).value = move item;",
        "let @f = || with (p = move row, n = move item) { (*p).value = move n; }; f();",
    ] {
        rejects(
            &source.replace("REPAIR", repair),
            CapabilityCode::VacancyViolation,
        );
    }
}

#[test]
fn a_conditional_field_move_through_an_element_reference_must_be_repaired() {
    for (declaration, value, field) in [
        ("let @a =", "R { x: 7, y: 9 }", "(*item).x"),
        ("let @a: [R; 2] =", "R { x: 7, y: 9 }", "(*item).x"),
        ("let @a =", "boxed(R { x: 7, y: 9 })", "(**item).x"),
        (
            "let @a: [Box<R>; 2] =",
            "boxed(R { x: 7, y: 9 })",
            "(**item).x",
        ),
        (
            "let @a =",
            "[R { x: 7, y: 9 }, R { x: 11, y: 13 }]",
            "(*item)[0].x",
        ),
        (
            "let @a: [Array<R>; 2] =",
            "[R { x: 7, y: 9 }, R { x: 11, y: 13 }]",
            "(*item)[0].x",
        ),
        ("let @a =", "(7, 10)", "(*item).0"),
        ("let @a: [(i64, i64); 2] =", "(7, 10)", "(*item).0"),
    ] {
        for vacate in ["let old = move {field};", "drop {field};"] {
            for access in [
                "let value = {field};",
                "let value = &{field}; drop value;",
                "drop {field};",
            ] {
                let vacate = vacate.replace("{field}", field);
                let access = access.replace("{field}", field);
                let source = format!(
                    "struct R {{ x: i64; y: i64; }}
                     fn edit(i: usize) -> void {{
                         {declaration} [{value}, {value}];
                         let item = &mut a[1];
                         if (i == 0) {{ {vacate} }}
                         {access}
                     }}
                     fn main() -> void {{ edit(0); edit(1); }}"
                );
                rejects(&source, CapabilityCode::PartialInitialization);
            }
        }
    }
}

#[test]
fn a_possible_field_vacancy_preserves_other_fields_and_accepts_repair() {
    let repaired = r#"
        struct R { x: i64; y: i64; }
        fn edit(i: usize) -> i64 {
            let @a = [R { x: 1, y: 4 }, R { x: 3, y: 6 }];
            let item = &mut a[1];
            if (i == 0) {
                let old = move (*item).x;
                (*item).x = old;
            }
            (*item).x + (*item).y
        }
        fn main() -> void {
            if (edit(0) != 9 || edit(1) != 9) { abort(); }
        }
    "#;
    program::run("conditional_field_repair.lang", repaired);

    let sibling = r#"
        struct R { x: i64; y: i64; }
        fn edit(i: usize) -> i64 {
            let @a = [R { x: 1, y: 4 }, R { x: 3, y: 6 }];
            let item = &mut a[1];
            if (i == 0) { let old = move (*item).x; }
            (*item).y
        }
        fn main() -> void {
            if (edit(0) != 6 || edit(1) != 6) { abort(); }
        }
    "#;
    program::run("conditional_field_sibling.lang", sibling);

    let early_return = r#"
        struct R { x: i64; y: i64; }
        fn edit(i: usize) -> i64 {
            let @a = [R { x: 1, y: 4 }, R { x: 3, y: 6 }];
            let item = &mut a[1];
            if (i == 0) {
                let old = move (*item).x;
                return old;
            }
            (*item).x
        }
        fn main() -> void {
            if (edit(0) != 3 || edit(1) != 3) { abort(); }
        }
    "#;
    program::run("conditional_field_return.lang", early_return);
}
