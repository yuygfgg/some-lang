//! An accessor grants access to its field and keeps the caller's argument borrowed.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

#[test]
fn a_forwarded_column_and_slice_origin_select_the_stored_reference() {
    let source = r#"
struct Cell { n: &i64; other: &i64; }
struct Row { cells: [Cell; 2]; }
fn get(rows: &[Row], j: usize) -> &i64 { rows[0].cells[j].n }
fn at(rows: &[Row], i: usize, j: usize) -> &i64 { get(&rows[i..], j) }
fn main() -> void {
    let @x = 1;
    let @y = 2;
    let @z = 3;
    let rows = [
        Row { cells: [Cell { n: &x, other: &z }, Cell { n: &x, other: &z }] },
        Row { cells: [Cell { n: &x, other: &z }, Cell { n: &y, other: &z }] }
    ];
    let a = at(&rows[..], 0, 0);
    let b = at(&rows[..], 1, 1);
    drop rows;
    z = 4;
    if (*a != 1) { abort(); }
    drop a;
    x = 5;
    if (*b != 2) { abort(); }
    drop b;
    y = 6;
}
"#;
    program::run("external_field.lang", source);
    for bad in [
        source.replace("x = 5;", "y = 5;"),
        source.replace("1, 1);", "0, 1);"),
        source.replace("1, 1);", "1, 0);"),
        source.replace(
            "j: usize) -> &i64 { rows",
            "@j: usize) -> &i64 { j = 0; rows",
        ),
    ] {
        program::capability_rejection("live_external_field.lang", &bad);
    }
}

const ACCESSORS: &str = r#"
struct Settings { values: Array<i64>; }
struct Panel { settings: Settings; title: Array<u8>; }
fn configure(p: &mut Panel) -> &mut Settings { &mut (*p).settings }
fn values(s: &mut Settings) -> &mut Array<i64> { &mut (*s).values }
fn inspect(p: &Panel) -> &Settings { &(*p).settings }
fn count(s: &Settings) -> usize { len(&(*s).values[..]) }
fn main() -> void {
    let @panel = Panel { settings: Settings { values: [1] }, title: [65] };
    EDIT
}
"#;

#[test]
fn consuming_a_returned_field_restores_the_enclosing_owners_access() {
    let source = r#"
        import /collections;
        struct Counter { n: i64; }
        fn add(c: &mut Counter) -> void { (*c).n = (*c).n + 1; }
        fn main() -> void {
            let @rows = map::<i64, Counter>();
            for (key in [1, 1, 1]) {
                match (rows.get_mut(key)) {
                    Option::Some(c) => add(move c),
                    Option::None => { let _ = rows.insert(key, Counter { n: 0 }); },
                }
            }
            match (rows.get(1)) {
                Option::Some(c) => { if ((*c).n != 2) { abort(); } },
                _ => abort(),
            }
        }
    "#;
    program::run("release_owner.lang", source);
    let invalid = source.replace("add(move c)", "{ drop rows; add(move c); }");
    program::capability_rejection("keep_owner.lang", &invalid);
}

#[test]
fn a_returned_record_is_the_base_for_the_next_field_access() {
    let edits = r#"
    push(&mut (*configure(&mut panel)).values, 2);
    push(values(configure(&mut panel)), 3);
    if (count(inspect(&panel)) != 3 || panel.settings.values[2] != 3) { abort(); }
    push(&mut panel.title, 66);
    if (len(&panel.title[..]) != 2) { abort(); }
    "#;
    program::run("accessor.lang", &ACCESSORS.replace("EDIT", edits));
}

#[test]
fn returned_views_track_vacancies_in_the_array_fields_coordinates() {
    let source = r#"
struct Data { items: Array<i64>; }
fn view(data: &mut Data) -> &mut [i64] { &mut (*data).items[1..] }
fn main() -> void {
    let @data = Data { items: [10, 20, 30] };
    let part = view(&mut data);
    let item = move part[0];
    if (data.items[0] != 10) { abort(); }
    data.items[1] = item;
    if (data.items[1] != 20) { abort(); }
}
"#;
    program::run("field_view.lang", source);
    for bad in [
        source.replace("data.items[0]", "data.items[1]"),
        source.replace("data.items[1] = item", "data.items[2] = item"),
        source
            .replace("fn view(", "fn start() -> usize { 0 } fn view(")
            .replace("items[1..]", "items[start()..]"),
    ] {
        let errors = program::capability_rejection("vacant_field.lang", &bad);
        assert_eq!(
            errors[0].code,
            DiagnosticCode::Capability(CapabilityCode::PartialInitialization)
        );
    }
}

#[test]
fn a_column_index_cannot_identify_the_row_that_contains_a_hole() {
    let source = r#"
fn select(rows: &mut Array<Array<i64>>, i: usize) -> &mut Array<i64> {
    &mut rows[i]
}
fn edit(i: usize) -> void {
    let @rows = [[1, 2], [3, 4]];
    let row = SELECT;
    let item = move row[0];
    let _ = rows[1][0];
}
fn main() -> void { edit(1); }
"#;
    for select in ["&mut rows[i]", "select(&mut rows, i)"] {
        program::capability_rejection("row_hole.lang", &source.replace("SELECT", select));
    }
}

#[test]
fn a_nested_reborrow_keeps_the_entire_argument_suspended() {
    use CapabilityCode::{ConflictingBorrow, SurvivingDependency};

    for (conflict, reason) in [
        ("let n = len(&panel.title[..]);", ConflictingBorrow),
        ("push(&mut panel.title, 66);", ConflictingBorrow),
        ("drop panel.title;", SurvivingDependency),
        ("drop panel;", SurvivingDependency),
    ] {
        let edit = format!("let r = values(configure(&mut panel)); {conflict} push(move r, 2);");
        let errors =
            program::capability_rejection("suspended.lang", &ACCESSORS.replace("EDIT", &edit));
        assert_eq!(
            errors[0].code,
            DiagnosticCode::Capability(reason),
            "{conflict}"
        );
    }
}

#[test]
fn two_shared_projections_release_their_own_lenders() {
    let edit = r#"
    let @other = Panel { settings: Settings { values: [2, 3] }, title: [66] };
    let left = inspect(&panel);
    let right = inspect(&other);
    if (len(&(*left).values[..]) != 1 || len(&(*right).values[..]) != 2) { abort(); }
    drop right;
    push(&mut other.title, 67);
    if ((*left).values[0] != 1) { abort(); }
    "#;
    let case = ACCESSORS.replace("EDIT", edit);
    program::run("shared_fields.lang", &case);
    program::capability_rejection(
        "retained_owner.lang",
        &case.replace("&mut other.title", "&mut panel.title"),
    );
}

const SHARED_FIELDS: &str = r#"
struct Leaf { value: i64; }
struct Outer { leaf: Leaf; other: i64; }
fn get(p: &Outer) -> &Leaf { &(*p).leaf }
fn main() -> void {
    let @a = Outer { leaf: Leaf { value: 3 }, other: 6 };
    let @b = Outer { leaf: Leaf { value: 7 }, other: 9 };
    let left = get(&a);
    let right = get(&b);
    EDIT
}
"#;

#[test]
fn captured_field_accessors_keep_their_callers_borrowed_until_join() {
    let body = r#"
    let child = spawn(|| with (x = left, y = right) (*x).value + (*y).value);
    BEFORE
    if (join(move child) != 10) { abort(); }
    a.leaf.value = 0;
    b.other = 1;
    "#;
    let source = SHARED_FIELDS.replace("EDIT", body);
    program::run("shared_worker.lang", &source.replace("BEFORE", ""));
    for change in ["a.leaf.value = 2;", "b.other = 5;"] {
        let errors =
            program::capability_rejection("live_capture.lang", &source.replace("BEFORE", change));
        assert_eq!(
            errors[0].code,
            DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)
        );
    }
}

#[test]
fn captured_projections_require_live_descriptors_and_copyable_fields() {
    let read = r#"
    let f = || with (pair = (left, right)) (*pair.0).value + (*pair.1).value;
    let g = || with (x = boxed(left)) (**x).value;
    if (f() != 10 || g() != 3) { abort(); }
    "#;
    program::run(
        "projected_capture.lang",
        &SHARED_FIELDS.replace("EDIT", read),
    );

    for read in [
        "let @f = || with (x = left) { drop x; (*x).value }; let _ = f();",
        "let @f = || with (x = boxed(left)) { let _ = move *x; (**x).value }; let _ = f();",
    ] {
        program::capability_rejection("vacant_capture.lang", &SHARED_FIELDS.replace("EDIT", read));
    }
    let owned = ACCESSORS.replace(
        "EDIT",
        "let f = || with (x = inspect(&panel)) move (*x).values; let _ = f();",
    );
    program::capability_rejection("move_captured_field.lang", &owned);
}

#[test]
fn a_shared_slice_of_a_nested_member_keeps_its_read_only_grant() {
    program::run(
        "shared_slice.lang",
        r#"
struct Line { bytes: Array<u8>; }
struct Entry { item: Line; }
struct Data { items: Array<Entry>; }
fn line(d: &Data, i: usize) -> &Line { &(*d).items[i].item }
fn read(d: &Data, i: usize) -> &[u8] { &(*line(d, i)).bytes[..] }
fn inspect(d: &mut Data) -> void {
    let s = read(&*d, 0);
    let n = len(&(*d).items[..]);
    if (n != 1 || len(s) != 2) { abort(); }
}
fn main() -> void {
    let @d = Data { items: [Entry { item: Line { bytes: [1, 2] } }] };
    inspect(&mut d);
}
"#,
    );
}
