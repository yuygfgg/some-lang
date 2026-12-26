//! An accessor grants access to its field and keeps the caller's argument borrowed.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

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
