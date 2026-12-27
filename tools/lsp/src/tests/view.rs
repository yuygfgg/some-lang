//! Query the actual library through the GUI example's dependency graph.

use super::*;
use some_lang::driver::editor::MetaMode;
use std::path::Path;

fn view(source: &str) -> Snapshot {
    let sdk = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std"));
    let entry = sdk
        .parent()
        .unwrap()
        .join("examples/gui/counter.lang")
        .canonicalize()
        .unwrap();
    let buffers = BTreeMap::from([(entry.clone(), source.into())]);
    Snapshot::check(&entry, &buffers, sdk, BTreeMap::new(), MetaMode::Off)
}

fn button_methods(snapshot: &Snapshot, prefix: &str) {
    let names = labels(snapshot, prefix);
    for name in ["on_press", "into_view", "style", "width"] {
        assert!(
            names.iter().any(|label| label == name),
            "{prefix}: {names:?}"
        );
    }
    for name in ["spacing", "on_input", "size", "secure", "navigation"] {
        assert!(
            !names.iter().any(|label| label == name),
            "{prefix}: {names:?}"
        );
    }
}

#[test]
fn nested_views_use_the_builder_for_each_selector() {
    let s = view(
        r#"import view;
enum Msg { Save, Reset }
fn screen() -> View<Msg> {
    column([
        text("Title").size(18).into_view(),
        row([
            button("Save").width(90).on_press(Msg::Save).into_view(),
            button("Reset").on_press(Msg::Reset).into_view(),
        ]).spacing(8).into_view(),
    ]).padding(16).into_view()
}"#,
    );
    assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
    button_methods(&s, "width(90).");
    button_methods(&s, "Msg::Save).");
    // Snapshot::check resolves dependencies from the live workspace.
    let builder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../packages/view/core/builder.lang")
        .canonicalize()
        .unwrap();
    let source = std::fs::read_to_string(&builder).unwrap();
    for (before, method, declaration) in [
        ("width(90).", "on_press", "on_press"),
        ("Msg::Save).", "into_view", "button_view"),
        ("Msg::Reset).", "into_view", "button_view"),
        ("size(18).", "into_view", "label_view"),
        ("spacing(8).", "into_view", "layout_view"),
        ("padding(16).", "into_view", "layout_view"),
    ] {
        let prefix = format!("{before}{method}");
        let heading = format!("fn {declaration}<");
        let items = s.completions(after(&s, before));
        let item = items.iter().find(|item| item.label == method).unwrap();
        let detail = item.detail.as_deref().unwrap();
        assert!(detail.contains(&heading), "{prefix}: {detail}");
        assert!(hover(&s, &prefix).ends_with(detail));
        let location = s.definition(after(&s, &prefix)).unwrap();
        assert_eq!(location.uri.to_file_path().unwrap(), builder);
        let line = source
            .lines()
            .nth(location.range.start.line as usize)
            .unwrap();
        assert!(line.contains(&heading), "{prefix}: {line}");
        assert!(line[location.range.start.character as usize..].starts_with(method));
        let call = s.signature_help(after(&s, &format!("{prefix}("))).unwrap();
        assert_eq!(call.signatures[0].label, detail);
        let parameters = call.signatures[0].parameters.as_ref().unwrap();
        if method == "on_press" {
            assert_eq!(parameters.len(), 1);
            assert_eq!(parameters[0].label, ParameterLabel::Simple("msg: M".into()));
        } else {
            assert!(parameters.is_empty());
        }
    }
}

#[test]
fn unfinished_views_keep_the_receiver_inside_containers() {
    let start = r#"import view;
enum Msg { Save }
fn screen() -> View<Msg> {
    column([row([button("Save").width(90)."#;
    button_methods(&view(start), "width(90).");
    let press = view(&format!("{start}on_press("));
    let help = press.signature_help(after(&press, ".on_press(")).unwrap();
    assert_eq!(help.active_parameter, Some(0));
    assert!(help.signatures[0].label.contains("fn on_press<"));
    let nested = format!("{start}on_press(Msg::Save).");
    button_methods(&view(&nested), "Msg::Save).");
    let s = view(&format!("{nested}into_view("));
    let help = s.signature_help(after(&s, ".into_view(")).unwrap();
    assert!(help.signatures[0].label.contains("fn button_view<"));
}

#[test]
fn text_fields_and_documents_keep_distinct_actions() {
    let s = view(
        r#"import view;
import /string as str;
enum Msg { Search(str::String), Find, Edited }
fn screen(buffer: &document::Buffer) -> View<Msg> {
    column([
        text_input("Find", "").on_input(|s| Msg::Search(move s)).on_submit(Msg::Find).into_view(),
        text_editor("Body", buffer).on_edit(Msg::Edited).word_wrap(true).into_view(),
    ]).into_view()
}"#,
    );
    assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
    let field = labels(&s, "Msg::Search(move s)).");
    let document = labels(&s, "Msg::Edited).");
    for name in ["on_input", "on_submit", "secure"] {
        assert!(field.iter().any(|item| item == name), "{field:?}");
        assert!(!document.iter().any(|item| item == name), "{document:?}");
    }
    for name in ["on_edit", "word_wrap", "read_only", "accept_tab", "size"] {
        assert!(document.iter().any(|item| item == name), "{document:?}");
        assert!(!field.iter().any(|item| item == name), "{field:?}");
    }
    assert!(hover(&s, "word_wrap(true).into_view").contains("fn editor_view<"));
    assert!(hover(&s, "Msg::Find).into_view").contains("fn field_view<"));
}

#[test]
fn control_reexports_and_layout_selectors_keep_their_own_definitions() {
    let s = view(
        r#"import view;
import view/controls as c;
fn navigation() -> View<i64> {
    c::wrapping_row([
        c::chip("Audio", 1).into_view(),
        c::stepper("Gain", 0, 100, 50, 5).on_event(|gain| gain).into_view(),
    ]).navigation(layout::Navigation::Horizontal).into_view().tooltip("Adjust audio")
}
fn screen() -> View<i64> { navigation() }"#,
    );
    assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
    let layout = labels(&s, "]).");
    let finished = labels(&s, "Horizontal).into_view().");
    assert!(layout.iter().any(|name| name == "navigation"));
    assert!(!finished.iter().any(|name| name == "navigation"));
    assert!(finished.iter().any(|name| name == "tooltip"));
    assert!(hover(&s, "]).navigation").contains("fn layout_navigation<"));
    assert!(hover(&s, ".tooltip").contains("fn tooltip<"));
    let stepper = s.definition(after(&s, "c::stepper")).unwrap();
    assert!(stepper
        .uri
        .to_file_path()
        .unwrap()
        .ends_with("packages/view/controls/stepper.lang"));
    let local = s.definition(after(&s, "{ navigation")).unwrap();
    assert_eq!(local.range.start, after(&s, "as c;\nfn "));
}

#[test]
fn widget_event_selector_resolves_before_erasure() {
    let s = view(
        r#"import view;
import view/controls/scrollbar as bar;
enum Msg { Scroll(f64) }
fn screen() -> View<Msg> {
    bar::scrollbar(500.0, 3.5, 0.5).width(16)
        .on_event(|y| Msg::Scroll(y)).into_view()
}"#,
    );
    assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
    let methods = labels(&s, "width(16)\n        .");
    for name in ["on_event", "range", "regions", "children", "into_view"] {
        assert!(methods.iter().any(|item| item == name), "{methods:?}");
    }
    assert!(!methods.iter().any(|item| item == "on_press"));
    assert!(hover(&s, ".on_event").contains("fn custom_event<"));
    assert!(hover(&s, ".into_view").contains("fn custom_view<"));
    let help = s.signature_help(after(&s, ".on_event(")).unwrap();
    assert_eq!(
        help.signatures[0].parameters.as_ref().unwrap()[0].label,
        ParameterLabel::Simple("f: fn(E) -> M".into())
    );
}
