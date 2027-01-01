//! Exercise editor queries against real compiler snapshots.

use super::{features::Snapshot, highlight, positions};
use lsp_types::{
    HoverContents, InlayHintKind, InlayHintLabel, MarkedString, ParameterLabel, Position, Range,
    Url,
};
use std::collections::BTreeMap;

mod inputs;
mod view;

fn check(source: &str, modules: &[(&str, &str)]) -> Snapshot {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let main = root.join("main.lang");
    let mut buffers = BTreeMap::from([(main.clone(), source.to_string())]);
    for (file, text) in modules {
        buffers.insert(root.join(file), text.to_string());
    }
    let uris = buffers
        .keys()
        .map(|path| (path.clone(), Url::from_file_path(path).unwrap()))
        .collect();
    let sdk = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    Snapshot::check(&main, &buffers, &sdk, uris, Default::default())
}

fn after(snapshot: &Snapshot, prefix: &str) -> Position {
    let offset = snapshot.file().text().rfind(prefix).unwrap() + prefix.len();
    positions::position(snapshot.file(), offset as u32).unwrap()
}

#[test]
fn unsafe_suggestions_use_the_open_document_and_utf16_positions() {
    let source = r#"
fn distinct(i: usize, j: usize) -> bool { i != j }
fn edit(a: &mut [i64], i: usize, j: usize) -> void {
    if (!distinct(i, j)) { return; }
    let x = &mut a[i];
    /* 🦀 */ let y = &mut a[j];
    *x += *y;
}
fn main() -> void { let @a = [1, 2]; edit(&mut a[..], 0, 1); }
"#;
    let snapshot = check(source, &[]);
    let error = snapshot.diagnostics.values().flatten().next().unwrap();
    let expected = "unsafe { assume_disjoint(x, &mut a[j]) }";
    assert!(error.message.contains(expected), "{error:?}");
    let help = &error.data.as_ref().unwrap()["unsafeSuggestion"];
    assert_eq!(help["requiresReview"], true);
    assert_eq!(help["kind"], "assume_disjoint");
    assert_eq!(help["replacement"], expected);
    let bindings = help["previews"][0]["bindings"].as_array().unwrap();
    assert_eq!(bindings.len(), 1);
    assert_eq!(bindings[0]["name"], "x");
    assert_eq!(help["previews"][0]["otherFailingOperations"], 0);
    let evidence = &error.data.as_ref().unwrap()["capabilityCheck"];
    assert_eq!(evidence["requirement"], "disjoint");
    assert_eq!(evidence["outcome"], "unproven");
    assert_eq!(evidence["anchors"][0], bindings[0]["declaration"]);
    let range = Range::new(after(&snapshot, "let y = "), after(&snapshot, "&mut a[j]"));
    assert_eq!(error.range, range);
    assert_eq!(help["location"]["range"], serde_json::json!(range));

    let same = check(&source.replace("&mut a[j]", "&mut a[i]"), &[]);
    let error = same.diagnostics.values().flatten().next().unwrap();
    let data = error.data.as_ref().unwrap();
    assert_eq!(data["capabilityCheck"]["outcome"], "violated");
    assert!(data.get("unsafeSuggestion").is_none(), "{error:?}");
    assert!(!error.message.contains("assume_disjoint"));

    let claim = "unsafe { assume_disjoint(x, &mut a[i]) }";
    let contradicted = check(&source.replace("&mut a[j]", claim), &[]);
    let error = contradicted.diagnostics.values().flatten().next().unwrap();
    let data = error.data.as_ref().unwrap();
    assert_eq!(data["capabilityCheck"]["assumption"], "assume_disjoint");
    assert_eq!(data["capabilityCheck"]["outcome"], "violated");
    assert!(data.get("unsafeSuggestion").is_none());
}

#[test]
fn unsafe_element_help_has_one_preview_without_an_anchor() {
    let source = r#"
        fn distinct(i: usize, j: usize) -> bool { i != j }
        fn take(i: usize, j: usize) -> void {
            if (!distinct(i, j)) { return; }
            let a = [3, 7];
            let first = move a[i];
            let second = move a[j];
            if (first + second != 10) { abort(); }
        }
        fn main() -> void { take(0, 1); }
    "#;
    let snapshot = check(source, &[]);
    let error = snapshot.diagnostics.values().flatten().next().unwrap();
    let data = error.data.as_ref().unwrap();
    let check_data = &data["capabilityCheck"];
    assert_eq!(check_data["requirement"], "elementInitialized");
    assert_eq!(check_data["outcome"], "unproven");
    let earlier = Range::new(
        after(&snapshot, "let first = move a["),
        after(&snapshot, "let first = move a[i"),
    );
    assert_eq!(check_data["previous"]["range"], serde_json::json!(earlier));
    let help = &data["unsafeSuggestion"];
    let replacement = "unsafe { assume_initialized(move a[j]) }";
    assert!(error.message.contains(replacement), "{error:?}");
    assert_eq!(help["kind"], "assume_initialized");
    assert_eq!(help["requiresReview"], true);
    assert_eq!(help["replacement"], replacement);
    let previews = help["previews"].as_array().unwrap();
    assert_eq!(previews.len(), 1);
    assert!(previews[0]["bindings"].as_array().unwrap().is_empty());
    assert_eq!(previews[0]["otherFailingOperations"], 0);

    let edited = check(&source.replace("move a[j]", replacement), &[]);
    assert!(edited.diagnostics.is_empty(), "{:?}", edited.diagnostics);
    let repeated = check(&source.replace("move a[j]", "move a[i]"), &[]);
    let error = repeated.diagnostics.values().flatten().next().unwrap();
    let data = error.data.as_ref().unwrap();
    assert_eq!(data["capabilityCheck"]["outcome"], "violated");
    assert!(data.get("unsafeSuggestion").is_none());
}

#[test]
fn a_joint_preview_reports_each_additional_binding_for_review() {
    let source = r#"
        fn edit(i: usize, j: usize, k: usize) -> void {
            let @a = [3, 7, 11];
            let x = &mut a[i];
            let old = unsafe { assume_disjoint(x, move a[j]) };
            let last = a[k];
            *x += old + last;
        }
        fn main() -> void { edit(0, 1, 2); }
    "#;
    let snapshot = check(source, &[]);
    let error = snapshot.diagnostics.values().flatten().next().unwrap();
    let help = &error.data.as_ref().unwrap()["unsafeSuggestion"];
    assert_eq!(help["kind"], "assume_initialized");
    assert_eq!(help["additional"][0]["kind"], "assume_disjoint");
    assert_eq!(help["additional"][0]["bindings"][0]["name"], "x");
    assert_eq!(help["requiresReview"], true);
    let replacement = "unsafe { assume_disjoint(x, assume_initialized(a[k])) }";
    assert_eq!(help["replacement"], replacement);
    let edited = check(&source.replace("a[k]", replacement), &[]);
    assert!(edited.diagnostics.is_empty(), "{:?}", edited.diagnostics);
}

#[test]
fn one_separation_preview_compares_the_new_borrow_with_both_holders() {
    let source = r#"
        fn edit(a: &mut [i64], i: usize, j: usize, k: usize) -> void {
            if (i == j) { return; }
            let x = &mut a[i];
            let y = &mut a[j];
            let z = &mut a[k];
            *z = *x + *y;
        }
        fn main() -> void { let @a = [1, 2, 3]; edit(&mut a[..], 0, 1, 2); }
    "#;
    let snapshot = check(source, &[]);
    let error = snapshot.diagnostics.values().flatten().next().unwrap();
    let data = error.data.as_ref().unwrap();
    let help = &data["unsafeSuggestion"];
    let replacement = "unsafe { assume_disjoint(x, y, &mut a[k]) }";
    assert!(error.message.contains(replacement), "{error:?}");
    assert_eq!(help["requiresReview"], true);
    assert_eq!(help["replacement"], replacement);
    let previews = help["previews"].as_array().unwrap();
    assert_eq!(previews.len(), 1);
    assert_eq!(previews[0]["otherFailingOperations"], 0);
    let bindings = previews[0]["bindings"].as_array().unwrap();
    let anchors = data["capabilityCheck"]["anchors"].as_array().unwrap();
    assert_eq!(bindings.len(), 2);
    assert_eq!(anchors.len(), 2);
    for (i, name) in ["x", "y"].into_iter().enumerate() {
        assert_eq!(bindings[i]["name"], name);
        assert_eq!(bindings[i]["declaration"], anchors[i]);
        assert_eq!(
            anchors[i]["range"]["end"],
            serde_json::json!(after(&snapshot, &format!("let {name}")))
        );
    }
    let edited = check(&source.replace("&mut a[k]", replacement), &[]);
    assert!(edited.diagnostics.is_empty(), "{:?}", edited.diagnostics);
}

#[test]
fn unsafe_target_help_keeps_a_placeholder_and_all_candidates() {
    let snapshot = check(
        r#"
        fn update(i: usize) -> void {
            let @left = [1];
            let @right = [2];
            let slices = [&mut left[..], &mut right[..]];
            let s = move slices[i];
            let z = &mut s[0];
            *z += 1;
        }
        fn main() -> void { update(0); update(1); }
        "#,
        &[],
    );
    let error = snapshot.diagnostics.values().flatten().next().unwrap();
    let help = &error.data.as_ref().unwrap()["unsafeSuggestion"];
    assert_eq!(help["requiresReview"], true);
    assert_eq!(
        help["replacement"],
        "unsafe { assume_target(<owner>, &mut s[0]) }"
    );
    assert_eq!(help["previews"].as_array().unwrap().len(), 2);
    let evidence = &error.data.as_ref().unwrap()["capabilityCheck"];
    assert_eq!(evidence["requirement"], "target");
    assert_eq!(evidence["outcome"], "unresolved");
    for (i, name) in ["left", "right"].into_iter().enumerate() {
        let bindings = help["previews"][i]["bindings"].as_array().unwrap();
        assert_eq!(bindings.len(), 1);
        assert_eq!(bindings[0]["name"], name);
        assert_eq!(evidence["candidates"][i], bindings[0]["declaration"]);
    }
}

fn implementations(snapshot: &Snapshot, prefix: &str) -> Vec<lsp_types::Location> {
    snapshot.implementations(after(snapshot, prefix), std::iter::once(snapshot))
}

#[test]
fn implementation_distinguishes_static_calls_from_interface_queries() {
    let snapshot = check(
        "interface<T> fn value(x: &T) -> i64 = .read;
interface Measured = value;
impl value(x: &i64) { *x }
impl value(x: &bool) { if (*x) { 1 } else { 0 } }
fn generic<T: Measured>(x: &T) -> i64 { x.read() }
fn dynamic(x: &dyn Measured) -> i64 { value(x) }
fn main() -> void {
    let n = 7;
    let flag = true;
    let a = value(&n);
    let b = flag.read();
    let c = generic(&flag);
    let callable: fn(&bool) -> i64 = value;
}",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let lines = |prefix| {
        implementations(&snapshot, prefix)
            .into_iter()
            .map(|location| location.range.start.line)
            .collect::<Vec<_>>()
    };
    for prefix in [
        "fn value",
        "= .read",
        "impl val",
        "Measured = value",
        "T: Meas",
        "x.read",
        "{ value",
    ] {
        assert_eq!(lines(prefix), [2, 3], "{prefix}");
    }
    assert_eq!(lines("a = val"), [2]);
    assert_eq!(lines("flag.rea"), [3]);
    assert_eq!(lines("i64 = value"), [3]);
    assert_eq!(
        snapshot
            .definition(after(&snapshot, "a = val"))
            .unwrap()
            .range
            .start
            .line,
        0
    );
    assert!(lines("c = gen").is_empty());
    assert!(lines("flag").is_empty());
}

#[test]
fn implementation_uses_the_defining_module_across_reexports_and_private_imports() {
    let snapshot = check(
        "import ./api as a;
import ./other as b;
import ./device;
fn read(x: &i64) -> i64 { a::value(x) + b::value(x) }",
        &[
            ("api.lang", "export import ./actual;"),
            ("actual.lang", "export interface<T> fn value(x: &T) -> i64;"),
            (
                "other.lang",
                "export interface<T> fn value(x: &T) -> i64;\nimpl value(x: &i64) { 2 }",
            ),
            (
                "device.lang",
                "import ./actual as d;\n/* 🦀 */ impl d::value(x: &i64) { *x }",
            ),
        ],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let targets = implementations(&snapshot, "a::val");
    assert_eq!(targets.len(), 1);
    assert!(targets[0].uri.path().ends_with("/device.lang"));
    assert_eq!(
        targets[0].range,
        Range::new(Position::new(1, 17), Position::new(1, 22))
    );
    let targets = implementations(&snapshot, "b::val");
    assert_eq!(targets.len(), 1);
    assert!(targets[0].uri.path().ends_with("/other.lang"));
}

#[test]
fn implementation_expands_positive_alias_members_and_excludes_negative_markers() {
    let snapshot = check(
        "interface<T> fn value(x: &T) -> i64;
interface<T> fn reset(x: &mut T) -> void;
interface Tag;
interface Meter = value + reset + Tag;
interface View = Meter - reset;
struct Gauge { n: i64; }
struct Switch { on: bool; }
impl Tag for Gauge;
impl !Tag for Switch;
impl value(x: &Gauge) { (*x).n }
impl reset(x: &mut Gauge) { (*x).n = 0; }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let lines = |prefix| {
        implementations(&snapshot, prefix)
            .into_iter()
            .map(|location| location.range.start.line)
            .collect::<Vec<_>>()
    };
    assert_eq!(lines("interface Tag"), [7]);
    assert_eq!(lines("interface Meter"), [7, 9, 10]);
    assert_eq!(lines("interface View"), [7, 9]);
}

#[test]
fn implementation_keeps_headers_on_type_errors_and_ignores_shadowing() {
    let snapshot = check(
        "interface<T> fn value(x: &T) -> i64;
impl value(x: &i64) { unknown() }
fn test() -> void { let value = 3; let n = value; }",
        &[],
    );
    assert!(!snapshot.diagnostics.is_empty());
    assert_eq!(implementations(&snapshot, "fn val").len(), 1);
    assert!(implementations(&snapshot, "n = value").is_empty());
}

#[test]
fn implementation_maps_generated_bodies_to_the_transformation() {
    let snapshot = check(
        r#"import /meta as m;
interface<T> fn value(x: &T) -> i64;
@(|f| m::replace(m::text("impl value(x: &i64) { *x }"))) {}
impl value(x: &bool) { 0 }
fn read(n: &i64) -> i64 { value(n) }"#,
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let targets = implementations(&snapshot, "{ value");
    assert_eq!(targets.len(), 1);
    assert_eq!(targets[0].range.start, Position::new(2, 2));
    assert_eq!(implementations(&snapshot, "fn val").len(), 2);
}

#[test]
fn implementation_finds_prelude_operations_and_generic_impls() {
    let snapshot = check(
        "struct Gauge { n: i64; }
impl next<i64>(it: &mut Gauge) { Option::None }
fn read(it: &mut Gauge) -> Option<i64> { it.next() }
fn copy(n: &i64) -> i64 { n.clone() }
fn inspect<I: Iterator<i64>>(it: &mut I) -> Option<i64> { next(it) }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let targets = implementations(&snapshot, "it.next");
    assert_eq!(targets.len(), 1);
    assert_eq!(targets[0].range.start, Position::new(1, 5));
    let targets = implementations(&snapshot, "n.clone");
    assert_eq!(targets.len(), 1);
    assert!(targets[0].uri.path().ends_with("/clone.lang"));
    let targets = implementations(&snapshot, "I: Iterator");
    assert_eq!(targets.len(), 2);
    assert_eq!(targets, implementations(&snapshot, "{ next"));
}

#[test]
fn infix_calls_resolve_the_original_callable_and_second_argument() {
    let snapshot = check(
        "import ./geom as g; fn f(x:i64,y:i64) -> i64 { x`g::dot::<i64>`y }",
        &[("geom.lang", "export fn dot<T>(a:T,b:T) -> T { move a }")],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let declaration = snapshot.definition(after(&snapshot, "g::dot")).unwrap();
    assert!(declaration.uri.path().ends_with("/geom.lang"));
    let hint = snapshot.signature_help(after(&snapshot, "i64>`")).unwrap();
    assert_eq!(hint.active_parameter, Some(1));
}

#[test]
fn operator_navigation_uses_syntax_and_ignores_shadowing() {
    let snapshot = check(
        "fn add(n: i64) -> i64 { n }
         fn f(@x: i64) -> i64 { x += 2; x + + x }
         fn g(p: &i64) -> i64 { *p }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    for (prefix, name) in [("x +=", "add_assign"), ("x +", "add"), ("x + +", "pos")] {
        let declaration = snapshot.definition(after(&snapshot, prefix)).unwrap();
        assert!(declaration.uri.path().ends_with("/prelude/ops.lang"));
        assert!(hover(&snapshot, prefix).contains(&format!("fn {name}(")));
    }
    assert!(snapshot.definition(after(&snapshot, "{ ")).is_none());
}

#[test]
fn operator_implementation_uses_both_operand_types() {
    let snapshot = check(
        "struct Step { n: i64; }
impl add(s: Step, n: i64) -> Step { Step { n: s.n + n } }
impl add(n: i64, s: Step) -> i64 { n + s.n }
fn first(s: Step) -> Step { s + 1 }
fn second(s: Step) -> i64 { 2 + s }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    for (prefix, line) in [("s +", 1), ("2 +", 2)] {
        let targets = implementations(&snapshot, prefix);
        assert_eq!(targets.len(), 1, "{prefix}: {targets:?}");
        assert_eq!(targets[0].range.start, Position::new(line, 5));
    }
    // The primitive addition inside the first impl keeps its built-in target.
    let native = snapshot.definition(after(&snapshot, "s.n +")).unwrap();
    assert_eq!(implementations(&snapshot, "s.n +"), [native]);
}

#[test]
fn operator_spans_next_to_explicit_type_arguments_follow_the_parser() {
    let snapshot = check(
        "enum Side<T>{A}
impl<T> eq(a:&Side<T>,b:&Side<T>)->bool { true }
fn f()->bool { Side::A::<i64>==Side::A::<i64> }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let at = after(&snapshot, "i64>=");
    let range = snapshot.hover(at).unwrap().range.unwrap();
    assert_eq!(range.start.character + 1, at.character);
    assert_eq!(range.end.character, at.character + 1);
    let targets = implementations(&snapshot, "i64>=");
    assert_eq!(targets.len(), 1);
    assert_eq!(targets[0].range.start, Position::new(1, 8));
}

#[test]
fn implementation_keeps_local_headers_during_recovery() {
    let snapshot = check(
        "interface<T> fn value(x: &T) -> i64;
impl value(x: &i64) { *x }
fn unfinished(",
        &[],
    );
    assert!(!snapshot.diagnostics.is_empty());
    assert_eq!(implementations(&snapshot, "fn val").len(), 1);
}

fn hover(snapshot: &Snapshot, prefix: &str) -> String {
    let result = snapshot.hover(after(snapshot, prefix)).unwrap();
    let HoverContents::Scalar(MarkedString::LanguageString(code)) = result.contents else {
        panic!()
    };
    code.value
}

fn labels(snapshot: &Snapshot, prefix: &str) -> Vec<String> {
    snapshot
        .completions(after(snapshot, prefix))
        .into_iter()
        .map(|c| c.label)
        .collect()
}

fn type_hints(snapshot: &Snapshot, range: Range) -> Vec<(Position, String)> {
    snapshot
        .inlay_hints(range)
        .into_iter()
        .map(|hint| {
            assert_eq!(hint.kind, Some(InlayHintKind::TYPE));
            assert!(hint.text_edits.is_none());
            let InlayHintLabel::String(label) = hint.label else {
                panic!()
            };
            (hint.position, label)
        })
        .collect()
}

#[test]
fn type_hints_follow_unannotated_let_bindings_in_source_order() {
    let snapshot = check(
        "fn pair() -> (i64, bool) { (7, true) }
         fn main() -> void {
             /* 🦀 */ let @z = [1, 2];
             let (n, flag) = pair();
             let explicit: i64 = n;
             let (a, b): (i64, bool) = pair();
             let _ = explicit;
             { let n = &z[..]; }
             for (item in &z[..]) { }
         }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let full = Range::new(Position::default(), after(&snapshot, "}"));
    let expected = [
        (after(&snapshot, "@z"), ": Array<i64>".to_owned()),
        (after(&snapshot, "(n"), ": i64".to_owned()),
        (after(&snapshot, "flag"), ": bool".to_owned()),
        (after(&snapshot, "let n"), ": &[i64]".to_owned()),
    ];
    assert_eq!(type_hints(&snapshot, full), expected);
    let part = Range::new(expected[1].0, expected[3].0);
    assert_eq!(type_hints(&snapshot, part), expected[1..3]);
}

#[test]
fn hints_do_not_guess_types_when_lowering_failed() {
    let snapshot = check("fn main() -> void { let value = unknown(); }", &[]);
    assert!(!snapshot.diagnostics.is_empty());
    assert!(snapshot
        .inlay_hints(Range::new(Position::default(), after(&snapshot, "}")))
        .is_empty());
}

#[test]
fn function_parameters_are_visible_in_preconditions() {
    let snapshot = check(
        "fn check(n: usize) -> void requires(n > 0) { #positive assert n > 0; #done; }
         fn main() -> void { check(1); #done; }
         prove check { holds #positive; reach #done; }
         prove { reach main#done; }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    assert_eq!(hover(&snapshot, "requires(n"), "n: usize");
    assert_eq!(hover(&snapshot, "#positive assert n"), "n: usize");
    assert_eq!(
        hover(&snapshot, "{ check"),
        "fn check(n: usize) -> void requires(n > 0)"
    );
}

#[test]
fn proofs_resolve_function_markers_and_type_or_callable_parameters() {
    let snapshot = check(
        "import law ./Proof/Order as ord;
         law Ordered(T, less: fn(&T, &T) -> bool) = ord::Ascending(T, less);
         fn check<T>(x: T, less: fn(&T, &T) -> bool) -> void {
             #ok assert true;
             #done;
         }
         fn main() -> void { #ok assert false; }
         prove check { given Ordered(T, less); holds #ok; reach #done; }
         prove { holds main#ok; }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    assert_eq!(hover(&snapshot, "holds #ok"), "#ok assert true");
    assert_eq!(hover(&snapshot, "main#ok"), "#ok assert false");
    assert_eq!(hover(&snapshot, "given Ordered(T"), "T");
    assert_eq!(
        hover(&snapshot, "given Ordered(T, less"),
        "less: fn(&T, &T) -> bool"
    );
    assert_eq!(labels(&snapshot, "holds #"), ["ok"]);
    assert_eq!(labels(&snapshot, "reach #"), ["done", "ok"]);
    assert!(hover(&snapshot, "given Orde").starts_with("law Ordered("));
    let help = snapshot
        .signature_help(after(&snapshot, "given Ordered(T, "))
        .unwrap();
    assert_eq!(help.active_parameter, Some(1));
    let ordinary = labels(&snapshot, "fn main() -> void { ");
    assert!(!ordinary
        .iter()
        .any(|s| matches!(s.as_str(), "ok" | "done" | "Ordered" | "ord")));
    let def = snapshot.definition(after(&snapshot, "reach #do")).unwrap();
    assert_eq!(def.range.start.line, 4);
}

#[test]
fn proof_names_use_module_exports_and_marker_ownership() {
    let snapshot = check(
        "import ./helper as h;
         prove h::Public(u8);
         prove { holds h::run#ready; }",
        &[(
            "helper.lang",
            "export law Public(T) = Hidden(T);
             law Hidden(T) = Other(T);
             export fn run() -> void { #ready assert true; }",
        )],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    assert!(hover(&snapshot, "h::Pub").starts_with("law Public("));
    assert_eq!(hover(&snapshot, "run#rea"), "#ready assert true");
    let labels = labels(&snapshot, "prove h::");
    assert!(labels.contains(&"Public".to_owned()));
    assert!(!labels.contains(&"Hidden".to_owned()));
}

#[test]
fn proof_imports_open_the_lean_module_without_building_it() {
    let snapshot = check("import law /algorithm/Calls as alg;", &[]);
    let destination = snapshot
        .definition(after(&snapshot, "/algorithm/C"))
        .unwrap();
    assert!(destination
        .uri
        .path()
        .ends_with("/algorithm/Proof/Calls.lean"));
}

#[test]
fn proof_queries_use_cached_leaf_signatures_and_lean_locations() {
    use some_lang::{driver::editor, ids::Span};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let main = root.join("main.lang");
    let source = "import law ./Order;
                  import law ./Order as ord;
                  import law ./Unavailable as missing;
                  import ./api as api;
                  law Sorted(T, less: fn(&T, &T) -> bool) = ord::Ascending(T, less);
                  prove Ascending(u8, lt);
                  prove api::order::Ascending(u8, lt);
                  prove api::hidden::Ascending(u8, lt);
                  prove missing::Ascending(u8, lt);
                  fn main() -> void { }";
    let api = "export import law ./Order as order;
               import law ./Order as hidden;";
    let buffers = BTreeMap::from([
        (main.clone(), source.to_owned()),
        (root.join("api.lang"), api.to_owned()),
    ]);
    let sdk = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let mut report = editor::check(&main, &buffers, &sdk);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let lean = report
        .sources
        .add_file(
            root.join("Order.lean").to_str().unwrap(),
            "namespace Fixture\ndef Ascending",
        )
        .unwrap();
    for import in report.parsed.values().flat_map(|f| &f.proofs.law_imports) {
        if import.path == "./Order" {
            report.law_exports.insert(
                import.span,
                vec![editor::LawExport {
                    name: "Ascending".into(),
                    full_name: "Fixture.Ascending".into(),
                    params: vec!["T: type".into(), "less: fn(&T, &T) -> bool".into()],
                    span: Span::new(lean, 22, 31),
                }],
            );
        }
    }
    let snapshot = Snapshot::new(report, BTreeMap::new());
    for prefix in ["ord::", "api::order::"] {
        assert_eq!(labels(&snapshot, prefix), ["Ascending"]);
    }
    for prefix in ["api::hidden::", "missing::"] {
        assert!(labels(&snapshot, prefix).is_empty());
    }
    assert!(!labels(&snapshot, "fn main() -> void { ")
        .iter()
        .any(|s| s == "Ascending"));
    assert!(!snapshot.outline().iter().any(|s| s.name == "Ascending"));
    assert_eq!(
        hover(&snapshot, "prove Asce"),
        "law Ascending(T: type, less: fn(&T, &T) -> bool)  // Fixture.Ascending"
    );
    let help = snapshot
        .signature_help(after(&snapshot, "ord::Ascending(T, "))
        .unwrap();
    assert_eq!(help.active_parameter, Some(1));
    let parameters = help.signatures[0].parameters.as_ref().unwrap();
    assert_eq!(parameters.len(), 2);
    assert_eq!(
        parameters[1].label,
        ParameterLabel::Simple("less: fn(&T, &T) -> bool".into())
    );
    let destination = snapshot
        .definition(after(&snapshot, "api::order::Asc"))
        .unwrap();
    assert!(destination.uri.path().ends_with("/Order.lean"));
    assert_eq!(
        destination.range,
        Range::new(Position::new(1, 4), Position::new(1, 13))
    );
}

#[test]
fn lookup_obeys_local_scopes_and_initializer_order() {
    let snapshot = check(
        "fn read(x: i64) -> i64 {
        { let x = x > 0; let condition = x; }
        x
    }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    assert_eq!(hover(&snapshot, "let x = x"), "x: i64");
    assert_eq!(hover(&snapshot, "condition = x"), "let x: bool");
    assert_eq!(hover(&snapshot, "x"), "x: i64");
    let position = after(&snapshot, "condition = x");
    let location = snapshot.definition(position).unwrap();
    assert_eq!(location.range.start, after(&snapshot, "{ let "));
    assert!(!labels(&snapshot, "x")
        .iter()
        .any(|name| name == "condition"));
}

#[test]
fn partial_member_and_namespace_completions_follow_exports() {
    let modules = [
        ("facade.lang", "export import ./data as api;"),
        (
            "data.lang",
            "export struct Data { private secret: i64; value: i64; }
                       export fn read(d: &Data) -> i64 = .read { (*d).value }
                       fn internal() -> void {}",
        ),
    ];
    let prefix = "import ./facade as f; fn consume(d: f::api::Data) -> void { ";
    let ns = check(&format!("{prefix}f::api::"), &modules);
    assert_eq!(labels(&ns, "::"), ["Data", "read"]);
    let location = ns.definition(after(&ns, "./facade")).unwrap();
    assert!(location.uri.path().ends_with("/facade.lang"));
    let field = check(&format!("{prefix}d."), &modules);
    let names = labels(&field, ".");
    assert!(names.iter().any(|name| name == "value"), "{names:?}");
    assert!(!names.iter().any(|name| name == "secret"));
    let selector = check(&format!("{prefix}d.f::api::"), &modules);
    assert_eq!(labels(&selector, "::"), ["read"]);
}

#[test]
fn dot_completion_filters_unrelated_types_and_keeps_generic_selectors() {
    let snapshot = check(
        "struct Point { x: i64; }
        struct Size { width: i64; }
        fn get(p: &Point) -> i64 = .get { (*p).x }
        fn resize(s: Size) -> void = .resize {}
        fn main() -> void { let p = Point { x: 1 }; p.",
        &[],
    );
    let names = labels(&snapshot, "p.");
    for label in ["x", "get", "clone"] {
        assert!(names.iter().any(|s| s == label), "{names:?}");
    }
    assert!(!names.iter().any(|s| s == "width" || s == "resize"));
    assert!(!names.iter().any(|s| s == "+" || s == "==" || s == "+="));
}

#[test]
fn prelude_is_visible_during_recovery() {
    let snapshot = check("fn main() -> void { let n = 7; ", &[]);
    let names = labels(&snapshot, "; ");
    for label in ["n", "array", "Option", "Clone", "bool", "while"] {
        assert!(names.iter().any(|s| s == label), "{label} missing");
    }
    assert!(!names.iter().any(|s| s == "print" || s == "print_i64"));
    let option = check("fn main() -> void { Option::", &[]);
    assert_eq!(labels(&option, "Option::"), ["None", "Some"]);
    let complete = check("fn main() -> void { let xs = array::<i64>(); }", &[]);
    assert_eq!(hover(&complete, "array"), "fn array<T>() -> Array<T>");
}

#[test]
fn signature_help_uses_the_innermost_call_and_omits_the_receiver() {
    let snapshot = check(
        "fn add(x: i64, y: i64) -> i64 = y.plus { x + y }
        fn main() -> void { let n = add(add(1, 2), 3); let m = n.plus(4); }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let signature = |text| snapshot.signature_help(after(&snapshot, text)).unwrap();
    assert_eq!(signature("add(1, ").active_parameter, Some(1));
    assert_eq!(signature("add(1, 2)").active_parameter, Some(0));
    assert_eq!(signature("add(1, 2), ").active_parameter, Some(1));
    let call = signature("n.plus(");
    let parameters = call.signatures[0].parameters.as_ref().unwrap();
    assert_eq!(parameters.len(), 1);
    assert_eq!(parameters[0].label, ParameterLabel::Simple("x: i64".into()));
    assert!(snapshot
        .signature_help(after(&snapshot, "n.plus(4)"))
        .is_none());
    let unfinished = check("fn main() -> void { push(&mut xs, ", &[]);
    assert_eq!(
        unfinished
            .signature_help(after(&unfinished, ", "))
            .unwrap()
            .active_parameter,
        Some(1)
    );
}

fn token_kinds(snapshot: &Snapshot) -> Vec<(String, String, u32)> {
    let legend = highlight::legend();
    let mut start = Position::default();
    let mut previous = start;
    let mut tokens = Vec::new();
    for token in snapshot.semantic_tokens().data {
        if token.delta_line != 0 {
            start.character = 0;
            start.line += token.delta_line;
        }
        start.character += token.delta_start;
        assert!(start >= previous && token.length > 0, "{token:?}");
        previous = Position::new(start.line, start.character + token.length);
        let first = positions::offset(snapshot.file(), start).unwrap();
        let last = positions::offset(snapshot.file(), previous).unwrap();
        let text = &snapshot.file().text()[first as usize..last as usize];
        assert_eq!(text.encode_utf16().count(), token.length as usize);
        let kind = legend.token_types[token.token_type as usize].as_str();
        tokens.push((text.into(), kind.into(), token.token_modifiers_bitset));
    }
    tokens
}

#[test]
fn tokens_cover_utf16_line_fragments_and_distinguish_declarations() {
    let snapshot = check("/* 🦀\r\ncomment */ fn read(x: i64) -> i64 {\r\n    let s = r#\"λ\ntext\"#; // x\r\n    x\r\n}", &[]);
    let tokens = token_kinds(&snapshot);
    for (text, kind, flags) in [
        ("/* 🦀", "comment", 0),
        ("comment */", "comment", 0),
        ("read", "function", 1),
        ("x", "parameter", 1),
        ("i64", "type", 2),
        ("r#\"λ", "string", 0),
        ("text\"#", "string", 0),
        ("x", "parameter", 0),
    ] {
        assert!(
            tokens.contains(&(text.into(), kind.into(), flags)),
            "{tokens:?}"
        );
    }
    assert!(labels(&snapshot, "comment").is_empty());
    assert!(labels(&snapshot, "text").is_empty());
}

#[test]
fn record_initializers_and_inferred_bindings_select_the_declaring_module() {
    let snapshot = check(
        "import ./left as a; import ./right as b;
         fn main() -> void {
             let first = a::Item { value: true };
             let second = b::create();
             let sum = second.value + 1;
         }",
        &[
            ("left.lang", "export struct Item { value: bool; }"),
            (
                "right.lang",
                "export struct Item { value: i64; }
                 export fn create() -> Item { Item { value: 1 } }",
            ),
        ],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    assert!(hover(&snapshot, "{ value").contains("bool"));
    assert!(hover(&snapshot, "second.value").contains("i64"));
    let location = snapshot.definition(after(&snapshot, "second.val")).unwrap();
    assert!(location.uri.path().ends_with("/right.lang"));
}

#[test]
fn the_standard_library_exposes_public_signatures_while_typing() {
    let snapshot = check("import /fmt as fmt; fn main() -> void { @(fmt::", &[]);
    let result = snapshot.completions(after(&snapshot, "fmt::"));
    for name in [
        "println",
        "eprintln",
        "try_println",
        "try_eprintln",
        "write_fmt",
    ] {
        let item = result.iter().find(|item| item.label == name).unwrap();
        assert!(item.detail.as_ref().unwrap().contains("f: &m::Fragment"));
    }
    assert!(result.iter().all(|item| item.label != "main"));
}

#[test]
fn generated_functions_and_copied_locals_use_original_locations() {
    let snapshot = check(
        r#"import /meta as m;
@(|f| m::replace(m::text("fn combine(a: i64, b: i64) -> i64 { a + b }"))) { opaque $ % }
fn main() -> void {
    let before = 40;
    let result = combine(@(|f| m::replace(m::text("before"))) {}, 2);
    let saved = result;
}"#,
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let generated = Position::new(1, 2);
    assert!(labels(&snapshot, "opaque").is_empty());
    let call = after(&snapshot, "let result = comb");
    assert_eq!(snapshot.definition(call).unwrap().range.start, generated);
    assert_eq!(
        hover(&snapshot, "let result = comb"),
        "fn combine(a: i64, b: i64) -> i64"
    );
    assert_eq!(hover(&snapshot, "let saved = res"), "let result: i64");
    let hints = type_hints(
        &snapshot,
        Range::new(Position::default(), after(&snapshot, "}")),
    );
    assert_eq!(
        hints,
        [
            (after(&snapshot, "let before"), ": i64".to_owned()),
            (after(&snapshot, "let result"), ": i64".to_owned()),
            (after(&snapshot, "let saved"), ": i64".to_owned()),
        ]
    );
    assert_eq!(
        snapshot
            .definition(after(&snapshot, "let saved = res"))
            .unwrap()
            .range
            .start,
        Position::new(4, 8),
    );
    let names = labels(&snapshot, "let saved = ");
    assert!(names.iter().any(|s| s == "before"));
    assert!(names.iter().any(|s| s == "combine"));
    assert!(!names
        .iter()
        .any(|s| s == "a" || s == "b" || s.starts_with('<')));
    let signature = |prefix| snapshot.signature_help(after(&snapshot, prefix)).unwrap();
    assert_eq!(signature("))) {}").active_parameter, Some(0));
    assert_eq!(signature("))) {}, ").active_parameter, Some(1));
    let outline = snapshot.outline();
    let find = |name| outline.iter().find(|s| s.name == name).unwrap();
    assert_eq!(find("combine").selection_range.start, generated);
    assert_eq!(find("main").selection_range.start, Position::new(2, 3));
    assert_eq!(find("main").range.end, Position::new(6, 1));
}

#[test]
fn expanded_modules_keep_their_type_identity_for_record_fields() {
    let snapshot = check(
        r#"import /meta as m;
import ./records as r;
@(|f| m::keep()) fn main() -> void {
    let row = r::create();
    let saved = r::Row { value: row.value };
}"#,
        &[(
            "records.lang",
            r#"import /meta as m;
@(|f| m::replace(m::text("export struct Row { value: i64; }"))) {}
export fn create() -> Row { Row { value: 1 } }"#,
        )],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let original = snapshot.definition(after(&snapshot, "r::cre")).unwrap();
    assert_eq!(original.range.start, Position::new(2, 10));
    for prefix in ["r::Ro", "Row { val", "row.val"] {
        let location = snapshot.definition(after(&snapshot, prefix)).unwrap();
        assert!(location.uri.path().ends_with("/records.lang"));
        assert_eq!(location.range.start, Position::new(1, 2));
    }
    assert_eq!(hover(&snapshot, "row.val"), "value: i64");
    assert!(labels(&snapshot, "row.").iter().any(|s| s == "value"));
}

#[test]
fn generated_imports_do_not_capture_the_transformation_header() {
    let snapshot = check(
        r#"import ./transform as t;
@(t::inject) {}
fn main() -> void { let n = injected::number(); }"#,
        &[
            (
                "transform.lang",
                r#"import /meta as m;
export fn inject(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
    m::replace(m::text("import ./api as injected;"))
}"#,
            ),
            ("api.lang", "export fn number() -> i64 { 42 }"),
        ],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    assert!(hover(&snapshot, "t::inj").starts_with("fn inject("));
    let transform = snapshot.definition(after(&snapshot, "t::inj")).unwrap();
    assert!(transform.uri.path().ends_with("/transform.lang"));
    assert_eq!(hover(&snapshot, "injected::num"), "fn number() -> i64");
    let api = snapshot
        .definition(after(&snapshot, "injected::num"))
        .unwrap();
    assert!(api.uri.path().ends_with("/api.lang"));
}

#[test]
fn a_copied_braced_input_exposes_its_original_identifiers() {
    let snapshot = check(
        r#"import /meta as m;
@(|f| {
    let name = m::fresh("hidden");
    let @code = m::text("fn ");
    m::emit(&mut code, &name);
    m::emit(&mut code, "() -> void {}");
    m::append([move code])
}) {
    fn kept(n: i64) -> i64 { /* retained */ n + 1 }
}
fn main() -> void { let value = kept(41); }"#,
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    assert_eq!(hover(&snapshot, "fn kep"), "fn kept(n: i64) -> i64");
    assert_eq!(hover(&snapshot, "*/ n"), "n: i64");
    assert!(labels(&snapshot, "retained").is_empty());
    let location = snapshot
        .definition(after(&snapshot, "value = kep"))
        .unwrap();
    assert_eq!(location.range.start, Position::new(8, 7));
    assert!(!snapshot
        .outline()
        .iter()
        .any(|symbol| symbol.name.contains("hidden")));
}

#[test]
fn builtin_names_resolve_to_their_sdk_declarations() {
    let snapshot = check(
        "fn main() -> void {
            let layout = RowLayout { first: 0, count: 1, step: 1 };
            let x: Option<i64> = Option::Some(7);
            let xs = array::<i64>();
        }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    for (name, file) in [
        ("RowLayout", "types.lang"),
        ("first", "types.lang"),
        ("Some", "types.lang"),
        ("array", "collections.lang"),
    ] {
        let location = snapshot.definition(after(&snapshot, name)).unwrap();
        let path = location.uri.to_file_path().unwrap();
        assert!(path.ends_with(format!("prelude/builtins/{file}")));
        let source = std::fs::read_to_string(path).unwrap();
        let range = location.range;
        let line = source.lines().nth(range.start.line as usize).unwrap();
        assert_eq!(
            &line[range.start.character as usize..range.end.character as usize],
            name
        );
    }
}

#[test]
fn checked_receiver_projections_use_the_prelude_signatures() {
    let snapshot = check(
        "interface<T> fn read(x: &T) -> i64;
        impl read(x: &i64) { *x }
        fn main() -> void {
            let @owner: Box<dyn read> = boxed(4);
            let a = dyn_ref::<i64>(&*owner);
            let b = dyn_mut::<i64>(&mut *owner);
        }",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let names = labels(&snapshot, "dyn_");
    let tokens = token_kinds(&snapshot);
    for (name, parameter, result) in [
        ("dyn_ref", "view: &D", "Option<&T>"),
        ("dyn_mut", "view: &mut D", "Option<&mut T>"),
    ] {
        assert!(names.iter().any(|s| s == name));
        assert!(tokens.contains(&(name.into(), "interface".into(), 2)));
        assert!(hover(&snapshot, name).contains(result));
        let signature = snapshot
            .signature_help(after(&snapshot, &format!("{name}::<i64>(")))
            .unwrap();
        let params = signature.signatures[0].parameters.as_ref().unwrap();
        assert_eq!(params[0].label, ParameterLabel::Simple(parameter.into()));
        let location = snapshot.definition(after(&snapshot, name)).unwrap();
        assert!(location
            .uri
            .path()
            .ends_with("/prelude/builtins/types.lang"));
    }
}

#[test]
fn named_table_headers_and_generated_code_use_their_own_locations() {
    let snapshot = check(
        "import /sql;\n/* 🦀 */ @(table)\nstruct Player { id: i64; }\n\
         @(table) struct Team { id: i64; }\nfn main() -> void {}",
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let declaration = snapshot
        .definition(after(&snapshot, "/* 🦀 */ @(ta"))
        .unwrap();
    assert!(declaration.uri.path().ends_with("/sql/derive.lang"));
    let source = std::fs::read_to_string(declaration.uri.to_file_path().unwrap()).unwrap();
    let range = declaration.range;
    let line = source.lines().nth(range.start.line as usize).unwrap();
    assert_eq!(
        &line[range.start.character as usize..range.end.character as usize],
        "table"
    );
    // UTF-16 positions cover the annotation delimiters as well as its name.
    for column in 9..=17 {
        let at = Position::new(1, column);
        assert_eq!(snapshot.definition(at).as_ref(), Some(&declaration));
        assert_eq!(
            snapshot.implementations(at, std::iter::once(&snapshot)),
            std::slice::from_ref(&declaration)
        );
    }
    let info = hover(&snapshot, "/* 🦀 */ @(ta");
    assert!(
        info.contains("fn table(") && info.contains("struct PlayerColumns"),
        "{info}"
    );
    let one = snapshot
        .expansion(Some(after(&snapshot, "struct Pla")))
        .unwrap();
    assert_eq!(one.name, "table");
    assert_eq!(one.range.start, Position::new(1, 9));
    assert!(one.text.contains("struct Player {") && one.text.contains("fn players<"));
    assert!(!one.text.contains("Team") && !one.text.contains("fn main"));
    let second = snapshot
        .expansion(Some(after(&snapshot, "@(table")))
        .unwrap();
    assert!(second.text.contains("TeamColumns") && !second.text.contains("Player"));
    assert!(snapshot
        .expansion(Some(after(&snapshot, "fn main")))
        .is_none());
    let all = snapshot.expansion(None).unwrap();
    assert!(
        all.text.contains("fn main")
            && all.text.contains("PlayerColumns")
            && all.text.contains("TeamColumns")
    );
    assert!(!all.text.contains("@(table)") && !all.text.contains("__invoke"));
}

#[test]
fn failed_and_disabled_headers_keep_unsaved_reexports_without_running_them() {
    use some_lang::driver::editor::{self, MetaMode};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let main = root.join("main.lang");
    let facade = root.join("ops.lang");
    let actual = root.join("actual.lang");
    let buffers = BTreeMap::from([
        (main.clone(), "import ./ops as o;\n@(o::make) {}\nfn main() -> void {}".into()),
        (facade, "export import ./actual;".into()),
        (actual.clone(), "import /meta as m;\n// Documented in an unsaved buffer.\nexport fn make(f: &m::Fragment) -> Result<m::Expansion, m::Error> { Result::Err(m::error(\"rejected\")) }".into()),
    ]);
    let sdk = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let syntax = editor::transformation_syntax(&main, &buffers, &sdk).unwrap();
    assert!(syntax.diagnostics.is_empty());
    let disabled = editor::check_with_meta(&main, &buffers, &sdk, MetaMode::Off);
    assert_eq!(disabled.diagnostics[0].code.code(), "I003");
    let failed = editor::check(&main, &buffers, &sdk);
    assert!(failed.diagnostics[0].message.contains("rejected"));
    for report in [syntax, disabled, failed] {
        let snapshot = Snapshot::new(report, BTreeMap::new());
        let position = after(&snapshot, "@(o::ma");
        let target = snapshot.definition(position).unwrap();
        assert_eq!(target.uri.to_file_path().unwrap(), actual);
        assert_eq!(target.range.start, Position::new(2, 10));
        assert_eq!(implementations(&snapshot, "@(o::ma"), [target]);
        assert!(hover(&snapshot, "@(o::ma").contains("Documented in an unsaved buffer"));
        assert!(snapshot.expansion(Some(position)).is_none());
        assert!(snapshot.expansion(None).is_none());
    }
}

#[test]
fn a_macro_path_does_not_resolve_to_a_shadowing_target_binding() {
    let snapshot = check(
        "import ./ops; fn main() -> void { let value = true; let x = @(value) {}; let y = value; }",
        &[("ops.lang", "import /meta as m; export fn value(f: &m::Fragment) -> Result<m::Expansion, m::Error> { m::replace(m::text(\"42\")) }")],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    assert!(hover(&snapshot, "@(val").contains("fn value("));
    assert!(implementations(&snapshot, "@(val")[0]
        .uri
        .path()
        .ends_with("/ops.lang"));
    assert_eq!(hover(&snapshot, "let y = val"), "let value: bool");
    assert!(implementations(&snapshot, "let y = val").is_empty());
}

#[test]
fn a_stack_exposes_intermediate_output_and_keeps_the_input_of_append() {
    let snapshot = check(
        r#"import /meta as m;
@(|f| m::replace(m::text("struct Row {}")))
@(|f| m::append([m::text("fn added() -> void {}")])) { replaced }
fn main() -> void {}"#,
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    let partial = snapshot
        .expansion(Some(after(&snapshot, "m::repl")))
        .unwrap();
    assert_eq!(partial.text, "struct Row {}");
    let final_step = snapshot
        .expansion(Some(after(&snapshot, "m::app")))
        .unwrap();
    assert_eq!(final_step.text, "struct Row {}\n\nfn added() -> void {}");
    assert_eq!(
        snapshot
            .expansion(Some(after(&snapshot, "replaced")))
            .unwrap()
            .text,
        final_step.text
    );
}

#[test]
fn partially_copied_fragments_navigate_only_retained_source() {
    let snapshot = check(
        r#"import /meta as m;
fn take(x: i64) -> i64 { x }
fn main() -> void {
    let kept = 42;
    let discarded = true;
    let n = @(|f| m::replace(m::slice(f, 0, 10))) {take(kept) discarded};
}"#,
        &[],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    assert_eq!(hover(&snapshot, "{take"), "fn take(x: i64) -> i64");
    assert_eq!(hover(&snapshot, "take(kep"), "let kept: i64");
    assert!(snapshot
        .definition(after(&snapshot, "kept) disc"))
        .is_none());
}

#[test]
fn a_retained_nested_header_has_its_own_preview() {
    let snapshot = check(
        r#"import ./ops as op;
fn main() -> void { let n = @(op::keep) { @(op::number) {} }; }"#,
        &[(
            "ops.lang",
            r#"import /meta as m;
export fn keep(f: &m::Fragment) -> Result<m::Expansion, m::Error> { m::keep() }
export fn number(f: &m::Fragment) -> Result<m::Expansion, m::Error> { m::replace(m::text("42")) }"#,
        )],
    );
    assert!(
        snapshot.diagnostics.is_empty(),
        "{:?}",
        snapshot.diagnostics
    );
    assert!(hover(&snapshot, "op::num").contains("fn number("));
    let inner = snapshot
        .expansion(Some(after(&snapshot, "op::num")))
        .unwrap();
    assert_eq!(inner.text, "42");
    let outer = snapshot
        .expansion(Some(after(&snapshot, "op::kee")))
        .unwrap();
    assert_eq!(outer.text.trim(), "@(op::number) {}");
    let all = snapshot.expansion(None).unwrap();
    assert!(all.text.contains("42") && !all.text.contains("@("));
}

#[test]
fn qualified_calls_follow_type_changes_across_private_imports() {
    let s = check(
        "import ./api as a;
        fn read() -> i64 { a::make().a::keep().a::convert().a::keep().answer }",
        &[
            ("types.lang", "export struct First { n: i64; }
            export struct Second { answer: i64; }"),
            ("api.lang", "import ./types as t;
            export fn make() -> t::First { t::First { n: 42 } }
            export fn keep<T>(value: T) -> T = .keep { move value }
            export fn convert(value: t::First) -> t::Second = .convert { t::Second { answer: value.n } }"),
        ],
    );
    assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
    assert_eq!(hover(&s, ".answer"), "answer: i64");
    assert!(s
        .definition(after(&s, ".answer"))
        .unwrap()
        .uri
        .path()
        .ends_with("/types.lang"));
    assert!(labels(&s, "make().a::").contains(&"convert".to_owned()));
    assert!(!labels(&s, "convert().a::").contains(&"convert".to_owned()));
    assert!(!labels(&s, "{ a::").contains(&"t".to_owned()));
}
