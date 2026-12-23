//! A checked proof binds exactly the Lean definitions selected by the source.
use std::fs;
use std::path::Path;

#[path = "support/proofs.rs"]
mod proofs;
use proofs::{accept, cli, reject};

fn indexed_exports(root: &Path) -> Vec<String> {
    let entry = root.join("main.lang").canonicalize().unwrap();
    let sdk = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
    let buffers = [(entry.clone(), fs::read_to_string(&entry).unwrap())].into();
    some_lang::driver::editor::check(&entry, &buffers, &sdk)
        .law_exports
        .into_values()
        .flatten()
        .map(|e| e.full_name)
        .collect()
}

fn write(root: &Path, name: &str, text: &str) {
    let file = root.join(name);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(file, text).unwrap();
}

const LAWS: &str = r#"import SomeLang
namespace Order
open SomeLang
@[some_law "T: type"]
def Byte (t : Law.TypeBinding) : Prop := t.ty = .int .u8
@[some_law "T: type"]
def Compatible (t : Law.TypeBinding) : Prop := t.ty = .int .u8
end Order
"#;

#[test]
fn reexported_composition_and_direct_package_import_select_the_same_definition() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "some.toml",
        r#"manifest_version = 1
[package]
name = "program"
kind = "project"
[project]
default = "run"
[project.entries]
run = "main.lang"
verify = "main.lang"
[dependencies.lib]
path = "lib"
[proof.entries.verify]
check = true
reuse_dependencies = false
"#,
    );
    write(
        root,
        "lib/some.toml",
        r#"manifest_version = 1
[package]
name = "lib"
kind = "library"
root = "src"
[some.exports]
"collections/alpha" = "alpha.lang"
"collections/list" = "api.lang"
"collections/list/Nested" = "shadow.lang"
"#,
    );
    // Alpha sorts before list and shares its Proof directory. The source
    // that imports ./Proof/Order still determines its public module name.
    write(root, "lib/src/alpha.lang", "export struct Tag {}");
    write(root, "lib/src/shadow.lang", "export struct Shadow {}");
    write(
        root,
        "lib/src/api.lang",
        r#"export import law ./Proof/Order as spec;
export law Required(U) = spec::Byte(U) + spec::Compatible(U);
"#,
    );
    let library = "lib/src/Proof/Order.lean";
    write(
        root,
        "main.lang",
        r#"import collections/list as list;
import law collections/list/Order as direct;
law Complete(T) = list::Required(T) + direct::Byte(T);
prove Complete(u8);
fn main() -> void {}
"#,
    );

    // A normal executable has no dependence on the presence of the Lean file.
    accept(cli(root, &["check"]));
    assert!(!root.join(".some-build").exists());
    let helper = "lib/src/Proof/Helper.lean";
    write(root, helper, "import SomeLang\n");
    let source = LAWS.replace(
        "import SomeLang",
        "import SomeLang.Packages.collections.list.Helper",
    );
    write(root, library, &source);
    let verify = &["check", "--entry", "verify"];
    let list = accept(cli(root, &["proof", "list", "--entry", "verify"]));
    assert!(
        list.contains("law  Complete(T) = Order.Byte(T) + Order.Compatible(T)"),
        "{list}"
    );
    assert!(list.contains("from collections/list/Order"), "{list}");
    assert!(!list.contains("api.lean"), "{list}");
    assert!(!list.contains("skipped  law Required"), "{list}");
    // Both the direct import and the package re-export use the same index.
    assert_eq!(
        indexed_exports(root)
            .iter()
            .filter(|s| *s == "Order.Byte")
            .count(),
        2
    );
    write(root, helper, "import SomeLang\n-- changed dependency\n");
    assert!(indexed_exports(root).is_empty());
    accept(cli(root, &["proof", "init", "--entry", "verify"]));
    let template = fs::read_to_string(root.join("main.lean")).unwrap();
    assert_eq!(template.matches("theorem ").count(), 1, "{template}");
    write(
        root,
        "main.lean",
        &template.replace("some_auto", "exact ⟨rfl, rfl⟩"),
    );
    accept(cli(root, verify));
    assert!(!root.join("lib/src/.some-build").exists());

    // Keep the first conjunct true. Reusing the old theorem after this
    // change, or losing the second conjunct, would make the check succeed.
    write(
        root,
        library,
        &source.replace(
            "Compatible (t : Law.TypeBinding) : Prop := t.ty = .int .u8",
            "Compatible (t : Law.TypeBinding) : Prop := t.ty = .int .i32",
        ),
    );
    reject(cli(root, verify), "P002", "mismatch");
    accept(cli(root, &["check"]));

    // Two distinct logical names for one physical file must not compete
    // to determine the source module behind a Lean selector.
    write(
        root,
        "main.lang",
        r#"import law collections/list/Order as a;
import law collections/alpha/Order as b;
fn main() -> void {}
"#,
    );
    reject(cli(root, verify), "P002", "imported through both 'SomeLang.Packages.collections.alpha.Order' and 'SomeLang.Packages.collections.list.Order'");

    // An export whose name matches a child of another export has priority
    // for package imports. It cannot redirect an explicit relative import.
    write(root, "lib/src/Proof/Nested.lean", LAWS);
    write(root, "lib/src/shadow.lean", LAWS);
    write(
        root,
        "lib/src/api.lang",
        "export import law ./Proof/Nested as spec;",
    );
    write(
        root,
        "main.lang",
        r#"import collections/list as list;
prove list::spec::Byte(u8);
fn main() -> void {}
"#,
    );
    reject(
        cli(root, verify),
        "P002",
        "law module 'SomeLang.Packages.collections.list.Nested' denotes",
    );
}

#[test]
fn a_law_import_respects_the_selected_sdk_and_checks_even_without_a_goal() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "std/some.toml",
        r#"manifest_version = 1
[package]
name = "std"
kind = "stdlib"
[some.exports]
"/algorithm" = "algorithm/algorithm.lang"
"#,
    );
    write(
        root,
        "std/algorithm/algorithm.lang",
        "export fn version() -> u8 { 1 }",
    );
    let law = "std/algorithm/Proof/Order.lean";
    write(root, law, LAWS);
    write(
        root,
        "main.lang",
        r#"import law /algorithm/Order as o;
law Both(T) = o::Byte(T) + o::Compatible(T);
fn main() -> void {}
"#,
    );
    let check = &["check", "main.lang", "--std-root", "std"];
    accept(cli(root, check));
    assert!(!root.join("main.lean").exists());
    write(root, law, &LAWS.replace("Compatible", "Renamed"));
    reject(cli(root, check), "P002", "unknown law 'o::Compatible'");
}

#[test]
fn law_parameter_names_and_kinds_come_from_the_checked_module() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "Proof/Spec.lean",
        r#"import SomeLang
namespace Selected
open SomeLang
@[some_law "T: type, f: fn(&T, &T) -> bool"]
def Comparable (_ : Law.TypeBinding) (_ : Law.Operation) : Prop := True
def Ordinary (_ : Law.TypeBinding) : Prop := True
end Selected
"#,
    );
    let template = &["proof", "show", "main.lang"];
    for (call, reason) in [
        ("Comparable(u8)", "expects 2 argument"),
        ("Comparable(u8, missing)", "unknown function 'missing'"),
        (
            "Comparable(u8, bad)",
            "does not match the expected signature",
        ),
        ("Ordinary(i32)", "unknown law 'spec::Ordinary'"),
    ] {
        let source = format!(
            "import law ./Proof/Spec as spec;
fn bad(a: &u8) -> bool {{ *a == 0 }}
prove spec::{call};
fn main() -> void {{}}
"
        );
        write(root, "main.lang", &source);
        reject(cli(root, template), "P002", reason);
    }
}

#[test]
fn a_client_cannot_shadow_the_interface_named_by_a_reexported_law() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "Spec.lean",
        r#"import SomeLang
namespace Verify
open SomeLang
def resultKind (t : Law.TypeBinding) : Option Ty := do
  let op ← t.operation? "project"
  let body ← op.program.bodies[op.body]?
  let result ← body.locals[body.returnLocal]?
  return result.ty

@[some_law "T: project"]
def ReturnsI32 (t : Law.TypeBinding) : Prop :=
  resultKind t = some (.int .i32)
end Verify
"#,
    );
    write(
        root,
        "api.lang",
        r#"import law ./Spec as internal;
interface<T> fn project(x: T) -> i32;
impl project(x: u8) { x as i32 }
export law Checks(T: project) = internal::ReturnsI32(T);
"#,
    );
    write(
        root,
        "main.lang",
        r#"import ./api as dep;
interface<T> fn project(x: T) -> bool;
impl project(x: u8) { x > 0 }
prove dep::Checks(u8);
fn main() -> void {}
"#,
    );
    accept(cli(root, &["proof", "init", "main.lang"]));
    let template = fs::read_to_string(root.join("main.lean")).unwrap();
    assert!(template.contains("Verify.ReturnsI32"), "{template}");
    write(root, "main.lean", &template.replace("some_auto", "rfl"));
    accept(cli(root, &["check", "main.lang"]));
}

#[test]
fn bundled_comparator_laws_are_available_from_the_sdk_index_and_their_source_import() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "index.lean",
        "import SomeLang.Std\n#check Order.ofAscending\n#check Equality.ofBool\n",
    );
    accept(cli(root, &["check", "index.lean"]));
    accept(cli(
        root,
        &[
            "check",
            "index.lean",
            "--std-root",
            concat!(env!("CARGO_MANIFEST_DIR"), "/std"),
        ],
    ));
    write(
        root,
        "main.lang",
        r#"import law /algorithm/Order as ord;
law Ascending(T, less: fn(&T, &T) -> bool) =
    ord::AcceptsSmaller(T, less) + ord::RejectsEqualOrLarger(T, less);
fn asc(x: &u8, y: &u8) -> bool { *x < *y }
prove Ascending(u8, asc);
fn main() -> void {}
"#,
    );
    let show = accept(cli(root, &["proof", "show", "main.lang"]));
    assert!(indexed_exports(root)
        .iter()
        .any(|entry| entry.ends_with(".AcceptsSmaller")));
    assert!(
        show.contains("Order.AcceptsSmaller") && show.contains("Order.RejectsEqualOrLarger"),
        "{show}"
    );
    assert!(show.contains("from SomeLang.Std.Algorithm.Order"), "{show}");
}

#[test]
fn a_comparison_theorem_can_supply_order_laws_only_for_the_same_implementation() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let source = r#"import /algorithm/laws as rules;
fn asc(a: &u8, b: &u8) -> bool { *a < *b }
fn other(a: &u8, b: &u8) -> bool { *a < *b }
prove rules::Ascending(u8, asc);
prove rules::StrictWeakOrder(u8, other);
fn main() -> void {}
"#;
    write(root, "main.lang", source);
    write(
        root,
        "main.lean",
        r#"import SomeLang
some_lang assertions
open SomeLang SomeLang.Proof

theorem laws.rules_Ascending_u8_asc.holds_proof : laws.rules_Ascending_u8_asc.holds := by
  apply Order.ofCompare (w := .u8) rfl
  intro a b ha hb
  apply Law.Operation.Returns.ofCheck 48
  intro oracle
  mir_step

theorem laws.rules_StrictWeakOrder_u8_other.holds_proof : laws.rules_StrictWeakOrder_u8_other.holds := by
  some_auto fuel 0 using [laws.rules_Ascending_u8_asc.holds_proof]
"#,
    );
    let check = &["check", "main.lang"];
    accept(cli(root, check));
    // The second comparator still has the same type, but it now accepts ties.
    let changed = source.replace(
        "fn other(a: &u8, b: &u8) -> bool { *a < *b }",
        "fn other(a: &u8, b: &u8) -> bool { *a == *b }",
    );
    write(root, "main.lang", &changed);
    let error = cli(root, check);
    let stderr = String::from_utf8_lossy(&error.stderr);
    assert!(stderr.contains("main.lang:5:7"), "{stderr}");
    reject(error, "P002", "some_auto could not prove the law");
}

#[test]
fn editor_reads_only_fresh_law_exports_and_never_trusts_them_for_verification() {
    use some_lang::driver::editor;
    use std::collections::BTreeMap;

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let sdk = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
    let entry = root.join("main.lang");
    let provider = root.join("Proof/Spec.lean");
    let source = "import law ./Proof/Spec as spec; fn main() -> void {}";
    let lean = r#"import SomeLang
namespace Operations
open SomeLang
@[some_law "T: type, less: fn(&T, &T) -> bool"]
def Ordered (_ : Law.TypeBinding) (_ : Law.Operation) : Prop := True
end Operations
"#;
    write(&root, "main.lang", source);
    write(&root, "Proof/Spec.lean", lean);
    let mut buffers = BTreeMap::from([(entry.clone(), source.to_owned())]);
    let cold = editor::check(&entry, &buffers, &sdk);
    assert!(cold.law_exports.is_empty());
    assert!(!root.join(".some-build").exists());
    assert!(cold.law_inputs.contains(&provider));
    let index = cold
        .law_inputs
        .iter()
        .find(|p| p.extension().is_some_and(|e| e == "json"))
        .unwrap();
    accept(cli(&root, &["proof", "list", "main.lang"]));
    assert!(index.is_file());

    // Incomplete applications must still offer completion and navigation.
    buffers.insert(entry.clone(), format!("{source}\nprove spec::"));
    let warm = editor::check(&entry, &buffers, &sdk);
    let laws: Vec<_> = warm.law_exports.values().flatten().collect();
    assert_eq!(laws.len(), 1);
    assert_eq!(laws[0].name, "Ordered");
    assert_eq!(laws[0].full_name, "Operations.Ordered");
    assert_eq!(laws[0].params, ["T: type", "less: fn(&T, &T) -> bool"]);
    assert_eq!(warm.sources.span_text(laws[0].span), Some("Ordered"));

    buffers.insert(provider.clone(), format!("{lean}\n"));
    assert!(editor::check(&entry, &buffers, &sdk).law_exports.is_empty());
    buffers.remove(&provider);
    fs::write(&provider, format!("{lean}\n")).unwrap();
    assert!(editor::check(&entry, &buffers, &sdk).law_exports.is_empty());
    fs::write(&provider, lean).unwrap();
    fs::write(index, "broken editor index").unwrap();
    assert!(editor::check(&entry, &buffers, &sdk).law_exports.is_empty());
    accept(cli(&root, &["check", "main.lang"]));
    assert!(!editor::check(&entry, &buffers, &sdk).law_exports.is_empty());
}
