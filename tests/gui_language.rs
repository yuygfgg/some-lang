//! Compile the public view package without a window or native backend.

use std::path::Path;

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode, TypeCode};
use some_lang::driver::{check_main, compile_project};
use some_lang::source::SourceMap;

fn check(entry: &str, sources: &mut SourceMap) -> Result<(), Vec<Diagnostic>> {
    let manifest =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/gui_rejections/some.toml");
    let program = compile_project(sources, &manifest, Some(entry), None)?;
    check_main(program, &AnalysisLimits::default()).map(drop)
}

// Group independent errors by compiler pass. Selector resolution can stop
// the compiler before it checks argument types in the same module.
fn type_errors(entry: &str, sites: &[&str]) {
    let mut sources = SourceMap::new();
    let errors = check(entry, &mut sources).unwrap_err();
    assert_eq!(errors.len(), sites.len(), "{entry}: {errors:#?}");
    for site in sites {
        assert!(
            errors.iter().any(|error| {
                error.code == DiagnosticCode::Type(TypeCode::Mismatch)
                    && sources
                        .span_text(error.primary)
                        .is_some_and(|text| text.starts_with(site))
            }),
            "{entry}: missing T001 at {site:?}: {errors:#?}"
        );
    }
}

#[test]
fn selectors_require_the_right_builder_and_children_require_finished_views() {
    type_errors(
        "builders",
        &["on_press", "style", "row(", "paint().width(", "custom("],
    );
}

#[test]
fn state_determines_widget_props_and_event_types() {
    type_errors(
        "widget_types",
        &[r#"custom("Meter", Meter { value: 0 }, ["#],
    );
    type_errors("wrong_event", &["|n: i64|"]);
}

#[test]
fn message_style_theme_and_job_types_must_match() {
    type_errors(
        "signatures",
        &["Other::Back", "primary", "paint()", "convert"],
    );
}

fn capture_error(entry: &str, expected: CapabilityCode, capture: &str) {
    let mut sources = SourceMap::new();
    let errors = check(entry, &mut sources).unwrap_err();
    let [error] = errors.as_slice() else {
        panic!("{entry}: {errors:#?}")
    };
    assert_eq!(
        error.code,
        DiagnosticCode::Capability(expected),
        "{entry}: {error:#?}"
    );
    // A nested callback may run inside the library. Its related span must
    // identify the capture in application code.
    assert!(
        error
            .related
            .iter()
            .any(|span| sources.span_text(span.span) == Some(capture)),
        "{entry}: {error:#?}"
    );
}

#[test]
fn views_and_jobs_cannot_outlive_borrowed_locals() {
    for entry in [
        "escape_input",
        "escape_job",
        "escape_props",
        "escape_listener",
    ] {
        capture_error(entry, CapabilityCode::SurvivingDependency, "&local");
    }
}

#[test]
fn repeated_events_cannot_consume_the_same_capture() {
    for entry in ["repeat_input", "repeat_widget"] {
        capture_error(entry, CapabilityCode::ConsumedCapture, "move data");
    }
}

#[test]
fn a_button_and_a_job_can_consume_owned_data_while_a_field_reuses_its_capture() {
    check("owned", &mut SourceMap::new()).unwrap();
}
