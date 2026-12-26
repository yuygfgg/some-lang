//! Vacancy forwarding through ordinary references.
//!
//! An inner call may be given `vacant &mut` through a field of an ordinary
//! exclusive reference. The inner `Err` edge can leave that component vacant,
//! but the enclosing ordinary target (or another independently existing
//! ordinary obligation) still requires `Full` on every return. Explicit repair
//! is accepted; returning through `?` without repair is rejected at the
//! forwarding site. Fresh marked borrows of caller-owned locals keep their
//! explicit opt-in, but ignoring the result loses the initialization
//! guarantee.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejected, checked as accepted};
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};

const PARTIAL_UPDATE: &str = r#"
struct Pair { data: Box<i64>; tag: i64; }

fn update(vacant p: &mut Pair) -> Result<void, i64> {
    let old = move (*p).data;
    if ((*p).tag < 0) { return Result::Err(1); }
    (*p).data = move old;
    Result::Ok(())
}
"#;

#[test]
fn error_exit_invalidates_the_moved_field_and_the_whole_record() {
    use CapabilityCode::{PartialInitialization, UninitializedValue};
    for (access, expected) in [
        ("out::write_i64(*p.data);", PartialInitialization),
        ("let taken = move p.data;", UninitializedValue),
        ("let all = move p;", PartialInitialization),
    ] {
        let source = format!(
            r#"import /fmt/raw as out;
{PARTIAL_UPDATE}
fn main() -> void {{
    let @p = Pair {{ data: boxed(23), tag: -1 }};
    match (update(vacant &mut p)) {{
        Result::Ok(()) => {{}},
        Result::Err(_) => {{ {access} }},
    }}
}}"#
        );
        let diagnostics = rejected("partial_error.lang", &source);
        let start = source.find(access).unwrap() as u32;
        let span = start..start + access.len() as u32;
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code == DiagnosticCode::Capability(expected)
                    && span.contains(&d.primary.start)),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn error_exit_keeps_siblings_and_allows_field_repair() {
    let source = format!(
        r#"import /fmt/raw as out;
{PARTIAL_UPDATE}
fn exercise(tag: i64) -> void {{
    let @p = Pair {{ data: boxed(23), tag: tag }};
    match (update(vacant &mut p)) {{
        Result::Ok(()) => {{ if (*p.data != 23) {{ abort(); }} }},
        Result::Err(_) => {{ p.data = boxed(p.tag); }},
    }}
    let all = move p;
    out::write_i64(*all.data);
    out::write_bytes("\n");
}}
fn main() -> void {{ exercise(1); exercise(-1); }}
"#
    );
    assert_eq!(program::run("partial_repair.lang", &source), b"23\n-1\n");
}

#[test]
fn ignoring_a_partial_update_does_not_restore_the_enclosing_tuple() {
    let source = format!(
        r#"{PARTIAL_UPDATE}
fn main() -> void {{
    let @outer = (Pair {{ data: boxed(23), tag: -1 }}, 9);
    let _ = update(vacant &mut outer.0);
    let taken = move outer;
}}"#
    );
    let diagnostics = rejected("partial_ignored.lang", &source);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.primary.start == source.find("move outer").unwrap() as u32),
        "{diagnostics:?}"
    );
}

#[test]
fn ok_requires_restoring_every_field_of_a_nested_target() {
    let source = r#"
struct Pair { data: Box<i64>; tag: i64; }
fn take(vacant p: &mut Pair) -> Result<void, i64> {
    let old = move (*p).data;
    Result::Ok(())
}
fn main() -> void {
    let @outer = (Pair { data: boxed(23), tag: 1 }, 9);
    let _ = take(vacant &mut outer.0);
}"#;
    let diagnostics = rejected("partial_ok.lang", source);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::VacancyViolation)),
        "{diagnostics:?}"
    );
}

fn forwarding_violation<'a>(
    diagnostics: &'a [Diagnostic],
    source: &str,
    function: &str,
) -> &'a str {
    let start = source
        .find(function)
        .unwrap_or_else(|| panic!("missing function marker `{function}`")) as u32;
    let end = source[start as usize..]
        .find("fn main(")
        .map(|offset| start + offset as u32)
        .unwrap_or(source.len() as u32);
    let label = diagnostics
        .iter()
        .find(|diagnostic| {
            diagnostic.code == DiagnosticCode::Capability(CapabilityCode::VacancyViolation)
                && diagnostic.primary.start >= start
                && diagnostic.primary.end <= end
        })
        .map(|diagnostic| diagnostic.message.as_str())
        .unwrap_or_else(|| {
            panic!("expected a vacancy diagnosis inside `{function}`, got {diagnostics:?}")
        });
    label
}

const UPDATE_VACANT: &str = r#"
enum E { Bad }

struct State { data: i64; other: i64; }

fn update_vacant<T, E>(
    vacant slot: &mut T,
    @transform: fn(T) -> Result<T, E>,
) -> Result<void, E> {
    let old = move *slot;
    match (transform(move old)) {
        Result::Ok(value) => {
            *slot = move value;
            Result::Ok(())
        },
        Result::Err(error) => Result::Err(move error),
    }
}
"#;

#[test]
fn explicit_repair_forward_through_ordinary_mut_parameter_is_accepted() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn forward(target: &mut State) -> Result<void, E> {{\n\
             match (update_vacant(vacant &mut *target, |old: State| {{\n\
                 if (old.data < 0) {{\n\
                     Result::Err(E::Bad)\n\
                 }} else {{\n\
                     let @next = move old;\n\
                     next.data = next.data + 1;\n\
                     Result::Ok(move next)\n\
                 }}\n\
             }})) {{\n\
                 Result::Ok(()) => Result::Ok(()),\n\
                 Result::Err(error) => {{\n\
                     *target = State {{ data: 0, other: 3 }};\n\
                     Result::Err(move error)\n\
                 }},\n\
             }}\n\
         }}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 1, other: 2 }};\n\
             match (forward(&mut state)) {{\n\
                 Result::Ok(()) => {{ expect(state.data == 2); }},\n\
                 Result::Err(E::Bad) => {{ abort(); }},\n\
             }}\n\
             match (forward(&mut state)) {{\n\
                 Result::Ok(()) => {{ abort(); }},\n\
                 Result::Err(E::Bad) => {{ expect(state.data == 0); }},\n\
             }}\n\
             let moved = move state;\n\
             drop moved;\n\
         }}\n\
         fn expect(condition: bool) -> void {{ if (!condition) {{ abort(); }} }}\n"
    );
    accepted("vacancy_forward_param_repair.lang", &source);
}

#[test]
fn explicit_repair_field_forward_through_ordinary_self_is_accepted() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn forward(self: &mut State, sibling: &mut i64) -> Result<void, E> {{\n\
             match (update_vacant(vacant &mut (*self).data, |old: i64| {{\n\
                 if (old < 0) {{ Result::Err(E::Bad) }} else {{ Result::Ok(old + 1) }}\n\
             }})) {{\n\
                 Result::Ok(()) => {{\n\
                     *sibling = *sibling + 1;\n\
                     Result::Ok(())\n\
                 }},\n\
                 Result::Err(error) => {{\n\
                     (*self).data = 7;\n\
                     *sibling = *sibling + 1;\n\
                     Result::Err(move error)\n\
                 }},\n\
             }}\n\
         }}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 1, other: 7 }};\n\
             let @sibling = 10;\n\
             match (forward(&mut state, &mut sibling)) {{\n\
                 Result::Ok(()) => {{ abort(); }},\n\
                 Result::Err(E::Bad) => {{\n\
                     expect(state.data == 7);\n\
                     expect(state.other == 7);\n\
                     expect(sibling == 11);\n\
                 }},\n\
             }}\n\
             let moved_state = move state;\n\
             let moved_sibling = move sibling;\n\
             drop moved_state;\n\
             drop moved_sibling;\n\
         }}\n\
         fn expect(condition: bool) -> void {{ if (!condition) {{ abort(); }} }}\n"
    );
    accepted("vacancy_forward_self_repair.lang", &source);
}

#[test]
fn try_forward_through_ordinary_mut_parameter_is_rejected_at_the_forwarding_site() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn forward(target: &mut State) -> Result<void, E> {{\n\
             update_vacant(vacant &mut *target, |old: State| {{\n\
                 if (old.data < 0) {{\n\
                     Result::Err(E::Bad)\n\
                 }} else {{\n\
                     let @next = move old;\n\
                     next.data = next.data + 1;\n\
                     Result::Ok(move next)\n\
                 }}\n\
             }})?;\n\
             Result::Ok(())\n\
         }}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 1, other: 2 }};\n\
             match (forward(&mut state)) {{\n\
                 Result::Ok(()) => {{ }},\n\
                 Result::Err(E::Bad) => {{ }},\n\
             }}\n\
             let moved = move state;\n\
             drop moved;\n\
         }}\n"
    );
    let diagnostics = rejected("vacancy_forward_param_try.lang", &source);
    let label = forwarding_violation(&diagnostics, &source, "fn forward(");
    assert!(
        label.contains("borrowed target vacant") && label.contains("restore"),
        "expected a clear restoration reason, got `{label}`"
    );
}

#[test]
fn try_field_forward_through_ordinary_self_is_rejected_at_the_forwarding_site() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn forward(self: &mut State) -> Result<void, E> {{\n\
             update_vacant(vacant &mut (*self).data, |old: i64| {{\n\
                 if (old < 0) {{ Result::Err(E::Bad) }} else {{ Result::Ok(old + 1) }}\n\
             }})?;\n\
             Result::Ok(())\n\
         }}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 1, other: 2 }};\n\
             match (forward(&mut state)) {{\n\
                 Result::Ok(()) => {{ }},\n\
                 Result::Err(E::Bad) => {{ }},\n\
             }}\n\
             let moved = move state;\n\
             drop moved;\n\
         }}\n"
    );
    let diagnostics = rejected("vacancy_forward_self_try.lang", &source);
    let label = forwarding_violation(&diagnostics, &source, "fn forward(");
    assert!(
        label.contains("borrowed target vacant") && label.contains("restore"),
        "expected a clear restoration reason, got `{label}`"
    );
}

#[test]
fn ignoring_a_vacancy_result_then_reading_the_target_is_rejected() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 1, other: 2 }};\n\
             let result = update_vacant(vacant &mut state.data, |old: i64| {{\n\
                 if (old < 0) {{ Result::Err(E::Bad) }} else {{ Result::Ok(old + 1) }}\n\
             }});\n\
             let observed = state.data;\n\
             drop result;\n\
             let moved = move state;\n\
             drop moved;\n\
             expect(observed == 1);\n\
         }}\n\
         fn expect(condition: bool) -> void {{ if (!condition) {{ abort(); }} }}\n"
    );
    rejected("vacancy_forward_ignored_read.lang", &source);
}

#[test]
fn fresh_marked_local_borrow_with_explicit_handling_is_accepted() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn repair_local() -> Result<void, E> {{\n\
             let @state = State {{ data: 1, other: 4 }};\n\
             match (update_vacant(vacant &mut state.data, |old: i64| {{\n\
                 if (old < 0) {{ Result::Err(E::Bad) }} else {{ Result::Ok(old + 2) }}\n\
             }})) {{\n\
                 Result::Ok(()) => Result::Ok(()),\n\
                 Result::Err(error) => {{\n\
                     state.data = 0;\n\
                     Result::Err(move error)\n\
                 }},\n\
             }}\n\
         }}\n\
         fn main() -> void {{\n\
             match (repair_local()) {{\n\
                 Result::Ok(()) => {{ }},\n\
                 Result::Err(E::Bad) => {{ abort(); }},\n\
             }}\n\
         }}\n"
    );
    accepted("vacancy_forward_fresh_local.lang", &source);
}

#[test]
fn a_sibling_field_stays_full_while_the_forwarded_field_is_vacant() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 1, other: 7 }};\n\
             {{\n\
                 let self_ref = &mut state;\n\
                 match (update_vacant(vacant &mut (*self_ref).data, |old: i64| {{\n\
                     if (old < 0) {{ Result::Err(E::Bad) }} else {{ Result::Ok(old + 1) }}\n\
                 }})) {{\n\
                     Result::Ok(()) => {{ }},\n\
                     Result::Err(E::Bad) => {{\n\
                         let sibling = move (*self_ref).other;\n\
                         expect(sibling == 7);\n\
                         (*self_ref).other = sibling;\n\
                         (*self_ref).data = sibling;\n\
                     }},\n\
                 }}\n\
             }}\n\
             let moved = move state;\n\
             drop moved;\n\
         }}\n\
         fn expect(condition: bool) -> void {{ if (!condition) {{ abort(); }} }}\n"
    );
    accepted("vacancy_forward_sibling.lang", &source);
}

#[test]
fn generic_transform_forward_with_explicit_repair_is_accepted() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn forward_generic<T>(\n\
             target: &mut T,\n\
             @replacement: T,\n\
             @fail: bool,\n\
         ) -> Result<void, E> {{\n\
             match (update_vacant(vacant &mut *target, |old: T| with (fail = fail) {{\n\
                 if (fail) {{\n\
                     Result::Err(E::Bad)\n\
                 }} else {{\n\
                     Result::Ok(move old)\n\
                 }}\n\
             }})) {{\n\
                 Result::Ok(()) => Result::Ok(()),\n\
                 Result::Err(error) => {{\n\
                     *target = move replacement;\n\
                     Result::Err(move error)\n\
                 }},\n\
             }}\n\
         }}\n\
         fn main() -> void {{\n\
             let @value = 5;\n\
             match (forward_generic(&mut value, 9, false)) {{\n\
                 Result::Ok(()) => {{ expect(value == 5); }},\n\
                 Result::Err(E::Bad) => {{ abort(); }},\n\
             }}\n\
             match (forward_generic(&mut value, 9, true)) {{\n\
                 Result::Ok(()) => {{ abort(); }},\n\
                 Result::Err(E::Bad) => {{ expect(value == 9); }},\n\
             }}\n\
             let moved = move value;\n\
             drop moved;\n\
         }}\n\
         fn expect(condition: bool) -> void {{ if (!condition) {{ abort(); }} }}\n"
    );
    accepted("vacancy_forward_generic.lang", &source);
}

#[test]
fn callable_transform_forward_with_explicit_repair_is_accepted() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn forward_callable(\n\
             self: &mut State,\n\
             @transform: fn(i64) -> Result<i64, E>,\n\
         ) -> Result<void, E> {{\n\
             match (update_vacant(vacant &mut (*self).data, move transform)) {{\n\
                 Result::Ok(()) => Result::Ok(()),\n\
                 Result::Err(error) => {{\n\
                     (*self).data = 6;\n\
                     Result::Err(move error)\n\
                 }},\n\
             }}\n\
         }}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 2, other: 6 }};\n\
             match (forward_callable(&mut state, |old: i64| {{\n\
                 if (old < 0) {{ Result::Err(E::Bad) }} else {{ Result::Ok(old + 1) }}\n\
             }})) {{\n\
                 Result::Ok(()) => {{ abort(); }},\n\
                 Result::Err(E::Bad) => {{ expect(state.data == 6); }},\n\
             }}\n\
             let moved = move state;\n\
             drop moved;\n\
         }}\n\
         fn expect(condition: bool) -> void {{ if (!condition) {{ abort(); }} }}\n"
    );
    accepted("vacancy_forward_callable.lang", &source);
}

#[test]
fn repairing_an_inner_record_does_not_require_its_outer_sibling() {
    let source = r#"
struct Inner { item: Box<i64>; }
struct Pair { inner: Inner; other: Box<i64>; }
fn main() -> void {
    let @p = Pair { inner: Inner { item: boxed(1) }, other: boxed(2) };
    let replacement = move p.other;
    let original = move p.inner.item;
    p.inner.item = move replacement;
    let taken = move p.inner;
    if (*taken.item != 2 || *original != 1) { abort(); }
}
"#;
    assert_eq!(program::run("inner_repair.lang", source), b"");
    rejected(
        "outer_vacancy.lang",
        &source.replace(
            "let taken = move p.inner;",
            "let all = move p; let taken = move all.inner;",
        ),
    );
    rejected(
        "missing_repair.lang",
        &source.replace("p.inner.item = move replacement;", ""),
    );
}
