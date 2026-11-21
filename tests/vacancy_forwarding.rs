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

use some_lang::analysis::AnalysisLimits;
use some_lang::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use some_lang::driver::{check_main, compile_mir_test_source, CompiledProgram};

fn compile(name: &str, source: &str) -> CompiledProgram {
    compile_mir_test_source(name, source).unwrap_or_else(|diagnostics| {
        panic!("expected `{name}` to compile, got {diagnostics:?}");
    })
}

fn accepted(name: &str, source: &str) {
    let program = compile(name, source);
    if let Err(diagnostics) = check_main(program, &AnalysisLimits::default()) {
        panic!("expected `{name}` to be accepted, got {diagnostics:?}");
    }
}

fn rejected(name: &str, source: &str) -> Vec<Diagnostic> {
    let program = compile(name, source);
    let diagnostics = check_main(program, &AnalysisLimits::default())
        .expect_err(&format!("expected `{name}` to be rejected"));
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.code,
            DiagnosticCode::Capability(CapabilityCode::MissingPermission)
        )),
        "expected `{name}` to fail with a capability rejection, got {diagnostics:?}"
    );
    diagnostics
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
        .filter(|diagnostic| diagnostic.primary.start >= start && diagnostic.primary.end <= end)
        .map(|diagnostic| diagnostic.message.as_str())
        .find(|label| {
            label.contains("ordinary exclusive-reference parameter") && label.contains("vacant")
        })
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
