//! Vacancy parameter precision at call boundaries.
//!
//! Ordinary exclusive references keep their `Full` restoration contract on
//! every returning partition, including `Err`. Only an explicit `vacant &mut`
//! parameter lets the error edge leave its target vacant, and only when the
//! caller opted in with a `vacant` argument marker.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejected, checked as accepted};
use some_lang::diagnostic::DiagnosticCode;
use some_lang::driver::compile_source;

const UPDATE_VACANT: &str = r#"
enum E { Bad }

struct State { data: i64; }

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

const TRY_UPDATE: &str = r#"
enum E { Bad }

struct Plan { bias: i64; }
struct Settings { a: Plan; b: Plan; }

fn try_update<T, E>(
    target: &mut T,
    @transform: fn(T) -> Result<T, (T, E)>,
) -> Result<void, E> {
    let old = move *target;
    match (transform(move old)) {
        Result::Ok(next) => {
            *target = move next;
            Result::Ok(())
        },
        Result::Err((restored, error)) => {
            *target = move restored;
            Result::Err(move error)
        },
    }
}

fn set_bias(plan: &mut Plan, bias: i64) -> Result<void, E> {
    try_update(
        &mut *plan,
        |old: Plan| with (bias = bias) {
            if (bias < 0) {
                Result::Err((move old, E::Bad))
            } else {
                let @next = move old;
                next.bias = bias;
                Result::Ok(move next)
            }
        },
    )?;
    Result::Ok(())
}

fn configure(settings: &mut Settings, a: i64, b: i64) -> Result<void, E> {
    set_bias(&mut (*settings).a, a)?;
    set_bias(&mut (*settings).b, b)?;
    Result::Ok(())
}
"#;

#[test]
fn vacant_parameter_accepts_an_explicit_marker_and_restores_on_error() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn apply(state: &mut State, flag: i64) -> Result<void, E> {{\n\
             match (update_vacant(vacant &mut (*state).data, |old: i64| with (flag = flag) {{\n\
                 if (flag < 0) {{\n\
                     Result::Err(E::Bad)\n\
                 }} else {{\n\
                     Result::Ok(old + flag)\n\
                 }}\n\
             }})) {{\n\
                 Result::Ok(()) => Result::Ok(()),\n\
                 Result::Err(error) => {{\n\
                     (*state).data = 0;\n\
                     Result::Err(move error)\n\
                 }},\n\
             }}\n\
         }}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 1 }};\n\
             match (apply(&mut state, 2)) {{\n\
                 Result::Ok(()) => {{ }},\n\
                 Result::Err(E::Bad) => {{ abort(); }},\n\
             }}\n\
             match (apply(&mut state, -1)) {{\n\
                 Result::Ok(()) => {{ abort(); }},\n\
                 Result::Err(E::Bad) => {{ }},\n\
             }}\n\
             expect(state.data == 0);\n\
             let moved = move state;\n\
             drop moved;\n\
         }}\n\
         fn expect(condition: bool) -> void {{ if (!condition) {{ abort(); }} }}\n"
    );
    accepted("vacancy_restore.lang", &source);
}

#[test]
fn vacant_parameter_ok_requires_full_and_err_may_be_vacant() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 1 }};\n\
             match (update_vacant(vacant &mut state.data, |old: i64| {{\n\
                 if (old < 0) {{\n\
                     Result::Err(E::Bad)\n\
                 }} else {{\n\
                     Result::Ok(old + 1)\n\
                 }}\n\
             }})) {{\n\
                 Result::Ok(()) => {{ }},\n\
                 Result::Err(E::Bad) => {{\n\
                     state = State {{ data: 7 }};\n\
                 }},\n\
             }}\n\
             match (update_vacant(vacant &mut state.data, |old: i64| {{\n\
                 if (old == 0) {{\n\
                     Result::Err(E::Bad)\n\
                 }} else {{\n\
                     Result::Ok(old * 2)\n\
                 }}\n\
             }})) {{\n\
                 Result::Ok(()) => {{ }},\n\
                 Result::Err(E::Bad) => {{ state = State {{ data: 9 }}; }},\n\
             }}\n\
             let moved = move state;\n\
             drop moved;\n\
         }}\n"
    );
    accepted("vacancy_ok_err.lang", &source);
}

#[test]
fn ordinary_try_update_and_configure_keep_full_after_error() {
    let source = format!(
        "{TRY_UPDATE}\n\
         fn main() -> void {{\n\
             let @settings = Settings {{ a: Plan {{ bias: 0 }}, b: Plan {{ bias: 0 }} }};\n\
             match (configure(&mut settings, 10, -1)) {{\n\
                 Result::Ok(()) => {{ abort(); }},\n\
                 Result::Err(E::Bad) => {{\n\
                     expect(settings.a.bias == 10);\n\
                     expect(settings.b.bias == 0);\n\
                 }},\n\
             }}\n\
             match (configure(&mut settings, 10, 20)) {{\n\
                 Result::Ok(()) => {{ expect(settings.b.bias == 20); }},\n\
                 Result::Err(E::Bad) => {{ abort(); }},\n\
             }}\n\
             let moved = move settings;\n\
             drop moved;\n\
         }}\n\
         fn expect(condition: bool) -> void {{ if (!condition) {{ abort(); }} }}\n"
    );
    accepted("vacancy_configure_full.lang", &source);
}

#[test]
fn ordinary_reference_leaving_vacancy_on_error_is_rejected() {
    let source = r#"
enum E { Bad }

fn bad_update<T, E>(
    target: &mut T,
    @transform: fn(T) -> Result<T, E>,
) -> Result<void, E> {
    let old = move *target;
    match (transform(move old)) {
        Result::Ok(next) => {
            *target = move next;
            Result::Ok(())
        },
        Result::Err(error) => Result::Err(move error),
    }
}

fn main() -> void {
    let @value: i64 = 1;
    match (bad_update(&mut value, |old: i64| {
        if (old < 0) {
            Result::Err(E::Bad)
        } else {
            Result::Ok(old)
        }
    })) {
        Result::Ok(()) => { abort(); },
        Result::Err(E::Bad) => { },
    }
}
"#;
    rejected("vacancy_ordinary_vacancy.lang", source);
}

#[test]
fn forwarding_vacancy_through_an_ordinary_reference_is_rejected() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn forward(state: &mut State) -> Result<void, E> {{\n\
             update_vacant(vacant &mut (*state).data, |old: i64| {{\n\
                 if (old < 0) {{ Result::Err(E::Bad) }} else {{ Result::Ok(old + 1) }}\n\
             }})?;\n\
             Result::Ok(())\n\
         }}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 1 }};\n\
             match (forward(&mut state)) {{\n\
                 Result::Ok(()) => {{ }},\n\
                 Result::Err(E::Bad) => {{ }},\n\
             }}\n\
             let moved = move state;\n\
             drop moved;\n\
         }}\n"
    );
    rejected("vacancy_forward_ordinary.lang", &source);
}

#[test]
fn ignoring_a_vacancy_permitting_call_loses_initialization() {
    let source = format!(
        "{UPDATE_VACANT}\n\
         fn main() -> void {{\n\
             let @state = State {{ data: 1 }};\n\
             let result = update_vacant(vacant &mut state.data, |old: i64| {{\n\
                 if (old < 0) {{ Result::Err(E::Bad) }} else {{ Result::Ok(old + 1) }}\n\
             }});\n\
             drop result;\n\
             let moved = move state;\n\
             drop moved;\n\
         }}\n"
    );
    rejected("vacancy_ignored_result.lang", &source);
}

#[test]
fn vacancy_marker_requires_a_vacancy_permitting_parameter() {
    let source = format!(
        "{TRY_UPDATE}\n\
         fn main() -> void {{\n\
             let @plan = Plan {{ bias: 0 }};\n\
             match (try_update(vacant &mut plan, |old: Plan| {{\n\
                 Result::Err((move old, E::Bad))\n\
             }})) {{\n\
                 Result::Ok(()) => {{ }},\n\
                 Result::Err(E::Bad) => {{ }},\n\
             }}\n\
         }}\n"
    );
    let diagnostics = compile_source("vacancy_marker_unpermitted.lang", &source)
        .expect_err("the vacant marker needs a vacancy-permitting parameter");
    assert!(
        diagnostics.iter().any(|diagnostic| {
            matches!(diagnostic.code, DiagnosticCode::Type(_))
                && diagnostic.message.contains("requires a vacant parameter")
        }),
        "expected the unused vacancy marker to be rejected, got {diagnostics:?}"
    );
}

#[test]
fn restoring_an_enum_must_also_restore_its_exclusive_referent() {
    let source = r#"
        enum Ref { First(&mut i64), Second(&mut i64) }
        fn bump(p: &mut Ref) -> void {
            match (move *p) {
                Ref::First(v) => { *v += 1; *p = Ref::First(move v); },
                Ref::Second(v) => {
                    let old = move *v;
                    *v = old + 1;
                    *p = Ref::Second(move v);
                },
            }
        }
        fn main() -> void {
            let @a = 1;
            let @b = 2;
            let items = [Ref::First(&mut a), Ref::Second(&mut b)];
            for (item in move items) {
                let @r = move item;
                bump(&mut r);
            }
        }
    "#;
    accepted("restored_referent.lang", source);
    let invalid = source.replace("*v = old + 1;", "");
    let errors = rejected("unrestored_referent.lang", &invalid);
    assert_eq!(errors[0].code.code(), "C010");
}

#[test]
fn returning_a_replaced_field_restores_the_borrowed_record() {
    let source = r#"
        struct State { pending: bool; closed: bool; }
        struct Cursor { state: State; }
        fn advance(s: &mut State) -> Result<bool, bool> {
            let pending = move (*s).pending;
            (*s).pending = false;
            Result::Ok(pending)
        }
        fn main() -> void {
            let @c = Cursor { state: State { pending: true, closed: false } };
            let _ = advance(&mut c.state);
        }
    "#;
    for exit in ["Ok", "Err"] {
        let code = source.replace("Result::Ok", &format!("Result::{exit}"));
        accepted("restored_field.lang", &code);
        for replacement in ["", "(*s).closed = false;"] {
            let invalid = code.replace("(*s).pending = false;", replacement);
            let errors = rejected("unrestored_field.lang", &invalid);
            assert_eq!(errors[0].code.code(), "C010");
        }
    }
}
