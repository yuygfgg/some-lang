//! End-to-end slice `split_at` regressions.
//!
//! The source pipeline exercises typing, lowering, analysis, and the concrete
//! interpreter together. Negative runtime cases compile without a capability
//! check so the concrete loan rules are observable independently of the
//! abstract rejection.

mod support;

use some_lang::analysis::limits::AnalysisLimits;
use some_lang::driver::{build_runtime_program, check_main, compile_mir_test_source, CompiledProgram};
use some_lang::ids::{AllocationId, BodyId, CellId};
use some_lang::runtime::{
    AbortReasonKind, ExecutionLimits, ExecutionOutcome, Machine, ObservedValue, ResourceErrorKind,
};
use some_lang::types::RefMode;

fn compile(name: &str, text: &str) -> CompiledProgram {
    compile_mir_test_source(name, text).unwrap_or_else(|diagnostics| {
        panic!("expected a compiled program, got {diagnostics:?}");
    })
}

fn check(name: &str, text: &str) -> CompiledProgram {
    let program = compile(name, text);
    let program = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a checked program, got {diagnostics:?}"))
        .program;
    program
}

fn main_body(program: &CompiledProgram) -> BodyId {
    let main = program
        .definitions
        .value("main")
        .expect("main declaration")
        .def_id;
    *program.body_of.get(&main).expect("main body")
}

fn run_unchecked(name: &str, text: &str) -> (ExecutionOutcome, Vec<ObservedValue>) {
    let program = compile(name, text);
    let runtime = build_runtime_program(&program);
    let body = main_body(&program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body);
    let observed = machine
        .storage()
        .iter_cells()
        .filter(|(cell, _)| machine.storage().is_live(*cell))
        .map(|(cell, _)| machine.storage().observe(cell))
        .filter(|value| !matches!(value, ObservedValue::Vacant))
        .collect();
    (outcome, observed)
}

fn run_checked(name: &str, text: &str) -> (ExecutionOutcome, Vec<ObservedValue>) {
    let program = check(name, text);
    let runtime = build_runtime_program(&program);
    let body = main_body(&program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(body);
    let observed = machine
        .storage()
        .iter_cells()
        .filter(|(cell, _)| machine.storage().is_live(*cell))
        .map(|(cell, _)| machine.storage().observe(cell))
        .filter(|value| !matches!(value, ObservedValue::Vacant))
        .collect();
    (outcome, observed)
}

fn returned_output(outcome: &ExecutionOutcome) -> Vec<u8> {
    match outcome {
        ExecutionOutcome::Returned { output, .. } => output.clone(),
        other => panic!("expected a normal return, got {other:?}"),
    }
}

fn aborted(outcome: &ExecutionOutcome) -> AbortReasonKind {
    match outcome {
        ExecutionOutcome::Aborted { reason, .. } => reason.kind,
        other => panic!("expected a source abort, got {other:?}"),
    }
}

fn violation(outcome: &ExecutionOutcome) -> ResourceErrorKind {
    match outcome {
        ExecutionOutcome::ResourceViolation { violation, .. } => violation.kind,
        other => panic!("expected a resource violation, got {other:?}"),
    }
}

#[derive(Debug, Clone)]
struct RefObs {
    target: CellId,
    allocation: AllocationId,
    mode: RefMode,
    length: Option<u64>,
    elements: Option<Vec<CellId>>,
}

fn references(values: &[ObservedValue]) -> Vec<RefObs> {
    values
        .iter()
        .filter_map(|value| match value {
            ObservedValue::Reference {
                target,
                allocation,
                mode,
                length,
                elements,
                ..
            } => Some(RefObs {
                target: *target,
                allocation: *allocation,
                mode: *mode,
                length: *length,
                elements: elements.clone(),
            }),
            _ => None,
        })
        .collect()
}

const SPLIT_USES: &str = "fn main() -> void {\n\
    let @a: [i64; 3] = [10, 20, 30];\n\
    let (head, tail) = split_at(&mut a[..], 1);\n\
    print_i64(len(&*head) as i64);\n\
    print_i64(len(&*tail) as i64);\n\
    print_i64((*head)[0]);\n\
    print_i64((*tail)[0]);\n\
    print_i64((*tail)[1]);\n\
    drop head;\n\
    print_i64(len(&*tail) as i64);\n\
    drop tail;\n\
}\n";

#[test]
fn split_at_prefix_and_suffix_have_exact_lengths_contents_and_independent_use() {
    let (outcome, _) = run_checked("slice_split_uses.lang", SPLIT_USES);
    assert_eq!(returned_output(&outcome), b"121020302");
}

#[test]
fn split_at_zero_and_len_keep_empty_half_metadata() {
    let source = "fn main() -> void {\n\
        let @a: [i64; 3] = [1, 2, 3];\n\
        let (empty, all) = split_at(&mut a[..], 0);\n\
        print_i64(len(&*empty) as i64);\n\
        print_i64(len(&*all) as i64);\n\
        drop empty;\n\
        let (all2, empty2) = split_at(move all, 3);\n\
        print_i64(len(&*all2) as i64);\n\
        print_i64(len(&*empty2) as i64);\n\
        abort();\n\
    }\n";
    let (outcome, observed) = run_unchecked("slice_split_edges.lang", source);
    assert_eq!(aborted(&outcome), AbortReasonKind::SourceAbort);
    let refs = references(&observed);
    let empty_refs: Vec<_> = refs
        .iter()
        .filter(|reference| reference.length == Some(0))
        .collect();
    assert!(!empty_refs.is_empty(), "expected empty half observations");
    for reference in &empty_refs {
        assert_eq!(reference.elements.as_deref(), Some(&[][..]));
        assert_eq!(reference.mode, RefMode::Exclusive);
    }
    let full_refs: Vec<_> = refs
        .iter()
        .filter(|reference| reference.length == Some(3))
        .collect();
    assert!(!full_refs.is_empty(), "expected full half observations");
    for reference in &full_refs {
        assert_eq!(reference.elements.as_ref().map(Vec::len), Some(3));
    }
    let empty = empty_refs.first().expect("empty half");
    let full = full_refs.first().expect("full half");
    assert_eq!(empty.allocation, full.allocation);
    assert_ne!(empty.target, full.target);
}

#[test]
fn dropping_one_half_then_the_other_restores_source_reborrow() {
    let source = "fn main() -> void {\n\
        let @a: [i64; 3] = [1, 2, 3];\n\
        let (head, tail) = split_at(&mut a[..], 1);\n\
        drop head;\n\
        print_i64(len(&*tail) as i64);\n\
        drop tail;\n\
        let again = &mut a[..];\n\
        print_i64(len(&*again) as i64);\n\
        drop again;\n\
    }\n";
    let (outcome, _) = run_checked("slice_split_reborrow.lang", source);
    assert_eq!(returned_output(&outcome), b"23");
}

#[test]
fn both_half_borrows_are_allowed_but_source_reborrow_and_move_are_rejected() {
    let disjoint = "fn main() -> void {\n\
        let @a: [i64; 3] = [1, 2, 3];\n\
        let (head, tail) = split_at(&mut a[..], 1);\n\
        let h = &mut *head;\n\
        let t = &mut *tail;\n\
        print_i64(len(&*h) as i64);\n\
        print_i64(len(&*t) as i64);\n\
        drop h;\n\
        drop t;\n\
        drop head;\n\
        drop tail;\n\
    }\n";
    let (outcome, _) = run_checked("slice_split_disjoint.lang", disjoint);
    assert_eq!(returned_output(&outcome), b"12");

    let reborrow = "fn main() -> void {\n\
        let @a: [i64; 3] = [1, 2, 3];\n\
        let (head, tail) = split_at(&mut a[..], 1);\n\
        let again = &mut a[..];\n\
        drop again;\n\
        drop head;\n\
        drop tail;\n\
    }\n";
    let program = compile("slice_split_reborrow_live.lang", reborrow);
    assert!(
        check_main(program, &AnalysisLimits::default()).is_err(),
        "a surviving half must block source reborrow"
    );
    let (outcome, _) = run_unchecked("slice_split_reborrow_live.lang", reborrow);
    assert!(matches!(
        violation(&outcome),
        ResourceErrorKind::ExclusiveConflict | ResourceErrorKind::SharedConflict
    ));

    let moved = "fn main() -> void {\n\
        let @a: [i64; 3] = [1, 2, 3];\n\
        let (head, tail) = split_at(&mut a[..], 1);\n\
        let @b = move a;\n\
        drop b;\n\
        drop head;\n\
        drop tail;\n\
    }\n";
    let program = compile("slice_split_move_live.lang", moved);
    assert!(
        check_main(program, &AnalysisLimits::default()).is_err(),
        "a surviving half must block moving the source"
    );
    let (outcome, _) = run_unchecked("slice_split_move_live.lang", moved);
    assert!(matches!(
        violation(&outcome),
        ResourceErrorKind::MoveBlockedByLoan | ResourceErrorKind::ExclusiveConflict
    ));

    let moved_array = "fn main() -> void {\n\
        let @a: Array<i64> = [1, 2, 3];\n\
        let (head, tail) = split_at(&mut a[..], 1);\n\
        let @b = move a;\n\
        drop b;\n\
        drop head;\n\
        drop tail;\n\
    }\n";
    let program = compile("slice_split_move_array_live.lang", moved_array);
    assert!(
        check_main(program, &AnalysisLimits::default()).is_err(),
        "a surviving half must block destruction of the moved array"
    );
    assert_eq!(
        violation(&run_unchecked("slice_split_move_array_live.lang", moved_array).0),
        ResourceErrorKind::ExternalSurvivor
    );

    for (boundary, surviving, released) in [
        (0, "head", "tail"),
        (3, "tail", "head"),
        (1, "tail", "head"),
    ] {
        let prefix = format!(
            "fn main() -> void {{
            let @a: Array<i64> = [1, 2, 3];
            let (head, tail) = split_at(&mut a[..], {boundary});
            drop {released};
            let @b = move a;"
        );
        let invalid = format!("{prefix} drop b; drop {surviving}; }}");
        assert!(check_main(
            compile("live_split_half.lang", &invalid),
            &AnalysisLimits::default()
        )
        .is_err());
        let valid =
            format!("{prefix} print_i64(len(&*{surviving}) as i64); drop {surviving}; drop b; }}");
        let expected: &[u8] = if boundary == 1 { b"2" } else { b"0" };
        assert_eq!(
            returned_output(&run_checked("released_split_half.lang", &valid).0),
            expected
        );
    }
}

#[test]
fn split_at_bounds_failure_is_deterministic() {
    let source = "fn main() -> void {\n\
        let @a: [i64; 3] = [1, 2, 3];\n\
        let (head, tail) = split_at(&mut a[..], 4);\n\
        drop head;\n\
        drop tail;\n\
    }\n";
    let program = compile("slice_split_bounds.lang", source);
    check_main(program, &AnalysisLimits::default())
        .expect("a possible bounds abort is an accepted program");
    let (first, _) = run_unchecked("slice_split_bounds.lang", source);
    let (second, _) = run_unchecked("slice_split_bounds.lang", source);
    assert_eq!(aborted(&first), AbortReasonKind::BoundsFailure);
    assert_eq!(aborted(&second), AbortReasonKind::BoundsFailure);
}

const SINGLE_BYTES: &str = "fn single_bytes(input: &mut [u8]) -> Array<&mut [u8]> {\n\
    let @remaining = move input;\n\
    let @parts = array::<&mut [u8]>();\n\
    while (len(&*remaining) != 0) {\n\
        let (head, tail) = split_at(move remaining, 1);\n\
        remaining = move tail;\n\
        push(&mut parts, move head);\n\
    }\n\
    move parts\n\
}\n\
fn main() -> void {\n\
    let @data: [u8; 3] = [7, 8, 9];\n\
    let @parts = single_bytes(&mut data[..]);\n\
    abort();\n\
}\n";

#[test]
fn single_bytes_checks_runs_and_reuses_fixed_split_roles() {
    let program = compile("single_bytes.lang", SINGLE_BYTES);
    let checked = check_main(program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("single_bytes must check: {diagnostics:?}"));
    assert!(
        checked.report.analysis.processed_items < 2_000,
        "single_bytes analysis must converge, processed {} items",
        checked.report.analysis.processed_items
    );

    let single_bytes = checked
        .program
        .definitions
        .value("single_bytes")
        .expect("single_bytes declaration")
        .def_id;
    let body = *checked
        .program
        .body_of
        .get(&single_bytes)
        .expect("single_bytes body");
    let prepared = checked
        .report
        .bodies_prepared
        .get(body)
        .expect("prepared single_bytes shape");
    let split_roles: Vec<_> = prepared.shape.split_at_roles_map().values().collect();
    assert_eq!(split_roles.len(), 1, "one fixed role set per call site");
    assert_ne!(split_roles[0].prefix_loan, split_roles[0].suffix_loan);

    let runtime = build_runtime_program(&checked.program);
    let main = main_body(&checked.program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    let outcome = machine.execute(main);
    assert_eq!(aborted(&outcome), AbortReasonKind::SourceAbort);

    let arrays: Vec<_> = machine
        .storage()
        .iter_cells()
        .filter(|(cell, _)| machine.storage().is_live(*cell))
        .map(|(cell, _)| machine.storage().observe(cell))
        .filter_map(|value| match value {
            ObservedValue::Array { elements, .. } => Some(elements),
            _ => None,
        })
        .collect();
    let parts = arrays
        .iter()
        .find(|elements| {
            elements
                .iter()
                .all(|element| matches!(element, ObservedValue::Reference { .. }))
                && !elements.is_empty()
        })
        .expect("single_bytes result array");
    assert_eq!(parts.len(), 3);
    let mut targets = Vec::new();
    for element in parts {
        let ObservedValue::Reference {
            target,
            mode,
            length,
            elements,
            ..
        } = element
        else {
            panic!("single_bytes element is not a reference: {element:?}");
        };
        assert_eq!(*mode, RefMode::Exclusive);
        assert_eq!(*length, Some(1));
        assert_eq!(elements.as_ref().map(Vec::len), Some(1));
        targets.push(*target);
    }
    targets.sort();
    targets.dedup();
    assert_eq!(targets.len(), 3, "each byte view targets its own cell");
}
