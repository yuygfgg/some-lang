//! Direct function entry without a synthetic caller or an executable root.

#[path = "support/program.rs"]
pub mod program;

use some_lang::driver::build_runtime_program;
use some_lang::ids::{BodyId, CellId};
use some_lang::runtime::{
    AbortReasonKind, EntryValue, ExecutionLimit, ExecutionLimits, ExecutionOutcome, FloatValue,
    IntegerValue, Machine, ObservedValue, ResourceErrorKind, RuntimeErrorKind, RuntimeProgram,
    RuntimeValue,
};
use some_lang::types::{IntType, RefMode};

fn entry(source: &str) -> (RuntimeProgram, BodyId) {
    let program = program::compile("entry.lang", source);
    let id = program::body_id(&program, "test");
    (build_runtime_program(&program), id)
}

fn int(ty: IntType, value: i64) -> EntryValue {
    EntryValue::Integer(IntegerValue::from_i128(ty, value.into()))
}

fn number(ty: IntType, bits: u64) -> ObservedValue {
    ObservedValue::Integer { ty, bits }
}

fn reference<'m>(m: &'m Machine<'_>, index: usize) -> &'m some_lang::runtime::ReferenceValue {
    let cell = m.activations()[0].locals[index];
    let RuntimeValue::Reference(r) = m.storage().value(cell).unwrap() else {
        panic!("parameter {index} is not a reference")
    };
    let loan = m.loans().get(r.loans[0]).unwrap();
    assert_eq!(r.loans.len(), 1);
    assert_eq!(loan.mode, r.mode);
    assert!(loan.holders.contains(&r.holder));
    assert!(loan.parents.is_empty());
    r
}

#[test]
fn entry_parameters_precede_the_prologue_and_reset_between_runs() {
    let (program, entry) = entry(
        "
        fn test(x: i64, keep: bool, token: void) -> i64 {
            if (keep) { x } else { 0 }
        }",
    );
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    for (keep, answer) in [(true, u64::MAX), (false, 0)] {
        let mut steps = 0;
        let inputs = [
            int(IntType::I64, -1),
            EntryValue::Bool(keep),
            EntryValue::Unit,
        ];
        let result = machine.execute_with_inputs(entry, &inputs, |m| {
            assert_eq!(m.instruction_count(), steps);
            if steps == 0 {
                assert_eq!(m.activations().len(), 1);
                let frame = &m.activations()[0];
                assert_eq!(frame.body, entry);
                assert_eq!(frame.point.operation, 0);
                assert!(frame.return_to.is_none());
                assert_eq!(
                    frame.locals.len(),
                    program.body(entry).unwrap().locals.len()
                );
                let values = frame.locals[..3]
                    .iter()
                    .map(|&cell| m.storage().observe(cell));
                assert!(values.eq([
                    number(IntType::I64, u64::MAX),
                    ObservedValue::Bool(keep),
                    ObservedValue::Unit
                ]));
            }
            steps += 1;
        });
        assert_eq!(program::returned(result), number(IntType::I64, answer));
        assert_eq!(steps, machine.instruction_count());
    }
}

#[test]
fn exclusive_arguments_are_distinct_roots_and_survive_a_nested_call() {
    let (program, entry) = entry(
        "
        fn exchange(x: &mut i64, y: &mut i64) -> void {
            let old = move *x; *x = *y; *y = old;
        }
        fn test(x: &mut i64, y: &mut i64, z: &i64) -> i64 {
            exchange(move x, move y);
            *z
        }",
    );
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let mut targets = Vec::new();
    let mut suspended = false;
    let inputs = [
        int(IntType::I64, 4),
        int(IntType::I64, 7),
        int(IntType::I64, 9),
    ];
    let result = machine.execute_with_inputs(entry, &inputs, |m| {
        if m.instruction_count() == 0 {
            for (i, mode) in [RefMode::Exclusive, RefMode::Exclusive, RefMode::Shared]
                .into_iter()
                .enumerate()
            {
                let r = reference(m, i);
                assert_eq!(r.mode, mode);
                assert!(!m.activations()[0].locals.contains(&r.target.cell));
                assert!(!targets.contains(&r.target.cell));
                targets.push(r.target.cell);
            }
        }
        if m.activations().len() == 2 {
            assert_eq!(m.activations()[0].body, entry);
            suspended = true;
        }
    });
    assert_eq!(program::returned(result), number(IntType::I64, 9));
    assert!(suspended);
    for (cell, expected) in targets.into_iter().zip([7, 4, 9]) {
        assert_eq!(
            machine.storage().observe(cell),
            number(IntType::I64, expected)
        );
    }
    assert!(machine.loans().is_empty());
}

#[test]
fn shared_and_exclusive_slices_keep_their_actual_elements_and_empty_owner() {
    let (program, entry) = entry(
        "
        fn test(source: &[u8], dest: &mut [u8]) -> usize {
            if (len(source) != 0) { dest[1] = source[0]; }
            len(&*dest)
        }",
    );
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    for bytes in [vec![], vec![int(IntType::U8, 255)]] {
        let mut roots = Vec::<CellId>::new();
        let mut destinations = Vec::new();
        let expected = if bytes.is_empty() { 0 } else { 255 };
        let inputs = [
            EntryValue::Sequence(bytes),
            EntryValue::Sequence(vec![int(IntType::U8, 3), int(IntType::U8, 0)]),
        ];
        let result = machine.execute_with_inputs(entry, &inputs, |m| {
            if m.instruction_count() != 0 {
                return;
            }
            for (i, mode) in [RefMode::Shared, RefMode::Exclusive]
                .into_iter()
                .enumerate()
            {
                let r = reference(m, i);
                assert_eq!(r.mode, mode);
                let source = r.source.as_ref().unwrap();
                let cells = r.elements.as_ref().unwrap();
                assert_eq!(source.start, 0);
                assert_eq!(&source.cells, cells);
                assert_eq!(r.length, Some(cells.len() as u64));
                assert!(!roots.contains(&source.slot));
                roots.push(source.slot);
                if cells.is_empty() {
                    let loan = m.loans().get(r.loans[0]).unwrap();
                    assert!(loan.target.is_empty());
                    assert!(loan.address_requirements.contains(&source.slot));
                }
                if i == 1 {
                    destinations = cells.clone();
                }
            }
        });
        assert_eq!(program::returned(result), number(IntType::Usize, 2));
        assert_eq!(
            machine.storage().observe(destinations[1]),
            number(IntType::U8, expected)
        );
        assert!(roots
            .into_iter()
            .all(|root| machine.storage().is_live(root)));
    }
    let empty = EntryValue::Sequence(Vec::new());
    let result = machine.execute_with_inputs(entry, &[empty.clone(), empty], |_| {});
    assert_eq!(program::returned(result), number(IntType::Usize, 0));
}

#[test]
fn entry_floats_preserve_nan_payloads_and_negative_zero() {
    let (program, id) = entry("fn test(x: &f64) -> u64 { bit_cast::<f64, u64>(*x) }");
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    for bits in [0x8000_0000_0000_0000, 0x7ff0_0000_0000_0042] {
        let args = [EntryValue::Float(FloatValue::from_f64_bits(bits))];
        let result = machine.execute_with_inputs(id, &args, |_| {});
        assert_eq!(program::returned(result), number(IntType::U64, bits));
    }
}

#[test]
fn entry_handles_use_the_same_storage_as_mir_construction() {
    let (program, id) = entry(
        "
        fn test(x: Box<i64>, a: Array<i64>, b: &[i64; 2], y: &mut Box<i64>) -> i64 {
            *(*y) = b[1];
            unbox(move x) + a[1] + *(*y)
        }",
    );
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let n = |x| int(IntType::I64, x);
    let args = [
        EntryValue::Boxed(Box::new(n(4))),
        EntryValue::Sequence(vec![n(5), n(7)]),
        EntryValue::Sequence(vec![n(10), n(19)]),
        EntryValue::Boxed(Box::new(n(0))),
    ];
    let result = machine.execute_with_inputs(id, &args, |_| {});
    assert_eq!(program::returned(result), number(IntType::I64, 30));
}

#[test]
fn nested_arguments_use_declared_fields_and_enum_identities() {
    let (program, id) = entry(
        "struct Item<T> { value: T; }
         fn test(x: Option<Item<i64>>, pair: (i64, i64)) -> i64 {
             match (x) {
                 Option::Some(item) => item.value,
                 Option::None => pair.1,
             }
         }",
    );
    let option = program.prelude().option.unwrap();
    let result = program.prelude().result.unwrap();
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let value = EntryValue::Aggregate(vec![int(IntType::I64, 27)]);
    let pair = EntryValue::Aggregate(vec![int(IntType::I64, 6), int(IntType::I64, 8)]);
    for (input, expected) in [
        (
            EntryValue::Variant(option.some_variant, vec![value.clone()]),
            27,
        ),
        (EntryValue::Variant(option.none_variant, vec![]), 8),
    ] {
        let outcome = machine.execute_with_inputs(id, &[input, pair.clone()], |_| {});
        assert_eq!(program::returned(outcome), number(IntType::I64, expected));
    }
    for invalid in [
        EntryValue::Variant(result.ok_variant, vec![value]),
        EntryValue::Variant(option.some_variant, vec![]),
        EntryValue::Variant(option.some_variant, vec![int(IntType::I64, 7)]),
    ] {
        let outcome = machine.execute_with_inputs(id, &[invalid, pair.clone()], |_| {
            panic!("invalid input stepped")
        });
        assert!(
            matches!(outcome, ExecutionOutcome::RuntimeError { error, .. } if error.kind == RuntimeErrorKind::TypeMismatch)
        );
    }
}

#[test]
fn a_record_can_own_its_argument_allocations() {
    let (program, id) = entry(
        "struct Bundle { values: Array<i64>; extra: Box<i64>; }
         fn test(bundle: Bundle) -> i64 { bundle.values[0] + *bundle.extra }",
    );
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let bundle = EntryValue::Aggregate(vec![
        EntryValue::Array {
            capacity: 4,
            elements: vec![int(IntType::I64, 6)],
        },
        EntryValue::Boxed(Box::new(int(IntType::I64, 9))),
    ]);
    let outcome = machine.execute_with_inputs(id, &[bundle], |_| {});
    assert_eq!(program::returned(outcome), number(IntType::I64, 15));
}

#[test]
fn entry_rejects_wrong_arity_width_reference_shape_and_elements() {
    let source = program::compile(
        "invalid_inputs.lang",
        "
        fn test(x: i64) -> i64 { x }
        fn read(s: &[u8]) -> usize { len(s) }
        fn pairs(s: &[(i64, i64)]) -> usize { len(s) }
        fn pair(a: [i64; 2]) -> i64 { a[0] }
        fn boxed_bool(x: Box<bool>) -> bool { *x }
        fn bytes(a: Array<u8>) -> usize { len(&a[..]) }
        fn tuple(x: (i64, i64)) -> i64 { x.0 }",
    );
    let program = build_runtime_program(&source);
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let i = int(IntType::I64, 1);
    for (body, args) in [
        ("test", vec![]),
        ("test", vec![i.clone(), i.clone()]),
        ("test", vec![int(IntType::U64, 1)]),
        ("test", vec![EntryValue::Bool(true)]),
        ("read", vec![int(IntType::U8, 3)]),
        ("read", vec![EntryValue::Sequence(vec![i.clone()])]),
        ("pairs", vec![EntryValue::Sequence(vec![i.clone()])]),
        (
            "pairs",
            vec![EntryValue::Sequence(vec![EntryValue::Aggregate(vec![
                i.clone()
            ])])],
        ),
        ("pair", vec![EntryValue::Sequence(vec![i.clone()])]),
        ("boxed_bool", vec![EntryValue::Boxed(Box::new(i.clone()))]),
        ("bytes", vec![EntryValue::Sequence(vec![i.clone()])]),
        (
            "bytes",
            vec![EntryValue::Array {
                capacity: 0,
                elements: vec![int(IntType::U8, 3)],
            }],
        ),
        ("tuple", vec![i.clone()]),
    ] {
        let body = program::body_id(&source, body);
        let result = machine.execute_with_inputs(body, &args, |_| panic!("invalid entry stepped"));
        assert!(
            matches!(&result, ExecutionOutcome::RuntimeError {error, ..}
            if error.kind == RuntimeErrorKind::TypeMismatch),
            "{result:?}"
        );
    }
    let pairs = program::body_id(&source, "pairs");
    let count = machine.execute_with_inputs(pairs, &[EntryValue::Sequence(vec![])], |_| {});
    assert_eq!(program::returned(count), number(IntType::Usize, 0));
    let entry = program::body_id(&source, "test");
    assert_eq!(
        program::returned(machine.execute_with_inputs(entry, &[i], |_| {})),
        number(IntType::I64, 1)
    );
}

#[test]
fn an_interrupted_activation_resets_the_cell_budget_on_retry() {
    let (program, entry) = entry("fn test(x: i64) -> i64 { x }");
    let mut machine = Machine::new(
        &program,
        ExecutionLimits {
            max_cells: Some(1),
            ..ExecutionLimits::unlimited()
        },
    );
    let inputs = [int(IntType::I64, 17)];
    let stopped = machine.execute_with_inputs(entry, &inputs, |_| panic!("partial activation"));
    assert!(matches!(
        stopped,
        ExecutionOutcome::Incomplete {
            limit: ExecutionLimit::Cells,
            ..
        }
    ));
    machine.limits.max_cells = Some(program.body(entry).unwrap().locals.len() as u64);
    let retried = machine.execute_with_inputs(entry, &inputs, |_| {});
    assert_eq!(program::returned(retried), number(IntType::I64, 17));
}

#[test]
fn malformed_access_and_source_abort_remain_distinct_outcomes() {
    let (bad, mutate) = entry(
        "
        fn test(x: &mut i64) -> i64 { let held = &*x; *x = 9; *held }",
    );
    let result = Machine::new(&bad, ExecutionLimits::unlimited()).execute_with_inputs(
        mutate,
        &[int(IntType::I64, 4)],
        |_| {},
    );
    assert!(
        matches!(&result, ExecutionOutcome::ResourceViolation { violation, .. }
        if violation.kind == ResourceErrorKind::SuspendedAuthority),
        "{result:?}"
    );

    let (program, read) = entry("fn test(xs: &[u8]) -> u8 { xs[0] }");
    let mut machine = Machine::new(&program, ExecutionLimits::unlimited());
    let result = machine.execute_with_inputs(read, &[EntryValue::Sequence(Vec::new())], |_| {});
    assert!(
        matches!(&result, ExecutionOutcome::Aborted { reason, .. }
        if reason.kind == AbortReasonKind::BoundsFailure),
        "{result:?}"
    );
    assert!(!machine.activations().is_empty());
}

#[test]
fn budgets_cover_entry_storage_and_allow_observation_before_a_stop() {
    let (program, entry) = entry("fn test(xs: &[i64]) -> usize { len(xs) }");
    let inputs = [EntryValue::Sequence(vec![int(IntType::I64, 42)])];
    let mut machine = Machine::new(&program, ExecutionLimits::with_instruction_limit(1));
    let mut seen = false;
    let result = machine.execute_with_inputs(entry, &inputs, |m| {
        assert!(!seen);
        seen = true;
        assert_eq!(reference(m, 0).length, Some(1));
    });
    assert!(seen);
    assert!(matches!(
        result,
        ExecutionOutcome::Incomplete {
            limit: ExecutionLimit::Instructions,
            ..
        }
    ));
    assert_eq!(machine.instruction_count(), 1);
    assert_eq!(machine.activations().len(), 1);

    machine.limits = ExecutionLimits {
        max_cells: Some(program.body(entry).unwrap().locals.len() as u64 + 1),
        ..ExecutionLimits::unlimited()
    };
    let result =
        machine.execute_with_inputs(entry, &inputs, |_| panic!("insufficient input cells"));
    assert!(matches!(
        result,
        ExecutionOutcome::Incomplete {
            limit: ExecutionLimit::Cells,
            ..
        }
    ));
}
