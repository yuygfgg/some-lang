//! M1 abstract-domain gate tests.
//!
//! These exercise the public `analysis` API directly. Generated states always
//! start from a valid seed and only add may facts or remove must guarantees;
//! contradictory insertions are discarded instead of being normalized into a
//! valid-looking state.

use std::collections::BTreeSet;

use proptest::prelude::*;
use some_lang::analysis::{
    check_exit_obligations, definitely_full, definitely_vacant, has_access, has_package_control,
    has_present_occurrence, may_overlap, surviving_address_requirements,
    surviving_lifetime_requirements, AbstractState, AccessKind, AnalysisIncomplete, AnalysisLimits,
    BaseState, CardinalityClass, ConsistencyError, DependencyTarget, ExitObligation, FactCheck,
    InitAlternative, LimitKind, MayFact, MissingReason, MustFact, ObservationLabel, Overlap,
    PartitionKey, Presence,
};
use some_lang::ids::{
    AllocationRoleId, BlockId, BodyId, BoundaryPortId, ImplementationId, LoanRoleId, ProgramPoint,
    SlotId, StorageRoleId, VariantId,
};

fn slot(raw: u32) -> SlotId {
    SlotId::from_u32(raw)
}

fn storage(raw: u32) -> StorageRoleId {
    StorageRoleId::from_u32(raw)
}

fn loan(raw: u32) -> LoanRoleId {
    LoanRoleId::from_u32(raw)
}

fn allocation(raw: u32) -> AllocationRoleId {
    AllocationRoleId::from_u32(raw)
}

fn boundary(raw: u32) -> BoundaryPortId {
    BoundaryPortId::from_u32(raw)
}

fn key_inactive() -> PartitionKey {
    PartitionKey::new(vec![ObservationLabel::Inactive])
}

fn key_tag(raw: u32) -> PartitionKey {
    PartitionKey::new(vec![ObservationLabel::Tag(VariantId::from_u32(raw))])
}

fn key_implementation(raw: u32) -> PartitionKey {
    PartitionKey::new(vec![ObservationLabel::Implementation(
        ImplementationId::from_u32(raw),
    )])
}

fn reachable_state(
    key: PartitionKey,
    may: impl IntoIterator<Item = MayFact>,
    must: impl IntoIterator<Item = MustFact>,
) -> AbstractState {
    AbstractState::single(
        key,
        BaseState::reachable(may.into_iter().collect(), must.into_iter().collect()),
    )
}

fn seed_state() -> AbstractState {
    let key0 = key_inactive();
    let may0 = [
        MayFact::depends(slot(0), DependencyTarget::Cell(storage(0))),
        MayFact::live_loan(loan(0)),
        MayFact::needs_address(loan(0), storage(0)),
        MayFact::needs_address(loan(0), storage(1)),
        MayFact::needs_lifetime(loan(0), allocation(0)),
        MayFact::cardinality(slot(0), CardinalityClass::One),
        MayFact::may_alias(storage(1), storage(2)),
        MayFact::initialization(slot(1), InitAlternative::Full),
    ];
    let must0 = [
        MustFact::full(slot(0)),
        MustFact::can_read(slot(0)),
        MustFact::can_write(slot(0)),
        MustFact::owns(slot(0)),
        MustFact::controls_package(slot(0)),
        MustFact::separate(slot(10), slot(11)),
        MustFact::valid_storage(storage(0)),
    ];
    let mut state = reachable_state(key0, may0, must0);

    let key1 = key_tag(1);
    let may1 = [
        MayFact::cardinality(slot(0), CardinalityClass::Zero),
        MayFact::live_loan(loan(1)),
    ];
    let must1 = [MustFact::vacant(slot(1)), MustFact::can_read(slot(1))];
    state.insert(
        key1,
        BaseState::reachable(may1.into_iter().collect(), must1.into_iter().collect()),
    );
    state
}

const MAY_POOL: [MayFact; 10] = [
    MayFact::Depends(
        SlotId::from_u32(0),
        DependencyTarget::Cell(StorageRoleId::from_u32(0)),
    ),
    MayFact::LiveLoan(LoanRoleId::from_u32(0)),
    MayFact::LiveLoan(LoanRoleId::from_u32(2)),
    MayFact::NeedsAddress(LoanRoleId::from_u32(0), StorageRoleId::from_u32(0)),
    MayFact::NeedsLifetime(LoanRoleId::from_u32(0), AllocationRoleId::from_u32(0)),
    MayFact::Cardinality(SlotId::from_u32(0), CardinalityClass::One),
    MayFact::Cardinality(SlotId::from_u32(0), CardinalityClass::Many),
    MayFact::Initialization(SlotId::from_u32(1), InitAlternative::Vacant),
    MayFact::Initialization(SlotId::from_u32(1), InitAlternative::Full),
    MayFact::MayAlias(StorageRoleId::from_u32(1), StorageRoleId::from_u32(2)),
];

const MUST_POOL: [MustFact; 10] = [
    MustFact::Full(SlotId::from_u32(0)),
    MustFact::Vacant(SlotId::from_u32(0)),
    MustFact::Full(SlotId::from_u32(1)),
    MustFact::Vacant(SlotId::from_u32(1)),
    MustFact::CanRead(SlotId::from_u32(0)),
    MustFact::CanWrite(SlotId::from_u32(0)),
    MustFact::Owns(SlotId::from_u32(0)),
    MustFact::ControlsPackage(SlotId::from_u32(0)),
    MustFact::Separate(SlotId::from_u32(10), SlotId::from_u32(11)),
    MustFact::ValidStorage(StorageRoleId::from_u32(0)),
];

#[derive(Debug, Clone, Copy)]
enum Operation {
    AddMay(usize),
    RemoveMust(usize),
}

fn operation_strategy() -> impl Strategy<Value = Operation> {
    prop_oneof![
        (0_usize..MAY_POOL.len()).prop_map(Operation::AddMay),
        (0_usize..MUST_POOL.len()).prop_map(Operation::RemoveMust),
    ]
}

fn script_strategy() -> impl Strategy<Value = Vec<(u8, Operation)>> {
    prop::collection::vec((0_u8..3, operation_strategy()), 0..18)
}

fn apply_script(script: &[(u8, Operation)]) -> AbstractState {
    let keys = [key_inactive(), key_tag(1), key_implementation(0)];
    let mut state = seed_state();

    for (key_index, operation) in script {
        let key = keys[*key_index as usize % keys.len()].clone();
        match operation {
            Operation::AddMay(index) => {
                let previous = state.clone();
                state
                    .entry_or_insert_reachable(&key)
                    .insert_may(MAY_POOL[*index]);
                if state.check_consistency().is_err() {
                    state = previous;
                }
            }
            Operation::RemoveMust(index) => {
                if let Some(base) = state.get_mut(&key) {
                    base.remove_must(MUST_POOL[*index]);
                }
            }
        }
    }

    state
}

#[test]
fn unreachable_is_join_identity_and_absorbed() {
    let state = seed_state();
    let empty = AbstractState::new();

    assert_eq!(empty.join(&state), state);
    assert_eq!(state.join(&empty), state);
    assert!(empty.leq(&state));
    assert!(!state.leq(&empty));

    let key = key_inactive();
    let absorbed = AbstractState::from_entries([(key.clone(), BaseState::Unreachable)]);
    assert_eq!(absorbed.entry_count(), 0);
    assert!(absorbed.is_unreachable());
    assert_eq!(absorbed.join(&state), state);

    let mut explicit = state.clone();
    explicit.insert(key, BaseState::Unreachable);
    assert_eq!(explicit.entry_count(), state.entry_count() - 1);
    assert_eq!(explicit.join(&state), state);
}

#[test]
fn join_and_leq_agree_on_explicit_valid_states() {
    let a = seed_state();
    let mut b = seed_state();
    b.entry_or_insert_reachable(&key_inactive())
        .insert_may(MayFact::cardinality(slot(2), CardinalityClass::Many));
    let empty = AbstractState::new();

    assert_eq!(a.join(&b), b.join(&a));
    assert_eq!(a.join(&a), a);
    assert_eq!(a.join(&b).join(&empty), a.join(&b.join(&empty)));
    assert_eq!(a.leq(&b), a.join(&b) == b);
    assert_eq!(b.leq(&a), b.join(&a) == a);
    assert_eq!(
        AbstractState::join_all([a.clone(), b.clone(), empty.clone()]),
        a.join(&b)
    );
}

#[test]
fn normalization_removes_conflicting_guarantees_and_alternatives() {
    let mut must = BTreeSet::new();
    must.insert(MustFact::Full(slot(0)));
    must.insert(MustFact::Vacant(slot(0)));
    let state = BaseState::reachable(BTreeSet::new(), must);
    assert!(!state.must().unwrap().contains(&MustFact::Full(slot(0))));
    assert!(!state.must().unwrap().contains(&MustFact::Vacant(slot(0))));

    let may = [
        MayFact::Initialization(slot(1), InitAlternative::Vacant),
        MayFact::Initialization(slot(1), InitAlternative::Full),
    ];
    let must = [MustFact::Full(slot(1))];
    let state = BaseState::reachable(may.into_iter().collect(), must.into_iter().collect());
    assert!(!state
        .may()
        .unwrap()
        .contains(&MayFact::Initialization(slot(1), InitAlternative::Vacant)));
    assert!(state
        .may()
        .unwrap()
        .contains(&MayFact::Initialization(slot(1), InitAlternative::Full)));
}

#[test]
fn missing_full_is_not_vacancy() {
    let state = reachable_state(PartitionKey::empty(), [], []);
    assert!(definitely_vacant(&state, slot(0)).missing().is_some());
    assert!(matches!(
        definitely_full(&state, slot(0)),
        FactCheck::Missing(_)
    ));
}

#[test]
fn consistency_validation_rejects_raw_contradictions() {
    let mut must = BTreeSet::new();
    must.insert(MustFact::Full(slot(3)));
    must.insert(MustFact::Vacant(slot(3)));
    assert_eq!(
        BaseState::validate_sets(&BTreeSet::new(), &must),
        Err(ConsistencyError::GuaranteedFullAndVacant { slot: slot(3) })
    );

    let may: BTreeSet<MayFact> = [MayFact::Initialization(slot(3), InitAlternative::Vacant)]
        .into_iter()
        .collect();
    let must: BTreeSet<MustFact> = [MustFact::Full(slot(3))].into_iter().collect();
    assert_eq!(
        BaseState::validate_sets(&may, &must),
        Err(ConsistencyError::GuaranteedFullWithVacantAlternative { slot: slot(3) })
    );
}

#[test]
fn symmetric_facts_are_canonical_in_constructors_and_insertion() {
    assert_eq!(
        MayFact::may_alias(storage(9), storage(1)),
        MayFact::may_alias(storage(1), storage(9))
    );
    assert_eq!(
        MustFact::separate(slot(9), slot(1)),
        MustFact::separate(slot(1), slot(9))
    );
    assert_eq!(
        MustFact::same_source(slot(9), slot(1)),
        MustFact::same_source(slot(1), slot(9))
    );

    let mut base = BaseState::reachable(BTreeSet::new(), BTreeSet::new());
    base.insert_may(MayFact::MayAlias(storage(9), storage(1)));
    base.insert_must(MustFact::Separate(slot(9), slot(1)));
    assert!(base
        .may()
        .unwrap()
        .contains(&MayFact::MayAlias(storage(1), storage(9))));
    assert!(base
        .must()
        .unwrap()
        .contains(&MustFact::Separate(slot(1), slot(9))));

    let raw = BaseState::Reachable {
        may: [MayFact::MayAlias(storage(9), storage(1))]
            .into_iter()
            .collect(),
        must: [MustFact::Separate(slot(9), slot(1))].into_iter().collect(),
    };
    let canonical = raw.normalized();
    assert!(canonical
        .may()
        .unwrap()
        .contains(&MayFact::MayAlias(storage(1), storage(9))));
    assert!(canonical
        .must()
        .unwrap()
        .contains(&MustFact::Separate(slot(1), slot(9))));
}

#[test]
fn overlap_requires_explicit_separation_or_alias() {
    let key = PartitionKey::empty();

    // Slot identifiers and storage roles are separate allocator domains.
    // A slot `Separate` fact must never be reinterpreted as a storage-level
    // separation proof by raw index.
    let separate = reachable_state(key.clone(), [], [MustFact::separate(slot(1), slot(2))]);
    assert!(matches!(
        may_overlap(&separate, storage(2), storage(1)),
        Overlap::Unknown(MissingReason::NoSeparationOrAlias { .. })
    ));

    let alias = reachable_state(
        key.clone(),
        [MayFact::may_alias(storage(1), storage(2))],
        [],
    );
    assert!(matches!(
        may_overlap(&alias, storage(1), storage(2)),
        Overlap::Possible(_)
    ));

    let unknown = reachable_state(key, [], []);
    assert!(matches!(
        may_overlap(&unknown, storage(1), storage(2)),
        Overlap::Unknown(MissingReason::NoSeparationOrAlias { .. })
    ));
}

#[test]
fn access_requires_the_specific_must_fact() {
    let state = reachable_state(PartitionKey::empty(), [], [MustFact::can_read(slot(0))]);

    assert!(has_access(&state, slot(0), AccessKind::Read).is_guaranteed());
    assert!(!has_access(&state, slot(0), AccessKind::Write).is_guaranteed());
    assert!(!has_access(&state, slot(0), AccessKind::Own).is_guaranteed());
    assert!(!has_access(&state, slot(0), AccessKind::Control).is_guaranteed());
    assert!(!has_package_control(&state, slot(0)).is_guaranteed());

    assert_eq!(
        has_access(&state, slot(0), AccessKind::Write)
            .missing()
            .unwrap(),
        &MissingReason::MissingMustFact {
            partition: PartitionKey::empty(),
            fact: MustFact::CanWrite(slot(0)),
        }
    );
}

#[test]
fn presence_uses_cardinality_facts_only() {
    let key = PartitionKey::empty();
    let zero = reachable_state(
        key.clone(),
        [MayFact::cardinality(slot(0), CardinalityClass::Zero)],
        [],
    );
    assert!(matches!(
        has_present_occurrence(&zero, slot(0)),
        Presence::Absent(_)
    ));

    let one = reachable_state(
        key.clone(),
        [MayFact::cardinality(slot(0), CardinalityClass::One)],
        [],
    );
    assert!(matches!(
        has_present_occurrence(&one, slot(0)),
        Presence::Present(_)
    ));

    let many = reachable_state(
        key.clone(),
        [MayFact::cardinality(slot(0), CardinalityClass::Many)],
        [],
    );
    assert!(matches!(
        has_present_occurrence(&many, slot(0)),
        Presence::Present(_)
    ));

    let unknown = reachable_state(key, [], []);
    assert!(matches!(
        has_present_occurrence(&unknown, slot(0)),
        Presence::Unknown(MissingReason::MissingCardinality { slot: _ })
    ));
}

#[test]
fn surviving_requirements_select_moved_or_destroyed_roles() {
    let state = reachable_state(
        PartitionKey::empty(),
        [
            MayFact::live_loan(loan(0)),
            MayFact::needs_address(loan(0), storage(0)),
            MayFact::needs_address(loan(0), storage(1)),
            MayFact::needs_lifetime(loan(0), allocation(0)),
            MayFact::needs_address(loan(2), storage(0)),
            MayFact::needs_lifetime(loan(2), allocation(0)),
        ],
        [],
    );

    let address = surviving_address_requirements(&state, &[storage(0)]);
    assert_eq!(
        address.into_iter().collect::<Vec<_>>(),
        vec![(loan(0), storage(0))]
    );

    let lifetime = surviving_lifetime_requirements(&state, &[allocation(0)]);
    assert_eq!(
        lifetime.into_iter().collect::<Vec<_>>(),
        vec![(loan(0), allocation(0))]
    );

    let both = surviving_address_requirements(&state, &[storage(1), storage(0)]);
    assert_eq!(
        both.into_iter().collect::<Vec<_>>(),
        vec![(loan(0), storage(0)), (loan(0), storage(1))]
    );
}

#[test]
fn exit_obligations_report_missing_full_evidence() {
    let key = key_inactive();
    let full = reachable_state(key.clone(), [], [MustFact::full(slot(0))]);
    let obligation = ExitObligation::new(boundary(0), slot(0));
    assert_eq!(check_exit_obligations(&full, &[obligation]), Ok(()));

    let mut missing = full;
    missing
        .entry_or_insert_reachable(&key_tag(1))
        .insert_must(MustFact::can_read(slot(0)));
    let error = check_exit_obligations(&missing, &[obligation]).unwrap_err();
    assert_eq!(error.missing.len(), 1);
    assert_eq!(error.missing[0].obligation, obligation);
    assert!(matches!(
        error.missing[0].reason,
        MissingReason::MissingMustFact {
            fact: MustFact::Full(_),
            ..
        }
    ));
}

#[test]
fn limits_are_value_owned_and_structured() {
    assert_eq!(AnalysisLimits::small_for_tests().max_facts, 16);
    let limits = AnalysisLimits::new(2, 1, 3);
    let body = BodyId::from_u32(7);
    let point = ProgramPoint::new(BlockId::from_u32(2), 5);
    let error = limits.check_facts(3, Some(body), Some(point)).unwrap_err();

    assert_eq!(error.kind, LimitKind::Facts);
    assert_eq!(error.counts.observed, 3);
    assert_eq!(error.counts.limit, 2);
    assert_eq!(error.body, Some(body));
    assert_eq!(error.point, Some(point));
    assert!(error.to_string().contains("facts"));

    fn assert_error_type<E: std::error::Error>() {}
    assert_error_type::<AnalysisIncomplete>();
    assert!(limits.check_work_items(3, None, None).is_ok());
    assert!(limits.check_partition_entries(2, None, None).is_err());
}

#[test]
fn display_and_iteration_are_deterministic() {
    let may_a: BTreeSet<MayFact> = [
        MayFact::live_loan(loan(0)),
        MayFact::may_alias(storage(2), storage(1)),
    ]
    .into_iter()
    .collect();
    let may_b: BTreeSet<MayFact> = [
        MayFact::may_alias(storage(1), storage(2)),
        MayFact::live_loan(loan(0)),
    ]
    .into_iter()
    .collect();
    let must_a: BTreeSet<MustFact> = [MustFact::can_write(slot(0)), MustFact::full(slot(0))]
        .into_iter()
        .collect();
    let must_b: BTreeSet<MustFact> = [MustFact::full(slot(0)), MustFact::can_write(slot(0))]
        .into_iter()
        .collect();

    let a = BaseState::reachable(may_a, must_a);
    let b = BaseState::reachable(may_b, must_b);
    assert_eq!(a, b);
    assert_eq!(format!("{a}"), format!("{b}"));

    let state = reachable_state(
        key_tag(2),
        [MayFact::live_loan(loan(0))],
        [MustFact::full(slot(0))],
    );
    let mut with_other = state.clone();
    with_other.insert_reachable(key_inactive());
    with_other.insert_reachable(key_implementation(0));

    let keys: Vec<PartitionKey> = with_other.iter().map(|(key, _)| key.clone()).collect();
    let mut sorted = keys.clone();
    sorted.sort();
    assert_eq!(keys, sorted);
    assert_eq!(format!("{with_other}"), format!("{with_other}"));
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 64, .. ProptestConfig::default() })]

    #[test]
    fn generated_valid_states_obey_join_laws(
        a_script in script_strategy(),
        b_script in script_strategy(),
        c_script in script_strategy(),
    ) {
        let a = apply_script(&a_script);
        let b = apply_script(&b_script);
        let c = apply_script(&c_script);

        prop_assert!(a.check_consistency().is_ok());
        prop_assert!(b.check_consistency().is_ok());
        prop_assert!(c.check_consistency().is_ok());

        prop_assert_eq!(a.join(&a), a.clone());
        prop_assert_eq!(a.join(&b), b.join(&a));
        prop_assert_eq!(
            a.join(&b).join(&c),
            a.join(&b.join(&c))
        );

        prop_assert_eq!(a.leq(&b), a.join(&b) == b);
        prop_assert_eq!(b.leq(&a), b.join(&a) == a);

        prop_assert!(a.leq(&a));
        if a.leq(&b) && b.leq(&c) {
            prop_assert!(a.leq(&c));
        }

        let keys: Vec<PartitionKey> = a.iter().map(|(key, _)| key.clone()).collect();
        let mut sorted = keys.clone();
        sorted.sort();
        prop_assert_eq!(keys, sorted);
        prop_assert_eq!(format!("{a}"), format!("{a}"));
    }
}
