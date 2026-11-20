# Transfer Contracts

This document is the evidence record required by Section 15.5 of
[compiler-implementation-plan.md](../compiler-implementation-plan.md). Each
trusted primitive gets its own record with the same six sections:

1. **Preconditions** — abstract facts and concrete resource state required.
2. **Concrete transition** — exact interpreter effects, checks, and outcomes.
3. **Abstract transition** — the checked transfer, including failure results.
4. **Footprint** — storage, loans, permissions, families, and carriers read or
   written by the rule.
5. **Local simulation argument** — why one concrete step is covered by one
   abstract step, including freshness, framing, and monotonicity obligations.
6. **Tests** — local invariant tests plus the conformance-map rule IDs.

**Scope of this record.** The M1/M2 base primitives below are implemented and
tested against the current MIR subset. The M5 array/index/slice/iteration/intrinsic
records cover the executable subset. Per-field moves and constant-index element
children have precise prepared slots; a dynamic index stays one conservative
family member, and distinctness between dynamic indices is rejected unless
constant-proven. Collection `for` iteration, owned element extraction,
`split_at`, `recombine_slices`, whole-region cleanup, and the `single_bytes` loop
are executable with fixed split roles per call site. The M4 partition/tag,
vacancy, closure-environment, and heterogeneous callable-family contracts and
the M6 generator frame-state resume/movement and M7 matrix/row/element contracts
are filled below. Componentwise aggregate initialization, vacated Box payload
restoration, and independent frame instances (including arrays of frames) are
covered by the move/store/drop and generator records. The final audit additions
cover `void` binding, diverging initializer blocks, referent writes through
immutable descriptors, array element holes across call boundaries, and
independent shared reborrows of disjoint split halves. Generator resumes are
partitioned per static frame state (`Initial`, each yield, `Completed`) rather
than joined into one caller state. Matrix/row coverage masks are tracked
statically where fixed group roles are known, including loop and boundary
normalization; exact layout, bounds, and membership remain runtime-authoritative
per spec. A missing record is a known
gap, not a claim that the rule is unnecessary. The argument here is a local
simulation argument checked by tests; it is not a machine-checked whole-program
safety proof (see the final section).

## Record template

```text
### <primitive name>

Status: implemented | partial | planned | proof limitation recorded
Milestone owner:
Rule/registry ID:
Contract ID:

#### Preconditions

#### Concrete transition

#### Abstract transition

#### Footprint

#### Local simulation argument

#### Tests
```

## Implemented: base-domain order and unsafe top (M0/M1)

Status: implemented. Executable tests exist in `tests/abstract_domain.rs` and
`tests/transfers.rs`; the earlier "policy only" state no longer applies.
Milestone owner: abstract domain (M1), extended by every later transfer.
Rule IDs: `DOM-ORDER-01`, `DOM-UNSAFE-01`, `DOM-STATUS-01`, `DOM-NONTERM-01`.
Contract ID: `TR-BASE-ORDER`.

### Base domain order

#### Preconditions

- A checked result is either `UnsafeTop` or a safe result containing continuing
  base states and a `may_abort` bit. A context also has a `bad` status bit.
- A safe base state is `Unreachable` or `Reachable { may, must }`.
- Equality of facts is structural, and persistent fact sets are ordered. No
  decision may depend on randomized map iteration.
- Only states that arise from a valid transfer, join, or initial entry are
  compared. Arbitrary contradictory fact sets are not valid inputs.

#### Concrete transition

The concrete counterpart is the interpreter in `src/runtime`: storage cells,
permissions/loans, and trace events. This record is the abstract order only; the
per-primitive concrete transitions are recorded below.

#### Abstract transition

For reachable safe states:

```text
less_or_equal(a, b) = a.may subset-of b.may
                  and a.must superset-of b.must

join(a, b).may  = union(a.may, b.may)
join(a, b).must = intersection(a.must, b.must)
join(Unreachable, b) = b
join(UnsafeTop, x) = UnsafeTop
join(x, UnsafeTop) = UnsafeTop
```

`Unreachable` is an identity for join on safe inputs, not a failure result.
`UnsafeTop` is the absorbing element and is above every safe result. A safe
result with no may facts and no dependencies is still reachable; missing facts
do not imply `Unreachable`.

#### Footprint

The order and join rules read and write no storage, loan, permission, family, or
carrier data. They operate on already-computed fact sets and the context status
bit.

#### Local simulation argument

- A safe step must satisfy `step(a) <= step(b)` whenever `a <= b` for safe
  inputs. Losing precision may add may facts or remove must facts, but may not
  turn a required safety failure into success.
- If a required safety check fails, the result is `UnsafeTop`. Joining with any
  safe result leaves `UnsafeTop`; there is no path from unsafe top back to a safe
  success.
- `Bad` dominates stored exits and `may_abort`. Those fields remain diagnostic
  observations only and cannot be read as a successful semantic result.
- Reporting a root as accepted requires the absence of `Bad` and the presence of
  a valid safe result; an empty exit table alone never proves success.

#### Tests

| Test ID | Assertion | Status | Test |
| --- | --- | --- | --- |
| `DOM-ORDER-P01` | Reflexive, antisymmetric, and transitive order on generated valid safe states. | implemented | `abstract_domain::generated_valid_states_obey_join_laws` |
| `DOM-ORDER-P02` | `less_or_equal` uses may subset and must superset, not equality. | implemented | `abstract_domain::join_and_leq_agree_on_explicit_valid_states` |
| `DOM-JOIN-P01` | Join is commutative, associative, and idempotent on safe states. | implemented | `abstract_domain::generated_valid_states_obey_join_laws` |
| `DOM-JOIN-N01` | No randomized iteration changes a join result or dump order. | implemented | `abstract_domain::display_and_iteration_are_deterministic` |
| `DOM-UNSAFE-P01` | `join(UnsafeTop, safe)` and `join(safe, UnsafeTop)` both return `UnsafeTop`. | implemented | `abstract_domain::unreachable_is_join_identity_and_absorbed` |
| `DOM-UNSAFE-N01` | A failed required safety check cannot be joined back into an accepted safe result. | implemented | `abstract_domain::consistency_validation_rejects_raw_contradictions` |
| `DOM-STATUS-P01` | When `bad` is set, exits and `may_abort` are diagnostic only and do not produce acceptance. | implemented | `structural_invariants::analysis_limits_cannot_turn_into_acceptance`, `tabulation::abort_has_no_return_and_keeps_prior_bad` |
| `DOM-NONTERM-P01` | A safe nonterminating context has no exits, carries `MayAbort`, and is not `UnsafeTop`. | implemented | `interprocedural::safe_nontermination_has_no_exits_but_is_not_bad`, `call_boundaries::nonreturning_recursion_is_not_bad` |
| `DOM-NONTERM-N01` | A context with no exits cannot resume its caller. | implemented | `interprocedural::safe_nontermination_has_no_exits_but_is_not_bad` |

## Implemented core operations (M1/M2 subset)

Each record is implemented for the current typed-MIR subset. "Bad" below means
the absorbing unsafe result described above.

### copy

Status: implemented. Milestone owner: M1/M2. Rule IDs: `S2-COPY-01`,
`S3-VALUE-01`, `S3-REF-01`. Contract ID: `TR-COPY`.

#### Preconditions

- Source place is readable and its declared shape is copyable (scalar, shared
  reference, function item, or all-copyable aggregate).
- Destination storage is available per the MIR local/place rules.

#### Concrete transition

The interpreter duplicates the source value. Shared references add a holder and
retain their existing loan/target facts; the cell is not vacated.

#### Abstract transition

Facts justified by the source copy to the destination. Shared-reference holders
and dependencies are duplicated through `transfer_holder_facts`; exclusive
references and owned allocations are not implicitly copyable and fail the
copyability check.

#### Footprint

Reads the source slot's may/must facts; writes destination facts only. No new
loan or permission is created for a non-reference copy.

#### Local simulation argument

A duplicate of a copyable value cannot invalidate the source. Fact duplication
keeps the concrete holder set inside the abstract may set and preserves required
must facts. Non-copyable input is rejected before execution.

#### Tests

`transfers::shared_reference_copy_duplicates_holder_and_dependencies`,
`concrete_resources::shared_reference_copy_adds_a_holder_and_blocks_move`,
`typing::copyability_matrix_matches_the_language_rules`,
`reference_result_typing::rigid_generic_implicit_copy_is_rejected_at_the_read`.

### move

Status: implemented. Milestone owner: M1/M2. Rule IDs: `S3-VALUE-01`,
`S3-ASGN-01`. Contract ID: `TR-MOVE`.

#### Preconditions

- Source is definitely full and not blocked by a surviving external loan.
- Destination is vacant or is cleaned by the surrounding store rule.

#### Concrete transition

The value is relocated to the destination; the source becomes vacant. Moving a
borrowed place is a resource violation.

#### Abstract transition

Source presence and dependent facts move to the destination; the source loses
the moved facts. A required external loan that survives makes the operation
`Bad`.

#### Footprint

Source and destination slots, dependent loan/permission facts, and the storage
footprint carried by the moved value.

#### Local simulation argument

Concrete relocation and vacancy match the abstract fact move. The conservative
may set keeps dependence facts that concrete execution still holds; required
must facts are removed only when the concrete value has left the source.

A projected aggregate field now has an independently prepared child slot. Moving
or dropping one field vacates only that child and its subtree; siblings stay
precise, and the parent loses its whole-aggregate `Full` guarantee. A repeated
same-field move, including after a conditional join, is rejected statically.
Dereferenced fields resolve the unique loan target and then select declared
fields on that target, while an ordinary exclusive reference keeps its
whole-target restoration contract.

A move requires a place. A noncopyable value placed into an aggregate field or
element, a variant payload, a by-value pattern subject, or a `?` operand is
written `move place`; implicit use at those sinks is rejected before execution.
A vacated projected child can be reinitialized through the same surviving target.
This includes an array element hole and a Box payload slot reached through the
surviving handle, an exclusive reference, a field, or an element. A second move
of the same vacant child, or any use after the owning handle is moved or dropped,
is `Bad`.

#### Tests

`transfers::integer_move_leaves_the_source_vacant`,
`transfers::move_while_borrowed_is_bad_until_the_reference_is_dropped`,
`concrete_resources::moving_a_borrowed_place_is_a_violation`,
`concrete_resources::use_after_move_is_a_violation`,
`call_boundaries::surviving_external_shared_loan_still_blocks_the_move`,
`acceptance_contracts::uncertain_vacancy_and_moved_field_joins_do_not_preserve_full`,
`frontend_bindings_and_types::move_and_drop_require_places`,
`type_moves_and_vacancy::implicit_moves_into_aggregates_and_try_are_rejected`,
`analysis_loops_closures_vacancy::owned_array_elements_can_be_reinitialized_after_a_move`,
`analysis_loops_closures_vacancy::box_payload_can_be_restored_after_a_move`.

### borrow

Status: implemented. Milestone owner: M1/M3. Rule IDs: `S3-REF-01`,
`S5-SUM-01`. Contract ID: `TR-BORROW`.

#### Preconditions

- Source is a valid place with compatible access: shared borrow needs read
  access; exclusive borrow needs exclusive control and no conflicting live loan.

#### Concrete transition

Creates a shared or exclusive reference with a fresh holder and target
footprint. An exclusive borrow suspends conflicting parent access; a child
reborrow records the suspended parent and restores it when ended.

#### Abstract transition

Allocates the fixed borrow/loan role for the program point, adds live-loan and
access facts, and suspends conflicting control. Conflicting borrows are `Bad`.

#### Footprint

Source storage slot, borrow roles, loan/permission facts, and the destination
slot.

#### Local simulation argument

The prepared shape reserves the same borrow roles the concrete execution uses.
Concrete holders and loans are a subset of the abstract may facts, and required
exclusive-control facts are present only when concrete access is actually held.
An immutable binding may own an exclusive reference and write through it because
the binding mutability and the referenced authority are separate; the live loan
still suspends the lender, so using the lender before the child loan ends is
`Bad`. The same holds when the reference is reached through an immutable field or
box (`*q.r`, `*(*c)`) or is a pattern-bound exclusive `split_at` half (`l[1]`):
the write mutates the referent, not the descriptor. Reassigning the descriptor,
taking `&mut` of owned storage, or writing through an owned place still needs a
mutable binding. A shared reference to an exclusive descriptor neither duplicates
nor grants that authority.

#### Tests

`transfers::child_reborrow_ends_child_first_and_restores_parent_access`,
`concrete_resources::child_reborrow_suspends_and_then_restores_the_parent`,
`concrete_resources::double_exclusive_borrow_is_a_violation`,
`call_boundaries::shared_reference_can_be_read_twice_and_then_target_moved`,
`runtime_execution::source_shared_and_exclusive_reference_operations_execute`,
`frontend_bindings_and_types::immutable_bindings_still_allow_reference_writes`,
`analysis_reborrow_loans::parent_access_is_suspended_by_a_live_child_reborrow`,
`acceptance_contracts::an_immutable_binding_owning_an_exclusive_descriptor_can_mutate_its_referent`,
`frontend_void_and_abort::immutable_descriptors_can_write_through_their_referents`,
`frontend_void_and_abort::owned_mutation_and_descriptor_reassignment_stay_rejected`.

### store

Status: implemented. Milestone owner: M1/M2. Rule IDs: `S3-ASGN-01`.
Contract ID: `TR-STORE`.

#### Preconditions

- Destination is a valid place and is clean enough for the documented strong
  update; the incoming value has been prepared and evaluated once.

#### Concrete transition

The old destination value is cleaned unless the destination is proved vacant;
then the incoming value is installed and destination storage stays valid.

#### Abstract transition

The rule cleans only the destination-held facts named by its contract and
performs a strong update with the incoming facts. Old loans that the concrete
cleanup cannot end make the operation `Bad`.

#### Footprint

Destination slot and its present components, incoming value facts, and cleanup
edges for the old value.

#### Local simulation argument

The strong update is sound only because the destination place was resolved once
and its old concrete value is cleaned first. The rule deliberately removes
nothing outside the destination footprint. A vacant destination component may be
filled directly, so componentwise aggregate initialization and restoration of a
vacated Box payload or array element follow the same rule without inventing a
second value at the old slot. Components that were never initialized stay absent
and are skipped by partial cleanup. A `void` initializer installs a zero-payload
value from a block, call, or `if`, so it creates no owned component, loan, or
cleanup obligation. A diverging right-hand-side block has type `never`; no store
runs on that path, and execution leaves through the abort.

#### Tests

`transfers::store_requires_a_cleaned_destination`,
`concrete_resources::integer_replacement_cleans_the_old_value`,
`concrete_resources::store_overwrite_cleans_the_old_reference`,
`lowering_source::binary_lowers_left_to_right_and_compound_resolves_target_once`,
`runtime_byte_views_and_argv::componentwise_initialization_runs_and_partial_drop_skips_vacant_components`,
`analysis_matrix_box_generators::a_moved_box_payload_can_be_restored_by_assignment`,
`runtime_box_payload_restore::box_payload_restoration_through_references_and_fields_is_checked_and_runs`,
`frontend_void_and_abort::void_values_can_be_bound_and_stored`,
`frontend_void_and_abort::abort_inside_a_let_rhs_terminates_instead_of_leaving_unresolved_types`.

### drop

Status: implemented for the base subset. Milestone owner: M1/M6.
Rule IDs: `S3-DROP-01`, `REG-INIT`. Contract ID: `TR-DROP`.

#### Preconditions

- Target place exists; present components may be cleaned in place.
- No surviving loan requires the target to stay resident.

#### Concrete transition

Present components are cleaned in place, with deterministic dependency-valid
order. A moved field is already vacant and is skipped. Dropping an
externally-borrowed target is a violation.

When a complete nominal value has a user destructor, enter its body with an
exclusive reference to the original storage. The receiver remains live until
the body returns. Then apply the same destruction operation to each owned
component. An abort in the body has no cleanup continuation. A moved value
leaves the responsibility for destruction in its new owner. An incomplete
construction cleans only its initialized components.

#### Abstract transition

Removes the cleaned presence and access facts, ends internal dependencies that
the drop pays for, and retains facts still required by surviving loans. A
required external loan makes the operation `Bad`.

#### Footprint

Target place and present components, internal/external loan facts, and cleanup
sub-edges.

#### Local simulation argument

Structural cleanup of present components is one abstract drop step; already-vacant
components and components that were never initialized contribute no concrete
cleanup and remain absent abstractly. This covers partial records and inline
arrays. The rule never deletes a loan that concrete storage still needs.

#### Tests

`transfers::partial_record_field_move_then_drop_present_only`,
`concrete_resources::partially_moved_record_cleans_only_present_components`,
`runtime_execution::source_partial_record_move_then_drop_cleans_only_present_fields`,
`runtime_byte_views_and_argv::componentwise_initialization_runs_and_partial_drop_skips_vacant_components`,
corpus `valid/drop_order`, `valid/early_return_cleanup`.

### branch

Status: implemented. Milestone owner: M1/M2. Rule IDs: `S4-EXPR-02`,
`S7-BRANCH-01`. Contract ID: `TR-BRANCH`.

#### Preconditions

- A `Branch` terminator has a computed condition and two successor blocks.

#### Concrete transition

Control transfers to exactly one successor with the same storage, loan, and
permission state.

#### Abstract transition

The checker follows one edge when the condition has a proven Boolean value.
Otherwise both edges receive the input state. A join intersects must facts
and unions may facts.

#### Footprint

The branch reads the condition and forwards the storage and loan facts.

#### Local simulation argument

A Boolean value used to select one edge must hold in every reachable input
partition. A write replaces the fact for the selected scalar cell. An exit
from a call replaces the facts for the shared targets.

#### Tests

`tabulation::branch_join_intersects_must_facts`,
`inference::branch_results_ignore_never_and_join_common_types`,
`runtime_execution::source_branches_loops_early_return_and_block_scopes_execute`,
corpus `valid/if_else`, `valid/boolean_match`.

### return

Status: implemented. Milestone owner: M1/M3. Rule IDs: `S5-FULL-01`,
`S5-SUM-01`. Contract ID: `TR-RETURN`.

#### Preconditions

- The terminator is `Return` and the body has exit obligations prepared from
  its signature and caller boundary.

#### Concrete transition

The return value is transferred to the caller continuation; the activation
ends. The caller restores/replaces destination and target facts from the callee
exit mapping.

#### Abstract transition

The exit succeeds only when every exclusive-reference/Full exit obligation holds
on every reachable state. Otherwise the result is `Bad`. The exit map replaces
only the caller facts named by the boundary and preserves unrelated facts.

#### Footprint

Returned destination, callee-target slots, caller ambient facts named by the
exit map, and context status.

#### Local simulation argument

Concrete return values and restored targets match the abstract exit map by
construction of the prepared boundary. Unrelated caller facts are framed because
the mapping does not name them.

#### Tests

`boundary::exit_maps_return_replaces_destination_and_preserves_unrelated_facts`,
`boundary::ended_incoming_exclusive_loan_restores_target_access`,
`tabulation::linear_move_reaches_return_with_the_source_vacant`,
`interprocedural::shared_reference_return_replaces_caller_state_and_external_loan_still_blocks`.

### abort

Status: implemented. Milestone owner: M1. Rule IDs: `S8-ABORT-01`,
`DOM-STATUS-01`. Contract ID: `TR-ABORT`.

#### Preconditions

- Source `abort()` or the `Abort` terminator is reachable.

#### Concrete transition

Execution ends with no language cleanup and no `StorageDead`; already-emitted
output is retained. CLI exit is 3.

#### Abstract transition

Produces `MayAbort` and no continuing state. It does not set `Bad`. A prior
required safety failure (`Bad`) still dominates.

#### Footprint

Context `may_abort`/status only; no cleanup edges or loan ending.

#### Local simulation argument

An abort has no continuing concrete successor; the abstract rule likewise emits
no edge. Because concrete abort skips cleanup, the rule must not require cleanup
obligations that the source does not perform. A diverging initializer block such
as `let y = { let z = move x; abort(); };` is typed as `never` and reaches this
terminator; the enclosing binding has no store and no continuing value.

#### Tests

`transfers::abort_has_no_edge_and_preserves_prior_bad`,
`concrete_resources::abort_performs_no_source_cleanup`,
`print_and_abort::abort_returns_exit_three_without_source_cleanup`,
`runtime_execution::abort_performs_no_cleanup_or_storage_dead`,
`frontend_void_and_abort::abort_inside_a_let_rhs_terminates_instead_of_leaving_unresolved_types`,
corpus `valid_run/abort_exit_three`, `invalid/abort_prior_bad`.

### indexed place access (owned array, inline array, slice view)

Status: implemented with precise constant-index children and a conservative
dynamic-index family member. Milestone owner:
M2/M5. Rule IDs: `S3-PLACE-01`, `S3-ASGN-01`, `S3-VALUE-01`, `S11-ARR-01`.
Contract ID: `TR-ARRAY-INDEX`.

#### Preconditions

- The base place names an owned `Array<T>`, an inline `[T; N]`, or a sequence
  view reference; a reference base is dereferenced first.
- The index is an evaluated integer local and is evaluated once before the
  access. A write needs write authority over the base; a move needs full element
  presence and no conflicting loan.

#### Concrete transition

Resolve the base, follow a box dereference when present, and take the element
cells from the array handle, inline aggregate components, or reference element
range. A negative index or an index at/above the length aborts with a bounds
failure and no language cleanup. A read copies or moves the selected element by
its copyability. A write cleans the old present element and installs the new
value. Indexing owns no new allocation; moving an owned array handle preserves
element-cell identity.

#### Abstract transition

A provably constant index over an array with a statically known length resolves
to one prepared element child slot; a dynamic index stays one family member
keyed by its index local. An exclusive element borrow suspends whole-array
access. The caller can still use a distinct prepared element. An overlapping
move or exclusive borrow is `Bad`. Each index or subslice can abort on bounds.

#### Footprint

Base slot and its aggregate element package, the index local, and the
destination/result slot. No backing allocation is created by indexing.

#### Local simulation argument

The concrete selected cell is inside the base slot's footprint. A constant
index names the same prepared child the concrete rule selects, so sibling
operations stay independent and repeated same-child moves are rejected. A
dynamic index is a family member: the rule refuses to assume two unproven keys
are distinct, so it may reject a concretely valid pair of different indices but
cannot accept a same-index double move through an unproven key. A concrete
bounds abort is covered by the abstract `may_abort`.

#### Tests

`arrays_lowering::index_place_reads_writes_and_compound_updates_once`,
`arrays_lowering::index_places_work_on_inline_arrays`,
`arrays_lowering::slice_references_are_dereferenced_for_index_and_range_places`,
`array_runtime::owned_array_literal_index_read_write_and_move`,
`array_runtime::owned_array_out_of_bounds_aborts_without_cleanup`,
`array_runtime::inline_array_index_reads_and_writes_in_place`,
`array_runtime::nested_arrays_index_through_each_layer`,
`array_analysis::array_literal_and_index_reads_check`,
`array_analysis::inline_array_index_reads_and_writes_check`,
`array_analysis::out_of_bounds_index_is_statically_accepted_but_may_abort`,
`array_analysis::moving_an_element_respects_the_borrowed_index`,
`array_analysis::two_exclusive_element_borrows_require_distinct_indices`,
`frontend_bindings_and_types::auto_deref_applies_to_pattern_field_tuple_and_return_references`,
`lowering_places_and_calls::projected_indexing_lowers_implicit_dereference`.

### element children and dynamic family moves

Status: implemented with precise constant-index children and a conservative
dynamic-index rule. Milestone owner: M2/M5. Rule IDs: `S3-VALUE-01`,
`S11-ARR-01`, `S11-ARR-02`. Contract ID: `TR-OWNED-ELEMENT`.

#### Preconditions

- The source place is an indexed element of an owned `Array<T>`, inline
  `[T; N]`, or slice view; a reference base is dereferenced first.
- The base aggregate is `Full` and either `Owns` or controls a package. A move
  through an exclusive reference also needs that reference's access path.
- No surviving loan requires the element's storage address; the reference's own
  access path may be exempted.

#### Concrete transition

Resolve the base and index, take the selected element cell from the backing,
inline aggregate, or view range, and relocate the element value to the
destination. The source element cell becomes vacant; the base handle/aggregate
and all sibling cells stay present. Moving a different element later is allowed.
Moving the same element twice reaches the concrete use-after-move check and is a
`ResourceViolation` (`UseAfterMove`). Iteration uses the same operation once per
index in order and drops the loop when it finishes or breaks.

#### Abstract transition

A constant index resolved to a prepared element child moves exactly that child.
A nonconstant index stays one conservative family member keyed by the index
local. A second ordinary dynamic move is rejected statically unless the analysis
can prove the keys are distinct; the synthetic loop cursor uses one fixed role
and advances without allocating per-iteration identities. A successful extraction
copies possible dependencies and holder facts to the destination and records the
selected child or family-member state; it does not assume that two unproven
dynamic keys differ. Borrowed iteration suspends and restores base access through
the item loan.

#### Footprint

Base aggregate slot, selected constant child or dynamic family member, index
local, destination slot, and any copied element dependencies/held loans. No new
backing allocation is created by extraction.

#### Local simulation argument

The concrete selected cell is always inside the base aggregate's footprint.
Constant-index extraction names exactly the concrete child that is vacated.
Dynamic distinctness is conservative in the safe direction: unless the keys are
constant-proven distinct, the static rule rejects the second move rather than
assuming non-aliasing. This can reject a concretely valid pair of distinct dynamic
indices, but it cannot accept a same-index double move through an unproven key.
The cursor role is fixed per loop point, so iteration count cannot grow abstract
identities.

#### Tests

`iteration_lowering::owned_array_iteration_moves_indexed_elements`,
`iteration_lowering::tuple_item_pattern_destructures_owned_array_elements`,
`owned_iteration_analysis::owned_array_loop_sum_checks_and_runs`,
`owned_iteration_analysis::move_two_different_indices_sequentially`,
`owned_iteration_analysis::read_element_after_push_keeps_the_base_family_usable`,
`owned_iteration_analysis::exclusive_slice_loop_writes_check_and_restore_the_base`,
`element_precision::distinct_constant_indices_move_independently`,
`element_precision::definite_double_move_of_one_index_is_rejected`,
`element_precision::conditional_move_then_same_index_is_rejected`,
`dynamic_index_analysis::repeated_same_dynamic_index_move_is_rejected`,
`dynamic_index_analysis::distinct_constant_indices_move_independently`,
`dynamic_index_analysis::cursor_roles_are_fixed_per_loop`,
`array_runtime::owned_array_literal_index_read_write_and_move`.

### bounded subslice / slice view

Status: implemented for bounded subslice places and split/recombination source
metadata. Milestone owner: M2/M5. Rule IDs: `S3-PLACE-01`, `S11-SLICE-01`.
Contract ID: `TR-SLICE-BOUNDS`.

#### Preconditions

- The base is an owned array, inline array, or sequence view.
- Explicit bound locals hold integers; an omitted start means zero and an
  omitted end means the current sequence length.
- A shared or exclusive borrow uses the corresponding access authority.

#### Concrete transition

Resolve the sequence, follow a box dereference, then compute the bounds. A
negative signed bound, a bound that does not fit `usize`, `end > len`, or
`start > end` aborts with a bounds failure. The resulting reference carries the
exact element-cell range `[start, end)`, its length, and its element type; an
empty slice uses a stable handle cell for identity. No element is moved or
copied by forming the view.

#### Abstract transition

A subslice place is marked as possibly aborting. The resulting reference keeps
the base slot's access facts according to its shared/exclusive mode. `split_at`
and `recombine_slices` rely on the source-slot and separation facts recorded
below; fixed group-role coverage masks are normalized where known, while exact
adjacency and coverage remain runtime obligations.

#### Footprint

Base slot and the selected element cells inside it, the bound locals, and the
destination reference slot.

#### Local simulation argument

The concrete selected cells are always a contiguous subset of the concrete base
sequence, so they stay inside the base slot's may facts. The omitted-bound
defaults and the concrete abort cases match the abstract `may_abort` flag. The
record itself makes no separation claim between two independently formed
slices; the split transfer supplies that claim for its two outputs.

#### Tests

`arrays_lowering::slice_places_record_optional_bounds_and_borrow_types`,
`arrays_lowering::mutable_slice_borrow_has_exclusive_slice_type`,
`arrays_lowering::slice_references_are_dereferenced_for_index_and_range_places`,
`arrays_lowering::index_and_slice_type_errors_are_structured`,
`array_runtime::slice_range_accesses_elements_and_checks_bounds`,
`array_runtime::borrowed_element_blocks_array_drop`,
`array_runtime::len_reports_slice_length_from_reference_metadata`,
`slice_split::split_at_prefix_and_suffix_have_exact_lengths_contents_and_independent_use`.

### sequence `for` iteration (M5)

Status: implemented for range, shared/exclusive slice, `&Array`, owned/inline
array, and exclusive-generator sources. Constant-index element children are
precise; dynamic indices are conservative unless constant-proven distinct.
Milestone owner: M2/M5/M6. Rule IDs: `S7-LOOP-01`, `S7-ITER-01`, `S7-EXIT-01`,
`S11-ARR-02`. Contract ID: `TR-ITER-SEQ`.

#### Preconditions

- The `for` source is a range, a shared/exclusive slice or array reference, an
  owned/inline array, or an exclusive generator; an integer source is a
  structured non-iterable rejection.
- The item pattern is irrefutable. The source expression is evaluated once.
- A borrowed slice/array source has the corresponding access authority; an owned
  array source is owned and readable. Each iteration's item loan must be the only
  one for that indexed element.

#### Concrete transition

Ranges use the half-open index/end form. Collection sources compute the length
once through the `len` intrinsic, bind an index local at zero, test
`index < length`, then execute the body. For shared/exclusive sources the item is
a shared/exclusive reference to the indexed element; for owned arrays and inline
arrays the item is an element move out of the indexed place. The body is a scope:
the item loan or moved item is cleaned/ended before the increment, so the next
iteration starts with no live item loan. Compiler-created body temporaries,
including reused call destinations, belong to that scope and are cleared or
cleaned on the backedge and on every `break`/`continue` exit. `break` jumps to
exit cleanup, `continue` jumps to the increment, and the final increment does not
execute a body. `single_bytes` is an ordinary loop over this path.

#### Abstract transition

The source length and index are ordinary integer locals. A borrowed loop adds
the item loan over the aggregate base and restores base access when the item
scope ends; the prepared loop roles are reused on the backedge. An owned loop
uses the prepared element-child slots for constant indices and one fixed cursor
role for the dynamic loop index. Distinct constant children are accepted;
ordinary repeated dynamic moves are rejected unless the keys are constant-proven
distinct. Exit cleanup ends the source/item facts exactly as the concrete scope
does, and coverage masks for fixed group roles normalize across the loop.

#### Footprint

Source slot and its element family, length/index/condition locals, item
reference or moved-item slot, item loan role, and cleanup edges for the body
scope and loop exit.

#### Local simulation argument

The concrete loop always executes the body only for indices below the cached
length, so the abstract may-abort-free iteration and the exit cleanup cover every
concrete iteration. Borrowed item loans are installed and ended where the
concrete scope ends them; the abstract base is not left suspended across the
backedge. Fixed temporary roles are reset at the same iteration boundary, so a
stale call destination cannot leak into the next iteration. Constant-index
extraction names the exact concrete child. Dynamic
distinctness is conservative: unless the index is constant-proven distinct, the
static rule rejects a second ordinary dynamic move instead of assuming
non-aliasing. The loop roles are fixed per point, so iteration count cannot grow
abstract identities.

#### Tests

`for_range_lowering::range_for_lowers_to_condition_body_increment_and_exit_blocks`,
`iteration_lowering::shared_slice_iteration_lends_indexed_element_references`,
`iteration_lowering::exclusive_slice_iteration_lends_indexed_element_references`,
`iteration_lowering::owned_array_iteration_moves_indexed_elements`,
`iteration_lowering::empty_slice_and_owned_array_iterate_zero_times`,
`iteration_lowering::break_and_continue_end_the_item_loan_each_iteration`,
`iteration_lowering::nested_slice_loops_produce_the_cartesian_sum`,
`iteration_lowering::non_iterable_source_is_rejected`,
`iteration_lowering::shared_and_exclusive_slice_loops_check_and_run`,
`iteration_lowering::owned_array_loop_checks_and_runs`,
`owned_iteration_analysis::owned_array_loop_sum_checks_and_runs`,
`owned_iteration_analysis::tuple_item_pattern_destructures_owned_elements`,
`owned_iteration_analysis::empty_owned_array_loop_checks_and_runs_zero_times`,
`owned_iteration_analysis::early_break_ends_owned_iteration`,
`owned_iteration_analysis::exclusive_slice_loop_writes_check_and_restore_the_base`,
`owned_iteration_analysis::same_index_double_move_is_rejected_statically`,
`generator_analysis::for_over_mutable_generator_sums_and_cleans_each_item`,
`runtime_byte_views_and_argv::reused_compiler_temporary_call_destinations_are_cleared_in_loops`,
`lowering_places_and_calls::loop_call_temporaries_are_reset_without_overwriting_user_destinations`,
corpus `valid_run/for_range`, `valid/for_loop` (now valid).

### slice `split_at` and `recombine_slices`

Status: implemented for the concrete runtime with prepared same-source/separate
facts and fixed group-role coverage masks where they are known; exact source
identity, order, adjacency, and coverage remain runtime-authoritative. Milestone
owner: M5. Rule IDs: `S11-SLICE-01`, `S11-SLICE-02`, `D06c`, `D06d`.
Contract ID: `TR-SLICE-SPLIT-RECOMBINE`.

#### Preconditions

- `split_at` receives one exclusive sequence view and an index. The index must
  be within `0..=len`; a larger index aborts with a bounds failure.
- `recombine_slices` receives two exclusive sequence views. Both descriptor
  slots must be available for transfer and hold distinct loans. The runtime
  checks whether the views can be joined.

#### Concrete transition

`split_at` consumes the input reference. It creates two exclusive child loans
over the ordered prefix and suffix cell ranges, with the same source-slot
identity and with the input loans as parents. Empty halves use a stable fresh
handle cell but retain the same source-slot identity. The input holder then
ends; child loans keep the parent records alive.

`recombine_slices` validates source allocation identity, source-cell sequence
equality, offset adjacency (`a.start + a.len == b.start`), range bounds,
concatenation equality with the returned source range, disjoint loans, and no
live child loan. Failure constructs `Err((a, b))` with the original reference
values, holders, and loans unchanged. Success creates one new exclusive loan
over the union, with the two input loans as parents, then ends both input
holders. The returned view is the concatenated ordered range and reuses the
source-slot identity. No element cell is read, moved, copied, or rewritten.

#### Abstract transition

`split_at` consumes the input reference slot and installs two exclusive result
loans with the fixed reserved roles for the call site. It removes the source
target's direct `CanRead`/`CanWrite` facts, retains `Full`/`Owns`, and records
`SameSource` plus `Separate` on the two extracted result slots. One prefix/suffix
role pair is reserved per call site and reused on loop backedges, so no abstract
identity grows per iteration; `single_bytes` depends on this fixed-role shape.
An invalid `split_at` index is a concrete abort and is covered by `may_abort`;
an invalid recombination returns the explicit `Err((a, b))` payload rather than
aborting or inventing a `LayoutError`.

`recombine_slices` consumes both descriptors. The success result retains both
loans. The error result returns each loan to the tuple field for its original
argument. A surviving child still suspends its parent. The runtime checks
source identity, order, adjacency, coverage, and child loans.

#### Footprint

The source element cells, the two reference descriptors and their loans, the
result/payload cells, and the source allocation lifetime. Recombination does not
write any source element cell or move the source allocation.

#### Local simulation argument

The concrete source-slot sequence is the abstract source identity at the prepared
level. A successful split produces exactly the ordered prefix/suffix ranges that
the static transfer represents as same-source and separate. A successful
recombination requires the same sequence and adjacent offsets, so the returned
union is exactly the source range `a..b`; the merged loan's target is the union
of the two input targets and cannot overlap either surviving range. On any
failed validation the original references are returned before their loans end,
which preserves the abstract holder/authority facts. A live child forces the
runtime to return both original views. Because the two split outputs own
disjoint targets, a shared reborrow of either half adds only a shared holder over
that child and does not touch the other child's loan; each shared reborrow ends
at its use or scope, so both halves can be printed or read independently.

#### Tests

`slice_recombine::prelude_registers_recombine_slices_with_deterministic_metadata`,
`slice_recombine::split_then_recombine_recovers_the_full_slice_contents`,
`slice_recombine::recombined_view_can_be_split_again`,
`slice_recombine::swapped_order_returns_the_original_views_unchanged`,
`slice_recombine::disjoint_views_from_different_sources_return_err`,
`slice_recombine::gap_in_source_coverage_returns_err`,
`slice_recombine::live_child_loan_blocks_recombination`,
`slice_recombine::halves_stored_in_an_array_keep_their_source_identity`,
`slice_recombine::invalid_recombination_does_not_lose_source_authority`,
`slice_recombine::recombination_is_deterministic`,
`slice_split::split_at_prefix_and_suffix_have_exact_lengths_contents_and_independent_use`,
`slice_split::split_at_zero_and_len_keep_empty_half_metadata`,
`slice_split::dropping_one_half_then_the_other_restores_source_reborrow`,
`slice_split::both_half_borrows_are_allowed_but_source_reborrow_and_move_are_rejected`,
`slice_split::split_at_bounds_failure_is_deterministic`,
`analysis_element_holes::shared_prints_of_disjoint_exclusive_halves_do_not_retain_loans`.

### `single_bytes` loop (M5)

Status: implemented for the fixed one-byte split loop; fixed group-role coverage
masks are normalized where known, while general source-indexed rewriting beyond
the prepared roles is not claimed. Milestone owner: M5. Rule IDs:
`S11-LOOP-01`, `D06c`, `D10`. Contract ID: `TR-SPLIT-SINGLE-BYTE`.

#### Preconditions

- The `single_bytes` body takes an exclusive byte-slice view, moves it into a
  remaining-view binding, and loops while `len(&*remaining) != 0`.
- Each iteration calls `split_at(move remaining, 1)`, reassigns `remaining` to
  the suffix, and pushes the one-byte prefix into an owned array of exclusive
  byte views.
- The source view and each split result obey the ordinary exclusive-loan and
  array-push checks; no element is copied or moved by splitting.

#### Concrete transition

For a three-byte input the loop executes three times. Each `split_at` consumes
the current remaining view, yields a one-byte prefix and the ordered suffix, and
the prefix is pushed while the suffix becomes the next remaining view. The loop
ends when the remaining view is empty and returns three exclusive one-byte views
whose targets are distinct source cells. The source view is not copied, moved,
or rewritten.

#### Abstract transition

`split_at` consumes its input reference slot on every iteration and installs the
same fixed prefix/suffix role pair reserved for that call site. Because the roles
are fixed per program point, the backedge does not allocate new loan identities
and the analysis converges below the item bound. The result array's element
package receives the pushed prefix views; the suffix view is the next remaining
input. Source/separation facts use the prepared fixed roles: the rule does not
prove that the three ranges partition the source and does not claim general
source-indexed rewriting beyond those roles, so the concrete source/order checks
remain authoritative.

#### Footprint

The source slice view and its element cells, the remaining-view slot, the fixed
prefix/suffix loan roles, the prefix/suffix result slots, the parts array and its
element package, and the loop index/condition locals.

#### Local simulation argument

Each concrete iteration is one split plus one push, exactly matching the abstract
consume-install-push sequence. The fixed split roles cover the concrete child
loans without growing abstract state, and the empty remaining view ends the
loop. The runtime independently validates one-byte lengths, distinct target
cells, and source order. Fixed group-role coverage masks are normalized where
known; exact source/order validation remains a runtime obligation, and general
source-indexed rewriting beyond the prepared roles is not claimed.

#### Tests

`slice_split::single_bytes_checks_runs_and_reuses_fixed_split_roles`.

### array construction and `len`/`push`/`remove`/`clear`

Status: implemented for the concrete runtime and prepared child analysis, with
whole-region cleanup. Milestone owner: M5. Rule IDs: `S11-ARR-01`, `D06a`,
`D06b`. Contract ID: `TR-ARRAY-INTRINSICS`.

#### Preconditions

- `array<T>()` has a vacant destination and a known element type.
- `push`, `remove`, and `clear` take an exclusive borrow of an owned
  `Array<T>`, not a slice view. `remove` takes an integer index and a vacant
  result destination.
- Growth/removal must not relocate an element cell required by a surviving
  loan. `clear` must not destroy an element required by an external loan.

#### Concrete transition

`array` creates an empty handle and a fresh `ArrayBacking`. If capacity is
available, `push` appends the item in the existing backing. A full array grows
to twice its capacity, starting at one for an empty backing. Growth checks
relocation loans, moves present elements, releases the old backing, and records
`ArrayGrowth`. `remove` aborts when `index >= len`, relocates the removed
element to the destination, shifts survivors left in the same backing, marks the
last cell dead, and records `ArrayRemoval`. `clear` cleans every present element
in place, leaves an empty element list on the retained backing, and records
`ArrayClear`. `len` reads the sequence length from an array, slice, or view.
Every intrinsic ends its argument borrow before returning.

#### Abstract transition

`array` takes no arguments and installs a full writable owner. `len` accepts a
shared reference, ends the incoming reference loan, and defines a full result.
`push` requires an exclusive reference plus a full item, transfers the item's
holder facts to the array, consumes the item slot, and leaves the array
full/owned; it may abort. `remove` reserves a full result slot and
conservatively duplicates the aggregate element package onto it, leaving
survivors on the array; it may abort. `clear` releases array-held loans, removes
facts attached to the array package, keeps other holders' surviving loans, and
leaves the array full/owned. Stale per-element facts are discarded
conservatively after growth or removal.

#### Footprint

Array handle slot and backing allocation, element cells and their present
values, relocation/loan requirements, destination slot, and the array
intrinsic's `may_abort` flag.

#### Local simulation argument

Concrete growth/removal relocation checks are covered by the abstract live-loan
requirements; a blocked concrete relocation is never accepted by the abstract
rule. `clear` uses whole-region cleanup and only removes facts whose concrete
elements and internal loans it actually ends, while external survivors remain.
Growth and removal conservatively discard stale index-specific facts; valid
independent index operations remain accepted through live element children.
Removal while a sibling element loan is live is deliberately rejected, matching
the runtime's exclusive-access conflict. A moved element hole can be refilled by
a later store to the same child.

#### Tests

`array_runtime::array_intrinsic_creates_an_empty_owned_array`,
`array_runtime::push_growth_relocates_and_rejects_surviving_element_loans`,
`array_runtime::remove_shifts_left_and_returns_the_removed_element`,
`array_runtime::clear_destroys_elements_and_retains_the_backing_allocation`,
`array_runtime::len_reports_slice_length_from_reference_metadata`,
`array_runtime::moving_an_array_handle_preserves_backing_element_addresses`,
`array_analysis::array_intrinsic_push_and_len_check`,
`array_analysis::remove_returns_a_usable_element_and_clear_keeps_the_array_full`,
`array_analysis::push_without_write_authority_is_rejected`,
`array_analysis::clear_with_an_external_element_loan_is_rejected`,
`analysis_loops_closures_vacancy::owned_array_elements_can_be_reinitialized_after_a_move`,
`analysis_false_rejects::moved_and_double_dropped_storage_stays_rejected`,
`analysis_callable_never_and_resume::documented_conservatism_stays_rejected_because_the_runtime_rejects_it`,
corpus `valid_run/array_intrinsics`.

### array element holes across call boundaries (final audit)

Status: implemented. Milestone owner: M2/M5. Rule IDs: `S3-VALUE-01`,
`S11-ARR-01`. Contract ID: `TR-ARRAY-HOLES`.

#### Preconditions

- A move from an indexed element leaves a prepared constant child or dynamic
  family member vacant.
- A helper receives `&mut Array<T>` and may return with that hole, or a returned
  `Array<T>` may carry a hole selected by its return path.
- `len` consumes only the length metadata of a shared sequence view. A read or
  removal of an element still requires that element to be present.

#### Concrete transition

A helper moving an element out leaves the same vacant slot in the caller's
array. Returning an array preserves each element cell's present/vacant state, so
the restoring return path exposes the element and the non-restoring path exposes
the hole. `len` reads the sequence length without touching an element cell.
`push` relocates present elements and appends; removal of a present element
returns it and shifts survivors; reading or removing the vacant element reaches
the vacant-element failure.

#### Abstract transition

The boundary exit map and returned-array replacement carry the hole fact to the
caller, including a conditional hole joined as may-be-vacant rather than full.
`len` requires no element `Full` fact and defines a full length result. A read or
`remove` of the still-vacant child is `Bad`. Push, clear, or removal of a
different element resets stale per-element facts conservatively without
resurrecting the hole.

#### Footprint

The exclusive helper parameter or returned array, the element child/family
facts, the sequence length metadata, and the destination slot.

#### Local simulation argument

Every boundary move vacates the same concrete cell that the abstract hole names;
the exit map does not restore it unless the restoring path actually ran. A
conditional restore therefore produces a may-be-vacant join, and only a selected
restoring path may read. `len` touches length metadata only, so allowing it over a
hole never reads a vacant cell. Push, clear, or removal of a different element
does not resurrect the hole, while a read or removal of the vacant child fails
concretely and is `Bad` abstractly.

#### Tests

`analysis_element_holes::helper_element_holes_reach_the_caller_and_can_be_repaired`,
`analysis_element_holes::helper_element_holes_stay_rejected_when_read_directly`,
`analysis_element_holes::returned_array_hole_conditional_restore_is_selected_by_the_call`,
`analysis_element_holes::a_hole_survives_push_and_len_only_observes_the_length`,
`analysis_loops_closures_vacancy::owned_array_elements_can_be_reinitialized_after_a_move`,
`runtime_box_payload_restore::array_element_holes_remain_reinitializable_after_a_move`.

### intrinsic registry dispatch and I/O (`print`, `print_i64`, `parse_i64`, `abort`)

Status: implemented for the supported intrinsic set, including registry-driven
runtime dispatch. Milestone owner: M2/M5. Rule IDs: `S11-IO-01`, `S8-ABORT-01`,
`D02`, `D05`. Contract ID: `TR-INTRINSIC-IO`.

#### Preconditions

- The MIR target is `CallTarget::Intrinsic(IntrinsicId)` for a registered
  intrinsic; arguments match the frozen prelude signature.
- The runtime program carries the registry map built from the collected
  definitions. Directly constructed programs without a map use the deterministic
  registry ordinal, never a name or value-type heuristic.
- `print` accepts a shared `u8` slice or byte-string constant; `print_i64`
  accepts `i64`; `parse_i64` accepts a shared byte sequence; `abort` has result
  `never`.

#### Concrete transition

Dispatch selects the operation exclusively from the `IntrinsicId` registry kind.
`print` emits exact bytes with no added newline; `print_i64` emits canonical
decimal; `abort` ends execution with exit 3 and no source cleanup. `parse_i64`
consumes the entire byte string and accepts an optional ASCII `+`/`-` followed
by one or more ASCII digits. Empty, sign-only, non-digit, whitespace, and
out-of-`i64`-range inputs return `Err(ParseError::Invalid)`; valid input returns
`Ok(i64)`. Parse failure never aborts. The result variant layout comes from the
installed prelude definitions, and CLI `run` attaches both registry and prelude
metadata.

#### Abstract transition

Analysis maps the registry kind to its intrinsic transfer; it does not infer
behavior from argument or destination types. `print`/`print_i64` consume their
arguments without leaving a hidden input loan. `parse_i64` ends the shared
argument loan and defines a full result; its defined `Err` path adds no abort.
`abort` produces `MayAbort` with no successor. Unsupported or deferred intrinsic
kinds are a structured unsupported result, never success.

#### Footprint

Argument destinations, output bytes (concrete), `may_abort` for `abort`, and the
result slot for `parse_i64`. No family/coverage data.

#### Local simulation argument

The supported argument shapes have no hidden loan, so consuming them abstractly
matches concrete access. For `parse_i64`, every concrete Ok/Err outcome writes
one full result, so the abstract full-result rule covers both variants and the
concrete parser never aborts. Output is not a resource fact; tests assert exact
bytes, exit behavior, and determinism rather than modeling the output stream.

#### Tests

`print_and_abort::print_emits_exact_bytes_without_a_newline`,
`print_and_abort::combined_print_and_print_i64_keep_source_order`,
`print_and_abort::print_i64_uses_canonical_decimal_for_negative_and_minimum_values`,
`print_and_abort::abort_returns_exit_three_without_source_cleanup`,
`analysis_loans_and_dispatch::intrinsic_kind_registry_covers_every_registered_name`,
`analysis_loans_and_dispatch::print_and_abort_are_dispatched_by_intrinsic_id`,
`intrinsic_dispatch_runtime::print_and_print_i64_dispatch_by_id_not_destination_shape`,
`intrinsic_dispatch_runtime::explicit_registry_kind_wins_over_prelude_ordinal`,
`intrinsic_dispatch_runtime::unregistered_and_deferred_intrinsic_ids_are_structured_unsupported`,
`intrinsic_dispatch_runtime::source_level_parse_i64_runs_through_the_driver`,
`intrinsic_dispatch_runtime::cli_parse_i64_ok_and_err_paths_print_and_exit_zero`,
`intrinsic_dispatch_runtime::cli_parse_i64_out_of_range_invalid_and_empty_are_err`,
`array_runtime::parse_i64_is_exact_and_returns_an_ordinary_result`,
`array_runtime::parse_i64_range_failure_is_err_not_abort`,
corpus `valid/parse_i64_ok`, `valid/parse_i64_err`, `valid_run/print_hello`,
`valid_run/print_escapes`, `valid_run/print_combined`.

### cleanup and whole-region destruction (M1/M2/M6)

Status: implemented for drop/return/abort/loop-exit cleanup requests and for
whole-region destruction of Box and array values. A standalone `Cleanup`
operation with a prepared set is transferred normally; a missing set is a
structured unsupported result. Milestone owner: M1/M6. Rule ID:
`S3-DROP-01`. Contract ID: `TR-CLEANUP`.

#### Preconditions

- A lowered cleanup edge is attached to a scope exit, return, break/continue, or
  explicit drop, or is a direct `Cleanup` operation naming a prepared set.
- Whole-region roots either name independently orderable children or a region
  whose survivors have been checked against every destroyed root.

#### Concrete transition

Present components are cleaned child-first in deterministic order; already
vacant components are skipped; abort takes no cleanup edge. A whole-region root
destroys its complete region, including Box payloads and array element spans,
and rejects an external survivor before destroying anything.

#### Abstract transition

Each cleanup request applies the whole-region rule to its prepared roots, ends
only the internal dependencies it pays for, and leaves external survivors
tracked. The standalone `Cleanup { .. }` operation consumes its prepared set;
an unknown set is a structured `Unsupported` result rather than a fabricated
safe state.

#### Footprint

The cleanup set's target regions, their child slots, and their internal
loans/permissions. External holders are read, never consumed.

#### Local simulation argument

Cleanup edges are emitted at the same places as concrete cleanup requests.
Prepared roots cover the same region the concrete operation destroys; a
survivor nested in a destroyed root is rejected before any concrete cleanup
runs. Whole-region and frame cleanup therefore share one local rule, and the
ordering itself is deterministic rather than inferred from declaration order.

#### Tests

`transfers::internal_borrow_cleanup_allows_the_owner_to_move`,
`transfers::child_reborrow_ends_child_first_and_restores_parent_access`,
`concrete_resources::internal_address_requirement_blocks_move_until_cleanup`,
`runtime_execution::source_partial_record_move_then_drop_cleans_only_present_fields`,
`cleanup_regions::prepared_cleanup_sets_expose_block_roots_and_surviving_return`,
`cleanup_regions::block_cleanup_preserves_the_return_value_and_destroys_only_scope_roots`,
`cleanup_regions::partial_record_cleanup_destroys_only_present_components`,
`cleanup_regions::array_whole_region_cleanup_rejects_a_surviving_external_loan`,
`cleanup_regions::box_whole_region_cleanup_releases_payload_and_rejects_external_loan`,
`cleanup_regions::nested_aggregate_cleanup_destroys_children_before_parents`,
corpus `valid/early_return_cleanup`.

## Implemented: partitions, tags, and implementation labels (M4)

Status: implemented for prepared variant and implementation carriers.
Milestone owner: M4. Rule IDs: `S6-MATCH-01`, `REG-CORR`, `S9-CAP-02`,
`S9-RET-01`. Contract ID: `TR-PARTITION-TAG`.

#### Preconditions

- Preparation fixes each observation position and its finite label set:
  `Inactive` followed by every prepared variant, or the implementation labels
  for a callable carrier.
- Partition keys are positional for prepared carriers. A short or foreign key is
  read as `Inactive` at missing positions rather than claiming a variant.

#### Concrete transition

A match examines the current enum tag. A callable dispatch examines the current
implementation. Overwrite, move, copy, and drop either transport the carrier's
current value or leave the destination without a stale tag. A runtime mutation
observed by a later match is visible immediately.

#### Abstract transition

`SwitchTag` filters known-tag entries and joins unknown entries into the
`Inactive` alternative. Installation of a `Result` label writes the callee
`Ok`/`Err` variant at the caller destination position. Move/copy transport the
carrier key; overwrite/drop forget old destination labels. An ambiguous callable
slot with zero or multiple implementations is a structured unsupported result,
never an arbitrary choice.

#### Footprint

Partition-key positions for prepared carriers, the carrier slot, and the context
status. No storage or loan fact is created by partitioning itself.

#### Local simulation argument

The concrete tag or implementation is always one of the prepared finite labels.
Filtering keeps the matching concrete branch and conservatively joins the
unknown branch. Because keys are positional, a label at position `i` cannot be
misread as a different carrier. Dropping or overwriting a carrier removes its
old labels, so a stale tag cannot be resurrected.

#### Tests

`partition_labels::result_match_selects_the_current_tag`,
`partition_labels::receiver_mutation_after_match_is_visible_on_rematch`,
`partition_labels::overwrite_joins_away_the_old_destination_tag`,
`partition_labels::move_copy_and_drop_transport_or_forget_carrier_labels`,
`partition_labels::switch_tag_filters_known_tags_and_duplicates_unknown_entries`,
`partition_labels::positions_and_keys_are_deterministic_and_stay_within_limits`,
`closure_analysis::ambiguous_callable_implementations_are_structurally_unsupported`.

## Implemented: vacancy call contract (M4)

Status: implemented for explicit error-path vacancy and explicit repair of
forwarded vacancy. Milestone owner: M4. Rule IDs: `S8-VAC-01`, `S8-VAC-02`,
`REG-BOUND`. Contract ID: `TR-VACANCY`.

#### Preconditions

- The callee parameter is declared vacancy-permitting and returns `Result`.
- The caller marks exactly that argument position `vacant`.
- Entry and every `Ok` return require a fully initialized target.

#### Concrete transition

On `Ok`, the target is restored and initialized. On `Err`, only targets reached
through an explicitly vacant argument may remain vacant; the caller may then
reinitialize them. An ordinary reference target stays initialized on both paths.
Executing the operation with an unmarked argument for a vacancy-permitting
parameter, or a marker for a non-permitting parameter, is rejected.

#### Abstract transition

Entry and `Ok` retain the ordinary `Full` obligation. On the marked `Err` path,
a target that came only from an explicit vacant argument may be reported
`Vacant`. Targets that also came from an ordinary argument remain `Full`.
Forwarding a vacant component through a field or target of an ordinary
exclusive reference does not weaken the enclosing reference's contract: the
enclosing function must explicitly restore the component before its ordinary
loan ends. Forwarding through `?` without repair is rejected at the forwarding
site. Ignoring a vacancy-permitting result loses the initialization guarantee.

#### Footprint

The caller target slots named by the call mapping, the callee exit label, and
the `Full`/`Vacant` must facts. Ordinary ancestor obligations are never deleted
by the vacancy rule.

#### Local simulation argument

The concrete call either returns `Ok` with the target initialized or returns
`Err` where only the explicitly marked path may be vacant. The abstract rule
allows `Vacant` only on that `Err` label and only for targets whose enclosing
ordinary obligation is repaired before the loan ends. A `?` forward without a
repair leaves the ordinary target vacant and is rejected, so the rule does not
accept an ordinary-reference path that is concretely vacant.

#### Tests

`vacancy_contracts::vacant_parameter_accepts_an_explicit_marker_and_restores_on_error`,
`vacancy_contracts::vacant_parameter_ok_requires_full_and_err_may_be_vacant`,
`vacancy_contracts::vacancy_marker_requires_a_vacancy_permitting_parameter`,
`vacancy_contracts::ordinary_reference_leaving_vacancy_on_error_is_rejected`,
`vacancy_contracts::forwarding_vacancy_through_an_ordinary_reference_is_rejected`,
`vacancy_contracts::ignoring_a_vacancy_permitting_call_loses_initialization`,
`vacancy_forwarding::explicit_repair_forward_through_ordinary_mut_parameter_is_accepted`,
`vacancy_forwarding::explicit_repair_field_forward_through_ordinary_self_is_accepted`,
`vacancy_forwarding::try_forward_through_ordinary_mut_parameter_is_rejected_at_the_forwarding_site`,
`vacancy_forwarding::callable_transform_forward_with_explicit_repair_is_accepted`,
`call_boundaries::exclusive_parameter_that_leaves_target_vacant_is_rejected`.

## Implemented: closure environment and callable dispatch (M4)

Status: implemented for closure environments and prepared heterogeneous
callable families. Milestone owner: M4. Rule IDs: `S9-CAP-01`, `S9-CAP-02`,
`S9-RET-01`, `REG-CALL`. Contract ID: `TR-CLOSURE-ENV`.

#### Preconditions

- A closure value carries a hidden exclusive `CallableEnvironment` package and
  one or more prepared implementation labels at its callable slot.
- Capture fields form a positional K-schema: explicit captures keep written
  order and implicit captures follow first resolved use. Each position has an
  independent slot, storage footprint, allocation role, and selection role.
- A constant callable selection names one prepared implementation; a dynamic
  selection may name any prepared implementation in the finite family.

#### Concrete transition

Construction initializes capture fields in order without executing the body.
Invocation passes the environment, applies field-by-field moves/reads/borrows,
and returns the updated environment. A consumed capture is absent on the second
call and causes a resource violation. Dropping the closure cleans present
fields. Moving a callable value moves the environment package.

#### Abstract transition

Construction installs the implementation facts and the environment field
facts. A callable call requires at least one prepared implementation; zero
implementations or an unresolved ambiguity are structured unsupported. A
constant selection dispatches exactly the selected prepared implementation; a
dynamic selection joins every possible implementation in the family, including
per-element capture consumption. The call maps caller fields to callee
environment fields, consumes the hidden environment loan, and restores fields on
exit. A field moved on a call is removed from the caller environment, so a later
call reading it is `Bad`. `apply_callable_exit` maps callee fields back without
duplicating loans.

#### Footprint

Callable slot, environment slot and field slots, field storage/allocation roles,
capture loans, result/destination slots, and the caller continuation.

#### Local simulation argument

Concrete fields are initialized and moved one at a time, exactly matching the
positional prepared field slots. A constant callable selection requires the same
prepared implementation that concrete dispatch selects. A dynamic selection
joins every possible prepared implementation, so it cannot silently omit an
alternative body. Consumed fields are removed on the caller side, which covers
the concrete absence on a second call. Zero or ambiguous dispatch is rejected
rather than guessed.

#### Tests

`closure_analysis::simple_closure_calls_are_accepted_and_execute`,
`closure_analysis::consumed_capture_second_call_is_rejected`,
`closure_analysis::capture_loans_are_tracked_across_calls`,
`closure_analysis::generic_closure_dispatch_uses_construction_type_arguments`,
`closure_runtime::captured_offset_produces_twelve_and_thirteen`,
`closure_runtime::mutable_capture_persists_across_calls`,
`closure_runtime::consumed_capture_second_call_is_a_resource_violation`,
`closure_runtime::dropping_a_closure_cleans_present_fields_then_vacates`,
`callable_families::constant_index_selects_only_the_selected_implementation`,
`callable_families::dynamic_index_joins_all_family_implementations`,
`callable_families::consumed_capture_does_not_vacate_a_sibling_element`,
`callable_families::callable_parameter_uses_separate_contexts_per_implementation`,
`callable_families::unknown_callable_is_structured_unsupported_not_bad`.

## Implemented: generator frame constructor, state-partitioned resume, and movement (M6)

Status: implemented for the supported generator body subset and caller-visible
frame contracts. Each caller frame value is partitioned by static frame states;
resume transitions between named states instead of joining every `Some`/`None`
alternative. The concrete interpreter remains authoritative for body execution
and runtime frame state. Milestone owner: M6.
Rule IDs: `S10-GEN-01`, `S10-YIELD-01`, `S10-MOVE-01`, `D03`, `REG-FRAME`.
Contract IDs: `TR-GENERATOR-FRAME` (construction and caller summary),
`TR-FRAME-RESUME`, `TR-FRAME-MOVE`.

#### Preconditions

- A generator constructor has a prepared generator body, frame layout, and one
  reserved persistent internal loan. Each resume site has a reserved
  yielded-child loan role, and the destination has room for `Option<Y>`.
- Every caller frame slot has a fixed `FrameValueSchema` position labeled
  `Inactive`, `Initial` (state 0), the unique `Suspend` yield states, and
  `Completed`. `Completed` is the first positive state not named by a `Suspend`;
  an early `return` may allocate it before a later source yield.
- The resume frame place must resolve to exactly one target: a direct frame slot,
  a boxed payload child slot, or one reference target. Zero targets for a
  non-direct frame or more than one target is structured unsupported rather than
  a guessed state.
- Resume uses the prepared mutable receiver (an owned inline frame, boxed
  payload, or uniquely resolved reborrow) and rejects a surviving yielded child
  loan targeting the frame storage. A detached yielded item is a per-resume child
  loan held by the destination and stays live until ended.

#### Concrete transition

Construction creates the frame in `Initial` and installs the persistent internal
loan without executing body operations; no suspension-derived self-loan exists
at that point. Resume from `Initial` or a yield state runs the body until the
next `yield` or completion. A yield returns `Some(item)` in that yield state;
completion returns `None`, cleans active frame locals once, and records
completion. A later resume on the completed frame returns `None` again with no
repeated cleanup and no new loan.

Each constructor call creates a distinct frame instance, so frames from the same
generator body never share state. Frames stored in an array keep per-element
state: resuming one element does not advance its siblings. Pushing an
external-lender sibling is allowed when it does not relocate a suspended frame;
moving the array handle preserves a suspended frame payload, while growth that
would relocate a suspended self-borrowing frame is rejected.

A `scratch_mut`-style state saves or reborrows an exclusive reference into a frame
local, so it is a self-borrow. Moving the inline frame while suspended in that
state is rejected even after the yielded item is dropped; completion releases the
state's loans and permits movement. An `each_mut`-style state lends only caller
storage and does not make the frame address-sensitive, so an inline frame can
move between its yields while the yielded item is still live. External-yield
loans do not pin inline relocation unless they target frame cells. A `Box` handle move
relocates only the handle cell, leaving the heap payload at its address, so a
suspended self-borrowing frame's handle may move. Unboxing relocates the payload:
it is rejected while a self-borrowing state is suspended and permitted for an
external-lender state or a completed frame. A yielded reference into frame
storage pins the frame address only while that item survives; a yielded reference
into caller storage keeps the caller target and does not pin the frame.

#### Abstract transition

Construction installs `Full`, `Owns`, read/write access, and the persistent
internal loan held by the frame slot, then installs the `Initial` label. The
internal loan need not target the frame root and installs no suspension loan.

Resume reads the current label and computes static transitions from that state's
continuation: traverse `Goto`/`Branch`/`SwitchTag`/call continuations, stop at
each `Suspend` and record its state, and mark `Return`/`CompleteGenerator` as
completion. From `Initial` traversal starts at the body entry; from a yield state
it starts at that `Suspend` continuation.

For each reachable successor yield state, the `Some` partition projects that
state's body frame facts. Body-local saved/self-borrows stay children of the
persistent internal loan, external targets stay external, the yielded item's own
child loans are removed from the persistent summary, and the per-resume yielded
loan is held by the destination with the internal loan as parent. Successor
labels are distinct per yield state; exits naming the same state are joined only
within that state.

For a finite generator, preparation can prove the order of repeated yields by
following known scalar branch conditions. Each occurrence then has a distinct
frame label and uses the suspension summary of its MIR yield site. This
refinement tracks up to 32 yields and examines up to 4096 MIR steps. An unknown
branch or exhausted budget selects the ordinary static transitions.

The `None` transition is produced only when the state can complete or the frame
is already `Completed`. On first completion, merge the body completion state.
Release the frame and its local loan holders, including parameters. Loans with
a surviving external holder remain live. Install the completion must-facts,
record `FrameCompleted`, and restore read/write access. If already completed,
no cleanup or new loan is performed; `FrameCompleted` and access are reasserted.

Resume while a yielded child loan still targets the frame (other than the
persistent internal loan or current receiver) is `Bad`. Movement checks
`need-address` requirements over the moved footprint: for a suspended inline
frame, self-held loans targeting its own slots or storage subtree are not exempt
unless the state has `can_write` or `FrameCompleted`; loans targeting external
caller storage are exempt, including a live yielded item into caller storage.
Box handle movement exempts the payload/self loans because the payload does not
move, while an ordinary borrow still pins the handle. Unboxing uses the payload
footprint and therefore blocks on a suspended self-borrow.

#### Footprint

Frame slot, inline child slots and storage roles, allocation roles, persistent
internal loan, per-resume yielded loan and destination, receiver/reborrow slot,
frame-state partition position, and `FrameCompleted`.

#### Local simulation argument

Each concrete resume follows the static state transition the analysis partitions.
The state projection preserves the distinction between a saved self-borrow into
frame storage and an external caller loan, so an address requirement blocks
inline relocation only while the self-borrowing state is suspended. Loans that
target only external caller storage do not pin inline relocation, even while a
yielded item into that storage is live. Box handle movement leaves the heap
payload stable; unboxing moves the payload and follows its address checks.
Completion cleanup is matched once, while repeated resume on a completed frame
adds no cleanup or loan. Per-instance identity and per-element array state keep
two frames from the same body independent, and array relocation follows the
moved frame footprint rather than the array handle alone.

Proof limitations: this is a local simulation argument backed by tests, not a
machine-checked whole-frame preservation proof. Unknown or ambiguous frame-target
resolution is structured unsupported. Dynamic-index distinctness, callable
dispatch ambiguity, and matrix exact layout/membership remain conservative or
runtime-authoritative and are outside this contract.

#### Tests

`generator_mobility_precision::scratch_internal_borrow_blocks_inline_movement_after_item_drop`,
`generator_mobility_precision::scratch_box_handle_move_and_unbox_follow_payload_addresses`,
`generator_mobility_precision::scratch_completed_inline_frame_moves_and_runs`,
`generator_mobility_precision::external_lender_only_frame_moves_between_yields`,
`generator_mobility_precision::external_lender_box_handle_and_unbox_are_allowed_while_suspended`,
`generator_mobility_precision::mixed_generator_moves_in_states_without_a_self_borrow`,
`generator_mobility_precision::mixed_generator_rejects_a_move_from_the_self_borrowing_yield_state`,
`generator_mobility_precision::mixed_generator_completion_cleanup_is_observable_once`,
`generator_mobility_precision::generator_mobility_analysis_is_deterministic_and_limited`,
`generator_mobility_precision::external_yield_allows_the_suspended_move_while_the_item_is_live`,
`generator_mobility_precision::external_yield_allows_reentry_after_the_item_is_dropped`,
`generator_mobility_precision::early_return_before_a_later_yield_completes_once`,
`generator_analysis::explicit_match_resume_accepts_some_and_none_paths`,
`generator_analysis::resuming_while_a_yielded_item_survives_is_rejected`,
`generator_analysis::moving_a_suspended_frame_inline_is_rejected_by_the_internal_loan`,
`generator_analysis::moving_a_box_handle_is_accepted`,
`generator_runtime::counter_yields_zero_one_two_then_none_twice`,
`generator_runtime::ending_a_yielded_loan_restores_internal_access_and_allows_resume`,
`generator_runtime::resuming_with_a_surviving_yielded_loan_is_a_resource_violation`,
`generator_runtime::boxed_frame_unboxing_succeeds_after_completion_and_cleans_once`,
`analysis_false_rejects::interleaved_sibling_frames_from_one_body_are_distinct`,
`analysis_false_rejects::frames_in_owned_arrays_resume_twice_and_push_siblings`,
`analysis_callable_never_and_resume::generator_growth_and_reentry_with_a_live_child_are_rejected`,
`generator_runtime::moving_an_array_handle_preserves_a_suspended_frame_payload`,
`generator_runtime::array_growth_that_relocates_a_frame_with_an_internal_loan_is_rejected`,
`resume_places::boxed_frame_resumes_through_dereferenced_box_place`.

## Implemented: matrix group, row view, and element access (M7)

Status: implemented with exact runtime validation and static coverage masks
where fixed group roles are known. Milestone owner: M7. Rule IDs:
`S12-ROUTE-01`, `S12-LAYOUT-01`, `S12-ACCESS-01`, `MAT-12.4-01` through
`MAT-12.4-09`. Contract ID: `TR-MATRIX-GROUPS`.

#### Preconditions

- A matrix has checked dimensions and row-major source cells.
- A row view is an exclusive package over a matrix domain; split/take/append
  inputs are same-source groups with prepared `Separate` facts and fixed group
  roles.
- Layout descriptors have a positive step, and every index/bounds/membership
  obligation is checkable before commit.
- Element access requires an exclusive view and ends before the next conflicting
  access; recombination requires source identity, exact coverage, matching
  layout, and no live element-child loan.

#### Concrete transition

`matrix_from_values` allocates the dense matrix. `matrix_rows` borrows the full
row domain. `split_rows`, `take_row`, and `append_rows` partition or combine
groups while retaining source identity. `try_row_layout` validates the
descriptor, indices, bounds, uniqueness, and complete ordered membership; on
failure it returns the original view with an explicit `LayoutError` and keeps
its membership table. On success it releases the compacted table. `element_mut`
validates logical bounds/layout and returns a child loan to the exact source
cell. `recombine_rows` checks source, coverage, layout, and that conflicting
children have ended. Writing through a returned element writes the exact source
cell under held authority.

#### Abstract transition

Preparation reserves a domain port, source-domain loans, element-child loans,
storage roles, an allocation role, group roles, masks, and selection roles per
matrix/row site. Transfers track `BelongsTo`, `SameSource`, `Separate`,
`Cardinality`, live-child-loan facts, and fixed coverage masks through loops and
call boundaries. `matrix_rows` consumes the matrix's read/write access and
installs a group loan. Split/take/append preserve source/separate facts and
normalize the destination mask. `element_mut` installs an element-child loan and
suspends view access. Drop/recombine with a live child loan is rejected. Exact
layout, bounds, and membership are deliberately runtime-authoritative per spec;
static coverage is maintained where the masks are known.

#### Footprint

Matrix domain port and matrix slot, row-view group slots, source-domain and
element-child loans, view/element storage and allocation roles, element
destination, and `may_abort` for checked layout/access failures.

#### Local simulation argument

Every concrete group operation remains inside the matrix domain package that the
abstract facts name. Source identity and conflict checks are enforced again by
the concrete runtime, so an abstract acceptance cannot bypass a concrete layout,
bounds, or live-loan failure. Fixed group-role coverage masks are normalized
through split/take/append/recombine, loops, and call boundaries; exact layout,
bounds, and membership are deliberately runtime-checked per spec. The model may
therefore accept a program whose runtime operation fails with a structured
layout/bounds outcome, but it does not accept a concrete invalid write as a
successful full-view operation. Moving a matrix owner, or an aggregate containing
it, while a view is live is conservatively rejected and matches the runtime's
payload-address requirement; ending the view restores the move.

Plan acceptance evidence now makes the 15.4 trace obligations explicit:
`acceptance_contracts` reads the exact returned matrix and tail cell,
identifies the single five-call classifier and checks that no element borrow or
source write re-invokes it, checks the eight zip pairs and left-then-right ninth
attempt with the intervening suspension, counts 22 source writes (20 calibration
plus 2 swap) and matches each to a still-held exact-cell borrow, checks the two
successful layout conversions release the exact allocated membership-table IDs,
and observes zip destruction before both children and children before the first
tail view reborrow. The same suite now also asserts the fresh full view after
recombination: the matrix owner is borrowed again, all 20 source cells are read,
the classifier is not rerun, and the values match. These are concrete trace
assertions; static coverage is maintained where fixed group roles are known, but
exact layout, bounds, and membership remain runtime obligations.

#### Tests

`matrix_runtime::dense_matrix_and_full_row_view_preserve_elements_and_metadata`,
`matrix_runtime::split_again_preserves_order_coverage_and_source_identity`,
`matrix_runtime::take_row_sequence_transfers_one_row_and_proves_exhaustion`,
`matrix_runtime::append_accumulates_disjoint_groups_in_stored_order`,
`matrix_runtime::failed_stride_conversion_returns_original_view_and_retains_table`,
`matrix_runtime::recombine_restores_source_order_and_keeps_matrix_elements`,
`matrix_full_runtime::full_row_pipeline_executes_through_the_runtime_bypassing_the_checker`,
`matrix_full_runtime::element_mut_writes_the_exact_source_cell_after_stride_compaction`,
`matrix_full_runtime::dropping_a_view_with_a_live_element_loan_is_rejected`,
`acceptance_contracts::row_pipeline_layout_classifier_zip_and_authority_trace_is_explicit`,
`acceptance_contracts::row_pipeline_destroys_zip_before_children_and_children_before_view_reborrows`,
`row_matrix_analysis::two_same_group_exclusive_element_loans_are_rejected`,
`row_matrix_analysis::recombine_of_different_sources_is_rejected`,
`runtime_byte_views_and_argv::cross_domain_matrix_append_remains_a_runtime_error`,
`runtime_byte_views_and_argv::box_matrix_unbox_with_a_live_view_remains_a_runtime_error`,
`runtime_byte_views_and_argv::stale_partial_coverage_recombine_remains_a_runtime_error`,
`analysis_false_rejects::matrix_owner_moves_with_live_views_stay_conservative`.

## Implemented: specialization regularity preparation (M3/M8)

Status: implemented as a finite-state admission check. Milestone owner:
M3/M8. Rule IDs: `S5-REC-01`, `S5-GEN-01`, `REG-TYPE`, `REG-REC`, `D09`.
Contract ID: `TR-SPECIALIZATION`.

#### Preconditions

- Lowered typed MIR records every direct call's canonical generic arguments.
- Nominal layout preparation can follow inline constructor arguments and stops
  at opaque indirections (`Box`) or owned/array/reference indirection.
- A finite state budget is supplied; exceeding it is incomplete.

#### Concrete transition

The runtime does not monomorphize or clone bodies. It executes the reached body
shapes described by the analysis.

#### Abstract transition

Preparation explores reachable specialization states and builds a conservative
call graph. A cycle that wraps a visible constructor around an argument without
an indirection is rejected as an expanding cycle. Unchanged arguments, finite
permutations, finite closed substitutions, and data behind `Box`, `Array`, a
reference, or another indirection are admitted. Inline nominal layout recursion
is rejected unless an indirection breaks the cycle. Budget exhaustion is a
structured preparation resource limit, never a regularity proof.

#### Footprint

Call graph edges, canonical argument summaries, inline layout expansion paths,
and the finite specialization state table. No runtime storage is modified.

#### Local simulation argument

If preparation admits a body, each reached specialization state comes from a
finite explored set and every cycle either preserves or finitely permutes its
arguments or crosses an indirection boundary. The implementation rejects a
visible constructor-growing cycle before analysis, so accepted recursion cannot
produce an unbounded family of distinct inline shapes. Exhaustion is reported as
incomplete, so a budget failure is never presented as a proof of regularity.

#### Tests

`specialization_regularity::unchanged_recursion_is_admitted`,
`specialization_regularity::mutual_unchanged_recursion_is_admitted`,
`specialization_regularity::finite_closed_substitution_is_admitted`,
`specialization_regularity::finite_argument_swap_is_admitted`,
`specialization_regularity::bounded_three_argument_rotation_stabilizes`,
`specialization_regularity::array_growth_is_rejected_with_specialization_diagnostic`,
`specialization_regularity::inline_recursive_struct_is_rejected`,
`specialization_regularity::preparation_resource_limit_is_incomplete_not_regular`,
`specialization_regularity::row_pipeline_still_checks_under_specialization_preparation`.

## Implemented: concrete-to-abstract validation (M8)

Status: implemented and sampled. Milestone owner: M8. Rule IDs:
`LAY-DIFF`, `S12-LAYOUT-01`. Contract ID: `TR-VALIDATION`.

#### Preconditions

- A checked program has a completed abstract report and can execute concretely.
- Concrete cells, loans, permissions, and holders are mapped to prepared roles
  by a `RoleInterpretation`.
- Observation selects a reachable abstract partition using concrete labels.

#### Concrete transition

Execution runs at MIR boundaries with `ExecutionLimits`; observation projects
the current storage, loan, permission, and holder state. No abstract transfer is
called to predict facts.

#### Abstract transition

The check requires `MayObs(concrete) subset-of abstract.may` and
`abstract.must subset-of MustObs(concrete)` at the selected reachable partition.
Every mismatch is structured evidence. Loan instances sharing one static origin
remain distinct. The check includes compiler temporaries, aggregate operands,
and call destinations.

#### Footprint

Concrete storage cells, allocations, loans, permissions, holders, and the
abstract partition/fact sets. Validation does not mutate either side.

#### Local simulation argument

A concrete state that violates an abstract `may` fact or refutes an abstract
`must` fact is reported as a mismatch. This checks selected observations and
transitions at the reached program points.

#### Tests

`concrete_abstract_validation::coverage_holds_for_copy_move_and_drop`,
`concrete_abstract_validation::coverage_holds_for_borrow_and_dereference`,
`concrete_abstract_validation::coverage_holds_for_a_direct_call`,
`concrete_abstract_validation::coverage_holds_for_records`,
`concrete_abstract_validation::coverage_holds_for_match`,
`concrete_abstract_validation::coverage_holds_for_arrays`,
`concrete_abstract_validation::coverage_holds_for_generated_legal_sequences`,
`concrete_abstract_validation::deliberately_missing_may_fact_is_reported`,
`concrete_abstract_validation::deliberately_extra_must_fact_is_reported`,
`concrete_abstract_validation::selection_must_name_a_reachable_partition`,
`concrete_abstract_validation::loan_instances_with_one_origin_stay_distinct`,
`acceptance_contracts::a_bad_callee_without_exits_reaches_an_existing_waiter`,
`acceptance_contracts::a_third_caller_with_different_alias_or_loan_state_is_not_merged`,
`acceptance_contracts::uncertain_vacancy_and_moved_field_joins_do_not_preserve_full`,
`acceptance_contracts::an_ignored_owned_value_is_still_cleaned_at_scope_exit`,
`acceptance_contracts::lender_escape_and_shared_access_to_an_exclusive_descriptor_are_rejected`,
`acceptance_contracts::an_immutable_binding_owning_an_exclusive_descriptor_can_mutate_its_referent`,
`acceptance_contracts::a_consumed_callable_cannot_be_invoked_a_second_time`.

## Remaining conservative areas

These are genuine conservatisms or proof limitations, not stale implementation
gaps. A row with no remaining blocker is not listed.

| Area | Status | Remaining conservatism or limitation |
| --- | --- | --- |
| dynamic-index distinctness | conservative by design | a nonconstant index remains one family member; a second ordinary dynamic move is rejected statically unless the keys are constant-proven distinct, so some concretely distinct index pairs are rejected |
| `replace` | partial | `boxed`/`unbox` are implemented end-to-end, but `replace` has no full source/prelude contract |
| generator frame-state partitions | implemented with residual conservatism | construction, per-yield resume, completed resume, and movement are partitioned by static frame state; independent instances and arrays of frames keep per-instance state; unknown or ambiguous frame-target resolution and recursive generator schemas are structured unsupported, and runtime execution remains authoritative |
| callable dispatch | prepared families implemented | constant selections dispatch one prepared implementation and dynamic selections join every possible prepared implementation; zero-implementation or unresolved ambiguity remains structured unsupported rather than guessed |
| exact static matrix layout/bounds/membership | runtime-authoritative per spec | fixed source/separation and coverage masks are tracked where group roles are known; exact layout, bounds, and membership are validated by the runtime rather than duplicated statically |
| runtime-aligned conservative rejections | deliberate | array-remove with a live sibling element loan, and matrix-owner-view moves where the owner or a containing aggregate moves while a view is live, are rejected statically because the runtime rejects the same operation |
| capability analysis roots | main-rooted | all bodies are type-checked, but capability summaries are produced only for bodies reachable from `main`; an unreachable body cannot contribute a capability error to the executable check |
| language surface | intentionally small | one entry file, its transitive imports, and the fixed prelude |
| `single_bytes` operation summaries | fixed-role implementation | the loop checks, runs, and reuses one split-role set per call site; general source-indexed separation/coverage rewriting beyond the fixed prepared roles is not claimed |
| differential coverage | sampled | corpus and generated suites pass, but coverage is not exhaustive and is not a soundness proof for unmodeled inputs |

Each future contract update must retain all six template sections. A record that
only cites a snapshot or a function name is incomplete.

## Proof limitations

These limitations apply to every record above and must not be softened in
review:

- The arguments are local simulation arguments backed by executable tests, not a
  machine-checked or paper-complete safety theorem. No global preservation proof
  is claimed.
- Abstract rules assume verified typed MIR and prepared shapes. They do not
  prove the verifier, lowering, or type inference correct.
- Cleanup covers drop/return/abort/loop-exit requests, standalone prepared
  cleanup sets, whole-region Box/array destruction, and frame cleanup. The
  ordering argument is local and executable, not a machine-checked preparation
  proof.
- Partition/tag refinement is implemented only for prepared fixed-position
  variant and implementation carriers. No general tag algebra beyond those
  carriers is claimed.
- Vacancy is conservative: only the explicitly marked error path may be vacant.
  Forwarding a vacant component through an ordinary reference is accepted only
  when the enclosing function explicitly repairs it before the ordinary loan
  ends; forwarding through `?` without repair is rejected. This is a local
  repair contract, not automatic vacancy propagation.
- Closure environments are positional K-schema fields. Constant callable
  selections dispatch one prepared implementation and dynamic selections join
  every possible prepared implementation; zero-implementation or unresolved
  ambiguity remains structured unsupported.
- Generator contracts cover caller-visible construction, per-frame-state resume,
  yielded loans, movement, and runtime execution. Distinct yield states are not
  joined; movement uses each state's self-borrow address requirements. External
  caller loans do not pin inline relocation unless they target frame cells.
  Independent instances and arrays of frames keep per-instance state. Unknown or
  ambiguous frame-target resolution and recursive generator schemas remain
  structured unsupported, and this is not a machine-checked whole-frame
  preservation proof.
- Matrix/row contracts combine prepared source/separation facts and fixed
  coverage masks with runtime validation of exact layout, bounds, membership,
  source identity, and coverage. Static coverage is maintained where the masks
  are known; no complete static matrix proof is claimed.
- Dynamic-index distinctness remains conservative. Constant-index element
  children are precise, but a nonconstant index is one family member and a
  second ordinary dynamic move is rejected unless the keys are constant-proven
  distinct. The cursor loop role is fixed per point, so iteration count does not
  grow identities.
- Capability roots are `main` only. Type checking covers all bodies, but a body
  not reachable from `main` has no capability summary, so no contract or
  rejection is claimed for that unreachable body.
- Differential tests sample accepted programs. Each sampled boundary checks
  every observed `may` fact and every abstract `must` fact, including compiler
  temporaries and capture fields. Each live loan must map to a prepared role.
- The concrete-to-abstract correspondence in Section 15.2 is not comprehensively
  mechanized; individual tests check selected observations and transitions.
