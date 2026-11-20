# Parallel MIR and atomic operations

This plan implements the concurrency extension in *Structured Coeffects and
Conservative Flow Summaries*. Its first combined test has two frames compete
for control of a shared package. One frame changes the payload and publishes
it. The next successful claimant must see that change. The test exercises
exclusive authority, write visibility, and storage lifetime in one execution.
[Semantic design, sections 6.7 through 6.9](../notes-v2-draft.md#67-in-place-package-handoff)

## Contracts from the semantic design

| Operation | Checker and execution contract | Source |
| --- | --- | --- |
| Transfer a package to an execution frame | Check every capture move or borrow. Preserve the identity of storage that stays in place. The child, the parent, and other active controllers must hold compatible permissions. Preserve execution-context requirements of external resources. | [6.9](../notes-v2-draft.md#69-concurrent-execution-frames) |
| Claim a shared slot | Atomically change `Available(package)` to `Claimed(package, execution)`. At most one claimant can acquire that publication. A failed try-claim receives no payload authority. A waiting requester must keep its lifetime claim or lender valid. | [6.7](../notes-v2-draft.md#67-in-place-package-handoff) |
| Publish a shared slot | Check the slot's required state and outstanding loans. Atomically return the updated package to the slot. The publisher loses exclusive control. Its preceding payload writes become visible to the next successful claimant. | [6.7](../notes-v2-draft.md#67-in-place-package-handoff) |
| Retain and release a lifetime claim | Retain gives the holder a claim on the group's lifetime. Payload authority still follows the slot protocol. Concurrent release can reclaim storage only when no claim, active controller, or dependent access needs it. Preserve external lender lifetimes. | [6.8](../notes-v2-draft.md#68-shared-lifetime-claims) |
| Complete and join a frame | Apply the child's result summary for the returning variant. Preserve surviving dependencies and independent work by the parent. Dropping a task handle supplies no evidence of completion. A borrowed local must remain live while the child needs it. | [6.9](../notes-v2-draft.md#69-concurrent-execution-frames) |
| Cancel, destroy, or abort | A task observes cancellation at a specified operation and follows its result or cleanup contract. Destruction of a suspended frame requires valid cleanup for its current state. Process abort ends all frames without language cleanup. | [6.9](../notes-v2-draft.md#69-concurrent-execution-frames), [9.3](../notes-v2-draft.md#93-destruction-and-failure) |

A claim transfers control of a package **in place**. The payload can contain
a reference into its own storage. The claimant must hold an adequate lifetime
claim while the package is outside the slot. On publication, keep only facts
that remain true under every permitted transition. On reacquisition, use the
slot's current protocol state. Reusing the publisher's previous snapshot can
grant access to data another execution has since changed.
[Transfer and interference rules](../notes-v2-draft.md#118-transfer-contracts-and-monotonicity)

## Atomic operations

The reference machine interleaves frame steps with indivisible handoff and
lifetime transitions. The implementation must identify where each successful
claim or publication takes effect and how reclaim is protected against competing
operations. A check that a slot is available followed by an ordinary store
would let two frames acquire the same package. A reference count alone also
cannot establish that all dependent accesses have ended.
[Shared lifetime claims](../notes-v2-draft.md#68-shared-lifetime-claims)
[Concurrent soundness obligations](../notes-v2-draft.md#1111-concretization-and-local-soundness)

All scalar atomics use sequential consistency. Use a typed intrinsic for
construction and for each operation. The intrinsic ID determines its effect
and memory order. Use the existing type argument for the scalar type. Reject
invalid instantiations in the verifier, including arithmetic on `bool`.
The interpreter can execute an intrinsic in one step. Native code may use
a host atomic or a synchronized runtime helper. Either path must participate
in the same order across cells. A checked arithmetic helper must commit
exactly one successful update or abort without a write. The native backend
must also preserve publication and lifetime guarantees for shared packages.
[Scalar atomic contract](../notes-v2-draft.md#610-scalar-atomics)

## Tasks and MIR

Use `spawn(work)`, `join(move task)`, `request_cancel(&task)`, and
`cancel_requested()` as prelude calls. The checker verifies that each task
created in an activation has been joined on every normal return. Moves
transfer the obligation with the handle. A live handle in a cleanup set is
an error. Use the existing variant and initialization facts across branches.
An early-return diagnostic should identify the exit and the spawn that it
leaves outstanding. [Task contract](../notes-v2-draft.md#611-task-operations)

Use the existing MIR `Call` terminator. Add two `CallTarget` variants for
the concurrency-specific control flow. `Spawn` takes an owned callable
operand, initializes the handle destination, and continues in the parent
without waiting for a child exit. `Join` consumes the handle operand and
enables the continuation with the completed result. Other protocol operations
use registered intrinsic IDs. Start the handoff fixtures with the draft's
nonblocking try-claim and publish on a slot that requires `Full`. A failed
try-claim returns the unavailable variant without waiting. A successful
claim carries the authority to publish. Retain and release update group
lifetime under the same protocol. Cancellation uses two intrinsics. The
outer MIR source record remains available for diagnostics.

## Implementation order

1. **Encode and verify the operations.** Extend the registry and the two
   call targets above. Verify worker signatures, handle and result types,
   and intrinsic type restrictions. A fixture with synthetic spans must
   yield the same verdict and outcome as the source-located fixture.
   [Ledger vocabulary](../notes-v2-draft.md#42-summary-operations)
   [Existing MIR call and intrinsic representation](../src/mir/body.rs)
2. **Execute the protocol.** Give independently scheduled frames their own
   activation stacks and access to the same concrete storage. Track the
   controller of each active or parked package, each lifetime claim, and
   each dependent loan. Implement indivisible transitions and capture the
   publication observed by each successful claim. Allow tests to choose
   the next runnable frame so both contenders can win in separate runs.
   [Reference machine](../notes-v2-draft.md#11-semantics-and-formalization)
   [Current interpreter](../src/runtime/machine.rs)
3. **Check all reachable executions conservatively.** Reserve finite roles
   for execution contexts, groups, and slots. Use families for repeated
   concrete instances. Track possible slot states and holders, guaranteed
   control, and facts stable under interference. Reuse call-boundary mappings
   for frame arguments and labeled results. At join apply the child exit to
   the parent's current state. A child capability failure must reach the
   analysis root even when neither execution reaches join.
   [Bounded observations](../notes-v2-draft.md#112-concrete-instances-and-bounded-observations)
   [Protocol facts](../notes-v2-draft.md#113-the-maymust-domain)
   [Current call boundaries](../src/analysis/boundary.rs)
4. **Validate interpretation and native lowering.** Observe task identities,
   parked packages, controllers, outstanding claims, and synchronization
   edges alongside existing loan observations. Check global compatibility
   at each tested transition. For native code, exercise the same publication
   and reclamation cases on real threads and inspect the sequentially
   consistent lowering. Schedule tests complement the target memory-model
   argument. [Validation obligations](../notes-v2-draft.md#1111-concretization-and-local-soundness)
   [Current observations](../src/validation/observe.rs)

## Acceptance cases

| Fixture | Required result |
| --- | --- |
| Two frames try to claim one available package before either publishes | One wins. Only the winner can access the payload. After publication, the next successful claimant sees the winner's write. |
| A claimant holds a self-borrowing payload | Claim and publication preserve its storage address and internal loan. Publishing a vacancy to a slot that requires `Full`, or publishing with an unaccounted outward loan, fails. |
| Two owners retain and release claims while a frame controls the package | A retain grants no payload access. A release cannot reclaim storage still needed by a claimant or a dependent loan. Exercise final eligible reclamation under competing releases. |
| Two workers receive disjoint slices from `split_at` while the parent changes its own local | Either completion order preserves both worker writes and the parent change. Overlapping exclusive captures fail. |
| A child returns a borrowed slice, or the parent drops the handle while a child loan is live | The returned slice keeps its lender dependency. Dropping the handle cannot justify destroying the lender. |
| A child observes cancellation, returns `Err`, or aborts | Cancellation follows the specified observation point. A returning `Err` has its own result summary. Abort ends the process. |
| Two frames each increment the same zero-initialized cell once | Fetch-add returns zero and one in either order. A load after both joins returns two. Test unsigned underflow and signed overflow separately. Both abort without committing the update. |
| A frame uses compare-exchange twice | A match writes the desired value and returns the prior value in `Ok`. A mismatch returns the observed value in `Err` and preserves the cell. |
| Two frames each store one to a distinct atomic, then load the other's atomic | With both cells initially zero, the two loads cannot both return zero under sequential consistency. |
| A function transfers its child handle to a helper that joins it, or returns early with the handle live | The first program passes. The second fails at the exit that leaves a task outstanding. |
