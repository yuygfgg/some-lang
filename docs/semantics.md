# Structured Coeffects and Conservative Flow Summaries

Source examples follow the [syntax reference](syntax.md). Signatures without bodies
specify operation interfaces. Capability terms and transfer equations use
schematic notation. Interface erasure and concurrency describe semantic extensions
beyond the first PoC.

## 1. Core Model

The language uses ordinary types for value shape and interfaces. It uses a
structured capability ledger for borrowed access, dependencies, and permission
state. Functions transform that ledger through the same operations that transform
values.

A generic definition receives two treatments:

1. Check its ordinary types and interface uses.
2. Derive a conservative coeffect flow summary from its typed body.

At each call, the checker substitutes the actual places and capability states,
then applies the transfer and join rules. Acceptance requires every represented
operation and exit to satisfy those rules. The summary covers all possible
executions and can include additional alternatives, so a possible conflict can
cause conservative rejection.

This separates the two checks: the definition establishes the operations that
the body uses; each call checks those operations against its argument state.

Ordinary generic code can therefore retain these signatures:

```text
fn replace<T>(slot: &mut T, replacement: T) -> T;
fn push<T>(self: &mut Array<T>, item: T) -> void;
fn take_left<A, B>(pair: Pair<A, B>) -> A;
```

The compiler derives resource flow from the body, keeping ordinary generic
signatures focused on types and parameter contracts.

Recoverable errors are values of `Result<T, E>`. The language has no exceptions,
panic mechanism, or stack unwinding. An infallible operation returns its ordinary
result. `abort() -> never` terminates the entire process without running language
cleanup. Section 9.3 defines these outcomes and their capability effects.

The following principles apply throughout this draft:

| Concern | Rule |
| --- | --- |
| Generic shape | Check ordinary types and interface uses at the definition. |
| Borrow safety | Apply the derived conservative summary at each call site. |
| Aggregate state | Preserve the labeled structure of stored capabilities. |
| Field extraction | Project the selected component's capability state. |
| Exclusive access | Transfer or delegate affine permission. |
| Ordinary `&mut T` | Require an initialized argument and preserve initialization on every returning branch. |
| Vacancy on error | Require an explicit `vacant` convention and preserve its result-conditioned state. |
| Movement | Check whether relocation would invalidate current dependencies. |
| Self-borrow | Record ordinary borrow edges into storage owned by the same value. |
| Function abstraction | Preserve generated operation summaries with the value, including through type erasure. |
| Control flow | Retain possible restrictions and only guaranteed permissions. |
| Cyclic flow | Iterate conservative facts over capability slots defined by the type graph. |
| Storage | Apply the same dependency rules to inline and indirect storage. |
| Recoverable errors | Associate each `Result` variant with its returned values and environment state. |
| Resource families | Regroup member permissions with separation and coverage evidence. |
| Shared state | Transfer control of an in-place capability package through a checked handoff. |
| Shared lifetime | Track lifetime claims separately from access authority. |
| Concurrency | Distribute compatible packages among execution frames and synchronize their handoffs. |

### Staged source transformation

Each [transformation](meta.md) has a separate checked execution root.
The ordinary import closure of each root determines its interface
implementations. Exposed imports include aliases and re-exports from the
beginning of the current round. A header cannot implicitly capture target
declarations or local bindings. Inner sites in a header expand in that
header's compilation unit. Cyclic compilation dependencies are errors.

The driver processes outermost sites in source order. Each header in a
stack receives the current primary fragment. Extra items accumulate in
site and header order at module scope. After committing a complete round,
the driver discovers any new sites and imports. A failed transformation
ends expansion. The driver reuses completed module expansions within one
build. No interpreter allocation, foreign handle or loan crosses roots.

Generated code has the lexical scope of the replacement site or, for
added items, the containing module. Identifiers follow ordinary lookup
without hygiene. Program checking includes the same visibility, interface,
type, dependency and cleanup obligations as for handwritten code.

## 2. Types, Values, and Capability Terms

### 2.1 Ordinary Types and Per-Value State

An ordinary type describes fields, variants, and available operations. Generic
bodies use the operations supplied by their ordinary type and interface bounds.

For a binding `v`, use the notation:

```text
Type(v) = T
Cap(v) = K_v
State(v) = (T, K_v)
```

`K_v` is an abstract description of the value's stored capability state. It can
describe one known state or conservatively cover several states. Possible
dependencies impose restrictions; an operation can use only the permissions
guaranteed by the description. Two values of the same ordinary type can have
different roots, stored permissions, or possible internal loans.

Callable and interface values retain their applicable operation summaries through
ordinary type erasure. A visible caller can parameterize its summary over those
operations and substitute them at call sites. The backend can share machine code
for the same ordinary calling convention.

A pure value has an empty stored borrow coeffect. Its storage remains subject to
outstanding loans, ownership, initialization, and value-copy rules.

Type parameters and capability variables serve different purposes. A generic
function can have two parameters of type `T` with distinct capability variables:

```text
*slot: T[K_old]
replacement: T[K_new]
```

The brackets show the inferred capability states in the semantic environment.

A typed place can also be vacant. Its declared type still describes what can be
stored there, but it contains no value that can be read or destroyed as `T`:

```text
InitState(place) = Full(K) or Vacant
```

The ledger can conservatively represent either state when control flow does not
distinguish them. A returned variant can retain that distinction for an updated
`vacant` place. Ordinary `&mut T` requires `Full` on every return, including
`Err`. Initialization state does not require wrapping each source value in an
`Option`.

An aggregate is fully initialized only when all fields required by its active
variant are initialized. A partially vacant aggregate can still contain initialized
fields. Losing the whole-aggregate `Full` guarantee does not prove that every field
is vacant.

### 2.2 Algebraic Structure

Capability terms preserve the structure needed for composition and projection.
Representative forms are:

```text
Empty
Loan(id, target, mode, parent)
Record { field_1: K_1, ..., field_n: K_n }
Variant(tag, K_payload)
Sequence(element_summary, family_relations)
Indirect(K_payload)
Choice { guard_1: K_1, ..., guard_n: K_n }
Package(place, initialization_state, K)
LifetimeClaim(group)
```

`Record` is a labeled product. `Variant` preserves an alternative and its payload.
`Sequence` describes a collection with an unknown length. Its element summary
records possible dependencies and guaranteed access. Its family relations can
record ownership separation within the collection and from another resource.
This describes the access available from an unknown element.

`Indirect` records a payload reached through separately owned storage. `Choice`
describes alternatives retained by the branch rules. Joins combine their possible
restrictions and common guarantees.

`Package` includes control of a place and its current capability state. Transferring
that control can leave the payload at its existing address. `LifetimeClaim` keeps
an independently owned resource group alive; it does not authorize payload access.

#### Type-Defined Capability Slots

The capability schema follows the ordinary type's definition graph. A
nonrecursive record has separate slots for its fields. A variant has slots for
its alternatives. A wrapper reuses the schema of its payload. These structures
have fixed depth for a fixed nonrecursive type.

Section 11.1 states the finite-schema conditions, including the treatment of
recursive definitions whose type arguments change during expansion.

An array has an element summary slot independent of its runtime length. A nominal
recursive type uses the same family representation at its definition backedges.
For example:

```text
struct List<T> {
    val: T;
    next: Option<Box<List<T>>>;
}
```

The nodes of one list use a common `val` summary and family relationships for
their links and ownership. Traversing `next` revisits these slots. Trees and
mutually recursive types use the corresponding finite set of field-role slots.

Each container value or recursive family has its own state. A pair containing
two `List<T>` fields has two independent family states. Within each list, the
`val` slot combines facts from its nodes, so a selected node receives that
family's conservative dependency summary.

Ownership, borrowing, and partition operations establish separation between
referents. A family slot records these relationships while preserving each
runtime member's resource ownership.

Callable and erased interface nodes have opaque state slots with associated
operation summaries. Known implementations refer to their own type schemas.
Recursive implementation and capture paths close at their corresponding schema
states. Under the conditions in Section 11.1, repeated wrapping updates a finite
schema. Implementation identity remains associated with the relevant stored state.

Loan targets, possible lenders, alternatives, and operation summaries are facts
attached to this schema. Loans refer to their targets, and control-flow joins
update the facts in existing slots.

The environment in Section 2.4 records storage ownership. A wrapper keeps its
storage obligations alongside the payload's structured dependencies.

A product of empty borrow terms carries no stored borrow. Its ordinary type still
provides the field shape, so projecting a known pure field yields `Empty`.

The compiler passes, composes, projects, and transforms capability terms during
static analysis. The language rules define their construction and their joins at
control-flow and collection boundaries.

### 2.3 Dependencies and Resources

Two queries expose different aspects of a capability term:

```text
Dependencies(K) = possible required storage and lender dependencies
Resources(K) = guaranteed borrowed access and ownership relations
```

For a product:

```text
Cap(pair) = Record { left: K_left, right: K_right }

Dependencies(Cap(pair))
    = Dependencies(K_left) union Dependencies(K_right)

Resources(Cap(pair))
    = Resources(K_left) * Resources(K_right)
```

`*` is separating combination. It combines compatible active permissions and
preserves their resource ownership. Compatibility depends on the permission mode.
Duplicable shared access can overlap, while independent exclusive access requires
the corresponding resource separation.

Shared permission can be duplicated under the shared-access rules. Exclusive
permission is affine: an operation transfers it, delegates it, partitions it with
evidence, or releases it. Product construction checks the compatibility of the
incoming permissions.

Lifetime claims and active access have separate roles. Copying a request handle
does not duplicate the package controlled by its group. Creating another owning
handle requires a valid retain operation. Releasing a claim changes the group's
lifetime state without granting access to its payload.

At a control-flow join, possible dependencies are combined conservatively. An
access guarantee survives only when it is valid on every incoming alternative.
For example, an unknown selection from mutable slices owns one mutable slice.
Its range can be unknown while its exclusive access and possible lenders remain
known.

Whole-value checks query the combined dependencies. Field operations first
project the relevant component, then query its dependencies:

```text
Project(Cap(pair), left) = K_left
```

Borrowing and escape checks use this representation.

### 2.4 Places and the Surrounding Environment

A flow summary operates on an environment that contains:

- Typed places and their initialization states.
- Storage ownership, including inline subobjects and separate allocations.
- Structured capability terms held by live values.
- Operation-summary parameters associated with callable and erased interface values.
- Possible active loans and guaranteed parent-child or separation relationships.
- Branch and variant facts retained by the specified abstraction rules.
- Resource-group lifetime claims, handoff states, and execution-context roles.

A place identifies storage. Calls substitute actual argument places for formal
parameters and give newly created local storage fresh identities. Summary
families represent repeated runtime instances while preserving their distinct
ownership. Ending one member releases that member's loans.

Argument-owned storage keeps its identity. Resuming a frame preserves the
identities and active loans of its saved locals. Construction and borrowing
introduce the corresponding new storage and loan identities.

Dependencies record which storage, addresses, and lender permissions must remain
valid. Inline fields move with their owner, so a view into an inline buffer can
prevent that move. A separate allocation keeps its address when its handle moves;
views into the allocation retain its lifetime dependency.

Incoming loans matter as well as stored coeffects. An integer can have `Empty`
stored state while a separate view prevents its owner from being overwritten.
Call-site checking includes these incoming loans through the surrounding
environment.

## 3. Values, References, and Inferred Flow

Parameters receive ordinary values. A reference value carries access authority
and lender dependencies; moving an owner transfers its capability package.

| Parameter | Meaning |
| --- | --- |
| `x: T` | Receive a value; an existing noncopyable argument requires `move`. |
| `x: &T` | Receive a shared reference with its stored dependencies. |
| `x: &mut T` | Receive an exclusive reference; require `Full` for `*x` at entry and on every return, including `Err`. |
| `vacant x: &mut T` | Require `Full` at entry and on `Ok`; explicitly permit target vacancies on `Err`. |

The caller creates references with `&place` and `&mut place`, or transfers an
existing reference under its ordinary value rules. `@` changes a local binding's
mutability, not the reference's target permission. Bodies access targets through
explicit dereference. Summary target roles denote the referenced storage, not
the local reference descriptor.

The inferred summary records which loans remain in the result, captured state,
or updated arguments. A call ends only the loans its effects actually release.
A view transferred from inside an argument keeps its original lenders. A new
projection into receiver-owned storage retains the receiver dependency established
by its body.

Exclusive access supplies control of the current capability package, including
its suspended parent permissions and active children. A generator can resume
through its own internal loans while conflicting external access remains restricted.

An ordinary exclusive-reference parameter has a fixed initialization contract.
Every reachable return, including error propagation, must establish `Full` for
its target. Temporary vacancies are permitted while exclusive control and lender
requirements remain valid. Process abort and divergence have no return obligation.

`Full` does not require the old value, capability state, or permissions to be
restored. A function can return a different initialized value; retained loans
can still restrict access to that value.

`vacant` is explicit contract metadata for a `Result`-returning operation. Its
summary records which target fields may be vacant on `Err`. The call site must
also mark the reference argument `vacant`. Ordinary calls cannot opt in implicitly.
Both contracts require a fully initialized target at entry; neither is a general
initialization operation for an already vacant place.

These contracts survive callable and virtual interfaces. Inference cannot weaken
an ordinary reference parameter's return requirement. Generic checks can defer
input-dependent obligations, but every accepted call must satisfy the declared
contract. A caller cannot repair a violating ordinary implementation by promising
to fill its hole after the call.

Definite cleanup is established by the body's destruction, replacement, and
transfer operations. Exported summaries record its post-state; a function's name
or signature does not authorize deletion of dependencies.

## 4. Flow Summaries

### 4.1 Definition-Time Derivation

After ordinary type and interface checking, the typed body determines a summary
of abstract ledger operations. Formal input capabilities remain parameters.
Operations, joins, and recursive calls use the language's abstraction rules.
The summary can contain an operation whose validity depends on the input terms.

For example, moving from the `T` target of an exclusive reference records a move
operation whose conditions are checked at the call site. The summary includes
intermediate operations and explicit error-return paths so each access and state transition
is checked. There is no implicit unwind edge at a call.

The declared parameter contracts constrain the inferred summary. In particular,
each reachable return must satisfy the initialization postconditions from Section 3.
These are mandatory checks, including when they depend on a generic operation
summary. Inference cannot turn an ordinary `&mut T` parameter into `vacant`.

For `p: &mut &mut T`, the outer reference grants access to the inner
reference. The inner reference grants access to `T`. Each access must
respect active borrows at both levels. A function that moves a field
out of `**p` must restore that field before returning. The same rule
applies to an exclusive reference stored in a borrowed record.

### 4.2 Summary Operations

The vocabulary describes storage operations, resource transitions, and analysis
steps. It is not a fixed list of machine instructions. The following operations
have contracts over the same capability ledger:

| Operation | Ledger meaning |
| --- | --- |
| `FreshPlace` | Introduce fresh storage, or a distinct member of a summary family. |
| `Project` | Select a known field or variant component. |
| `Construct` | Assemble components while preserving field structure and ownership. |
| `Access` | Check initialization and the permission required by an actual read or write. |
| `MoveOut` | Check relocation and access; transfer the value and mark the source uninitialized. |
| `Store` | Install an incoming value in a valid destination state. |
| `Copy` | Apply ordinary copy rules; duplicate only duplicable permission and retain any newly owned lifetime claim. |
| `Borrow` | Create a loan from available permission. |
| `Delegate` | Create a child loan and restrict conflicting parent access. |
| `Repartition` | Regroup member permissions with separation, coverage, and provenance evidence. |
| `EndLoan` | End a loan whose dependent children have ended. |
| `Transfer` | Hand a capability package to another controller without necessarily relocating its payload. |
| `Handoff` | Atomically claim or publish a package under its shared-slot contract. |
| `Retain` | Create a lifetime claim under the resource group's protocol. |
| `Release` | End a claim; reclaim storage only when the group's reclamation conditions hold. |
| `Drop` | Perform destruction and release resources in a valid order. |
| `Call` | Apply another summary with argument substitution. |
| `Abort` | Terminate the process; produce no continuation or language cleanup edge. |
| `Choose` | Join alternatives using the specified conservative rules. |
| `ExitScope` | Check surviving dependencies and perform required cleanup. |

Each operation checks its conditions before applying the state transition.

`Split` is shorthand for the splitting direction of `Repartition`. A consuming
merge uses the same resource algebra. `Choose`, schema projection, materialization,
and folding describe analysis structure; they need not correspond to runtime
instructions. Scheduling operations use runtime contracts for execution frames
and their transferred packages. Sections 6.5-6.9 specify these extensions.

A capability variable denotes the state supplied by a call. A generic wrapper
can carry that state as an opaque payload term.

#### Local assumptions on array access

An [explicit assumption](unsafe-assumptions.md) supplies one fact to a
single `Copy`, `Move`, or `Borrow` operation. The function author must
establish that fact on each execution that reaches the operation.
The assumption cannot change the evaluation of the operands, the
parameter contracts, or the remaining checks. The compiler derives
the complete ordered summary as usual.

- `assume_disjoint` establishes separation between the new selection and
  each named live loan. It adds no relation between the named loans.
  The checker compares every other competing loan independently.
- `assume_initialized` establishes that the selected element of an
  owned array holds a complete value at this access. The operation
  preserves earlier vacancies. A move creates an additional vacancy.
  The checker must know how to transfer the element independently of
  any other member. The claim supplies no access rights.
- `assume_target` selects one existing grant for a slice element or
  subslice. The grant determines the parent, the physical selection, and
  the access mode. The operation retains all other live dependencies.

Nested claims apply to the same evaluated selection. The interpreter
checks the innermost claim first. All claims must hold before the
operation can take effect. Any resulting loan restricts the caller
for its ordinary lifetime.

The transfer must represent every concrete successor for which the
claim holds. A false claim violates the trusted operation contract in
[Section 11.12](#1112-termination-and-safety-statements).

### 4.3 Call-Site Evaluation

A summary has the following general form:

```text
F_f(type_arguments, argument_places, environment_in)
    -> Reject
    or Summary {
        returns: variant -> (result, environment_out),
        may_abort: bool
    }
```

A successful evaluation can retain alternatives or a joined abstract state.
Possible restrictions must cover all concrete paths. Permissions and definite
cleanup facts must be valid for every alternative to which they apply.

An `Err` value appears in `returns`, with its own post-state. An abort contributes
no returning environment. No returns and no possible abort can describe a
nonreturning execution; it does not imply that the source program terminates.

Checking returns acceptance or a rule violation. A rejection identifies the
required permission, possible dependency, or state transition that prevents the
operation. Compiler resource exhaustion is reported separately as a compiler
failure.

Call-site evaluation performs these steps:

1. Check the ordinary argument types, declared parameter contracts, and required
   entry initialization.
2. Substitute actual places and capability terms for formal inputs.
3. Represent callee-local storage with the required identity and scope boundaries.
4. Apply the ledger operations, joins, and nested summaries.
5. Check returned values, updated arguments, cleanup, and scope exits against each
   declared return contract.

Each call is checked with its actual capability state. Calls with the same
ordinary type arguments can therefore have different outcomes while sharing
machine code.

An ordinary type can remain the same while a mutable binding's capability term
changes. An exclusive call can replace `T[K_old]` with `T[K_new]` when the summary
establishes that transition and preserves every active loan.

### 4.4 Summaries as Interfaces

The semantic interface of a function consists of its ordinary type and generated
flow summary. Clients compose these summaries across calls. Libraries can export
the summaries for downstream checking. Analysis that expands a visible body
preserves its local storage, cleanup, and scope-exit boundaries.

A body change that changes the summary can change which calls are valid even
when the written type signature remains unchanged. That is an interface change.

A closure initializes its environment through ordinary expressions:

```text
let callback = |amount: i64| with (
    total = &mut total,
    config = move config,
) {
    inspect(&config);
    *total += amount;
};
```

Capture initialization runs when the closure is created. Calls apply the body's
summary to that environment. Implicit captures use `name = name` and the ordinary
copy rules; explicit initializers can move values or create references. No capture
operation can erase a lender requirement or duplicate exclusive authority.

A function value carries its generated summary information. An erased receiver
retains the summaries associated with its possible implementations. A visible
function body can parameterize its summary over these operations for both
interface and generic parameters.

Branch and container joins combine possible implementations with their associated
states and effects. This preserves the information needed to apply each summary
to its receiver.

The native backend also tracks whether a call can park the
current task. A join can park. Spawning a child schedules
separate work. The child's parking behavior does not propagate through
the spawn edge to the caller.
The compiler propagates parking through direct calls, callable candidates,
and destructor calls. A shared call instruction can borrow the worker stack
when every candidate in every caller context proves NoPark. Thus two calls
to the same higher-order function can choose different stacks when they
supply different callbacks. Both calls use the same callable ABI and body.

Generator resume, unknown targets, and external C calls default to MayPark.
An `extern "C" fn` declaration can use `no_park` after its result type.
The binding author then guarantees that the opaque implementation cannot park
the current task. The call qualifies as NoPark only if its model also proves
NoPark, including nested calls, callbacks, and cleanup. A synchronous C
callback requires a separate proof that the callback can return with the C
frame still on the stack. This requirement applies to both forms of declaration.
Cell replacement and container cleanup can also run a user destructor.
When a destructor can reach a parking operation,
the compiler keeps calls with unverified payload cleanup on the task stack.

Declarations without bodies use supplied compiler metadata, primitive semantics,
or the conservative interpretation of existing parameter contracts at a trusted
foreign boundary. Section 8.6 specifies the opaque generator defaults and the
obligations of foreign implementations.

A source `extern "C" fn` can end with a semicolon. The checker then uses
the following default ownership model.

- Each result can be any value of its declared C type.
- Each object behind an exclusive reference and each element in a writable
  slice can change independently. The shim must preserve the slice length
  and stay within the borrowed storage.
- A shim can call any callback zero or more times, in any order. Each call
  supplies unknown values of the declared parameter types. The checker
  carries the state of each closure across invocations.

An explicit `model` block replaces the default. Analysis treats the block
as the function body, including calls through callback parameters,
branches, scope exits and drops. A reachable `model_unknown::<T>()` supplies
an unknown scalar, handle, C struct or fixed C array. Each evaluation
can give a different value. For example, a model that calls a callback while a fresh
unknown Boolean is true represents zero or more calls. A model that calls it
once promises a single call on that path. A constant success code promises
that callers can discard the failure branch.

Neither model executes at run time or defines a Lean implementation.
The compiler rejects [proof assertions and reach markers](syntax.md#proof-assertions)
in models, including nested closures.

The binding author must cover every behavior of the C implementation that
the resource checker can observe. The checker verifies the model and its use
at each call. It trusts the correspondence between the model and the C
implementation. A synchronous callback runs on the calling thread before
the foreign call returns. One invocation must return before the shim enters
the same callback again. The shim must not store the callback or its context
past the call, unwind through the adapter or use a nonlocal exit across it.

Higher-order and recursive summaries can call summary parameters. Section 9
defines their control-flow checks.

#### Source interfaces

A source interface names one operation. Its first generic parameter is the
receiver type. An implementation supplies an ordinary function body for a
tuple of interface arguments that includes the receiver. A concrete call
checks the selected body's summary with the actual arguments and their
current resource state. Two calls with the same receiver type can therefore
have different move and borrow permissions. An `unsafe interface` requires an
`unsafe impl` to attest to its contract. It does not grant the implementation
any additional permissions over its arguments.

The compiler collects implementations from the entry module and its transitive
imports. A generic implementation applies when its type pattern matches and
the substituted bounds all hold. A use must select one implementation.
An unsatisfied bound eliminates a candidate. Ambiguity and a cycle in an
obligation are errors. Missing evidence in a generic declaration cannot
establish a negative bound on a still-unknown type.

In `interface<F, In -> Out>`, the pair `(F, In)` determines `Out`. Two
implementations whose input patterns unify must agree on their output under
that unification. The compiler checks this property before checking calls.
A positive bound can introduce a type name such as `Item = _` in an output
position. This name is local to the enclosing generic declaration. A use of
the declaration supplies the explicit parameters. The compiler infers the
hidden parameters from the positive bounds and checks their own bounds.

An interface alias can combine operations or remove members from a view.

```text
interface Both = read + seek;
interface ReadView = Both - seek;
interface Unseekable = read + !seek;
```

`ReadView` exposes `read`. The receiver can also implement `seek`.
`Unseekable` requires an implementation of `read` and the absence of an
applicable implementation of `seek` in the whole program. Adding an
imported implementation can invalidate this negative bound.

Taking an interface operation as a function value uses the expected function
type to select the implementation. For example, assigning `read` to a variable
of type `fn(&File) -> i64` selects the implementation for `File`. Each call
through that variable applies the selected implementation's summary. Taking a
bounded generic function as a value checks its bounds at the point of use.

Erasing a reference to a dynamic interface preserves the receiver's loan.
The compiler represents a borrowed view as a tagged reference. For
`Box<dyn I>`, the box owns a tagged concrete receiver. The compiler
checks the move into the tagged payload and retains the receiver's
outstanding loans. Moving the box preserves the payload address.
Dropping the box runs cleanup for the active variant exactly once.

Borrowing the erased payload matches the tag and borrows the concrete
receiver. A returned field reference keeps its original lender live.
Only the marker guarantees of the declared interface survive erasure.
Both backends use the same generated dispatch code. The representation
is private to the compiled program and has no public C ABI.

The checked projections `dyn_ref::<T>` and `dyn_mut::<T>` evaluate
their argument once. Each operation compares the active receiver type
with `T` after substitution. Matching uses nominal identities and all
type arguments. A request for a type absent from the interface's
receiver set is valid and returns `None`.

On a match, the operation returns `Some` with a shared or exclusive
reborrow of the active receiver. A shared view cannot grant an exclusive
reborrow. A projected reference keeps the original lender live. Writing
a field through a mutable projection updates the receiver's loan state.
The owner retains responsibility for cleanup. A mismatch leaves the
receiver unchanged and returns no borrow. Neither operation exposes a tag
or adds the target type to the set of erased receivers.

### 4.5 Required Precision

Conservative control-flow analysis must retain the following structural facts:

| Operation | Required summary information |
| --- | --- |
| `replace` | The result receives the old slot state; the slot receives the incoming state. |
| Known record field projection | The selected field retains its own slot through transparent wrappers, subject to an existing family summary. |
| Consuming partition | The results retain their lenders and are separate parts of the consumed permission. |
| Definite replacement or cleanup | The affected location loses the restrictions that the operation actually ends. |
| Return variants | Each variant retains its payload and effects for the associated post-call state. |
| Explicit error returns | Preserve ordinary `&mut T` initialization on `Err`; record permitted vacancies only for explicit `vacant` parameters. |
| Collection transfer | Insertion and removal transfer permissions without duplication. |
| Resource regrouping | Retain separation, provenance, and coverage facts required for recombination. |
| Shared-package access | Associate acquired authority with its protocol state and lifetime claim. |
| Ordinary type erasure | Preserve the value's capability state and applicable operation summaries. |

An unconditional update to a known exclusive location replaces that location's
old abstract state. Restrictions on surviving values elsewhere remain in force.
An update to an unknown element retains restrictions that may remain elsewhere
in the family.

An exclusive element reference fixes one position even when the index is
unknown. A move through this reference can leave a field vacant. The same
reference must restore the same field on every return path. Access to a
separate field does not restore the vacancy. The reference cannot move or
lend the incomplete record before the repair.

For a moved value that contains references, the checker follows record,
tuple and enum fields to their possible lenders. The destination retains
those loans. If the index is unknown, other elements can still hold loans
at the same field path. The array retains those possibilities too.
Sibling fields keep their own loans. A move that requires an unavailable
field layout or an unresolved completion obligation remains invalid.

A variant-conditioned guarantee describes the state at that return. Later
operations update or invalidate the guarantee as they change that state.

Effect order matters. A function that ends an internal loan before moving a
value can accept inputs that a function moving the value first must reject.
The summary preserves this order.

Other cases use conservative joins, including unknown element selection and
counter-dependent resource permutations. Runtime checks belong to explicit
operations such as checked partition; static rule violations are reported at
compile time.

## 5. Generic Examples

### 5.1 Replacement

The [`/mem` module](../std/mem/README.md) exports this operation.

```text
fn replace<T>(slot: &mut T, incoming: T) -> T;
```

The caller evaluates both arguments before the transfer. The compiler lowers
the operation to two consecutive moves through one exclusive reference.

```text
F_replace(slot, incoming, environment) {
    old = MoveOut(*slot, environment);
    Store(*slot, MoveOut(incoming, environment), environment);
    return old;
}
```

After a successful call:

```text
Cap(result) = K_old
Cap(*slot) = K_new
incoming is consumed
*slot is initialized
```

No callback, cleanup, branch or suspension can occur between the moves.
Exclusive access prevents other code from observing a vacant slot. This
guarantee permits replacement of a field of a complete value with a
destructor, including inside the destructor. The active receiver itself
cannot move. A plain field move, explicit field drop or `vacant` parameter
cannot use this exception. The transfer provides no inter-thread synchronization.

The summary retains both move checks. Replacing an integer with another integer
has empty stored borrow terms, so those terms add no internal borrow restriction.
The caller must still obtain exclusive access and satisfy ordinary initialization
and ownership rules.

For a fresh generator, replacement can succeed if neither the frame nor its
surrounding environment has a dependency that the move would invalidate. For a
suspended generator with a live loan into its inline storage, `MoveOut(*slot)`
rejects the call. Both values can have the same ordinary generator type.

The exported move operation supplies the call-site obligation.

For an ordinary target that permits a separate move, a helper can call a
callback between extraction and restoration.

```text
fn update<T>(slot: &mut T, @f: fn(T) -> T) -> void {
    let old = move *slot;
    let new = f(move old);
    *slot = move new;
}
```

Every returning execution of `f` supplies a `T`, subject to the ordinary move,
loan, and escape checks. While `f` runs, it cannot access the vacant slot through
a conflicting capture or alias. The function has no implicit exception exit.
If execution aborts, the process terminates. If it diverges, exclusive control
remains with that execution. Neither outcome returns a vacant slot to the caller.
Thus every normal return of `update` establishes `Full(K_new)` without a rollback
value or an exception-recovery guard.

A fallible callback can return an error after consuming the old value. An API that
exposes this vacancy must declare the weaker convention explicitly:

```text
fn try_update_vacant<T, E>(
    vacant slot: &mut T,
    @f: fn(T) -> Result<T, E>,
) -> Result<void, E> {
    let old = move *slot;
    match (f(move old)) {
        Result::Ok(value) => {
            *slot = move value;
            Result::Ok(())
        },
        Result::Err(error) => Result::Err(move error),
    }
}
```

Its returning states are:

```text
Ok:  *slot is Full(K_new)
Err: *slot is Vacant
```

`Err` is an ordinary return. It does not roll back the consumed value. Matching
`Ok` permits initialized use. Matching `Err` permits restoration or cleanup that
accepts the vacancy. Ignoring the result of this explicit `vacant` call loses
the initialization guarantee; a later read must be rejected unless another
operation definitely restores it. The declared target type of `*slot` remains `T`.

Changing that parameter to ordinary `&mut T` makes a reachable vacant `Err` return
invalid. The checker must reject that return contract; it cannot export the vacancy
as an inferred effect of an ordinary `&mut T` parameter.

A wrapper can preserve the ordinary contract by explicitly restoring the error
branch before returning:

```text
fn try_update<T, E>(
    slot: &mut T,
    fallback: T,
    f: fn(T) -> Result<T, E>,
) -> Result<void, E> {
    match (try_update_vacant(vacant &mut *slot, move f)) {
        Result::Ok(()) => {
            drop fallback;
            Result::Ok(())
        },
        Result::Err(error) => {
            *slot = move fallback;
            Result::Err(move error)
        },
    }
}
```

Subject to the ordinary move and cleanup checks, this wrapper returns `Full` on
both variants. An error can change the stored value to the fallback. Initialization
preservation does not promise rollback. The caller can propagate this wrapper's
error without acquiring a vacancy in the argument.

Replacing the explicit match with `try_update_vacant(vacant &mut *slot, move f)?`
would skip restoration on `Err` and violate this wrapper's ordinary `&mut T`
contract. Section 9.3 specifies the propagation check.

### 5.2 Products and Transparent Wrappers

```text
struct Pair<A, B> {
    left: A;
    right: B;
}

struct Wrapper<T> {
    value: T;
}

fn wrap<T>(value: T) -> Wrapper<T> {
    Wrapper { value: move value }
}

fn unwrap<T>(wrapper: Wrapper<T>) -> T {
    move wrapper.value
}
```

The structural part of these summaries is:

```text
Wrap(K) = Record { value: K }
Unwrap(Record { value: K }) = K
```

The complete summaries check moves and scope exits while carrying `K` as a
payload. A wrapper records its own storage obligations separately.

An ordinary owning box has the corresponding payload relation:

```text
Box(K) = Indirect(K)
Unbox(Indirect(K)) = K
```

Boxing checks the move into the allocation. Unboxing checks the move out and
requires surviving dependencies to remain valid when the allocation is destroyed.

### 5.3 Independent Fields Through Three Wrappers

Suppose two valid slices have independent capabilities:

```text
K_long  = a mutable loan of global_buf
K_short = a mutable loan of local_buf

Cap(p) = Record { left: K_long, right: K_short }
```

They can have the same ordinary slice type. Their capability variables remain
distinct.

Three layers preserve the product:

```text
Pair(K_long, K_short)
    -> Wrapper(Pair(K_long, K_short))
    -> Box(Wrapper(Pair(K_long, K_short)))
    -> Wrapper(Box(Wrapper(Pair(K_long, K_short))))
```

Unwrapping reverses these constructors and preserves the two field terms through
each checked move. A consuming left projection can then use:

```text
fn take_left<A, B>(pair: Pair<A, B>) -> A {
    let Pair { left: left, right: right } = move pair;
    drop right;
    move left
}
```

Its summary selects the left component, destroys the right component, and moves
the left value to the result. Destroying the right slice releases its loan;
both buffers remain with their owners:

```text
Cap(result) = K_long
Dependencies(Cap(result)) = {global_buf}
```

The result can survive the end of `local_buf` after its remaining loans end.
The right slice retains its local dependency and is restricted to that scope.

`Drop` also checks cross-field dependencies. If the left value depends on storage
owned by the right value, dropping the right owner invalidates the result, so
that call is rejected.

Extraction through a mutable pair can leave the right field in place:

```text
fn replace_left<A, B>(pair: &mut Pair<A, B>, value: A) -> A {
    replace(&mut (*pair).left, move value)
}
```

The inferred transition is:

```text
result receives K_left_old
(*pair).left receives K_value
(*pair).right retains K_right
```

The call checks movement of the old left field and incoming value. The right
field stays in place with its existing state.

### 5.4 Options and Unknown Alternatives

An option preserves its variant:

```text
Cap(Option::None) = Variant(None, Empty)
Cap(Option::Some(value)) = Variant(Some, Cap(value))
```

Moving an option transfers the active payload subject to the ordinary move checks.
A match exposes the selected variant's term. An unknown variant is represented
by mutually exclusive alternatives.

Replacing `Option::Some(view)` with `Option::None` runs the view's cleanup, then
records the empty variant.

### 5.5 Arrays and Relocation

```text
fn push<T>(self: &mut Array<T>, item: T) -> void;
```

An array's type supplies one element summary slot regardless of its runtime
length. Insertion transfers the incoming resource and joins its facts into that
slot. The family representation preserves distinct element ownership within that
summary. Section 5.6 describes selection and removal.

The summary checks insertion compatibility, the incoming move, and every move of
existing elements that the body can perform. A branch that grows the backing
allocation must account for relocation of the existing elements. If an element
may have a dependency that relocation would invalidate, that growth is rejected.

An array can accept fresh generator frames and later contain an address-dependent
element. Moving the array handle preserves its backing allocation. Growth can
relocate the elements, so a possible growth path checks all element moves.
An operation that preserves the allocation has a weaker movement requirement.

### 5.6 Unknown Elements and Collection Summaries

A collection summary records possible element dependencies, guaranteed access,
and ownership relations, including possible address dependencies within elements.

The type definition determines these slots before control-flow analysis. Arrays,
nominal lists, and nominal trees use their element or node-role summaries from
Section 2.2 throughout analysis. Erased objects also contribute their possible
virtual-method summaries to the element slot.

For example, collecting shared token views of one external buffer can retain one
common lender description. Collecting mutable slices obtained by consuming
partitions also retains separate element ownership. Both collections can have an
unknown length.

An unknown-index selection uses the guarantees common to its candidate elements.
If all candidates are mutable slices, the selected value remains a mutable slice
with an unknown range. If some candidates depend on a local buffer and others on
a longer-lived buffer, the selected value may depend on the local buffer and
is restricted to that buffer's scope.

A consuming removal transfers one element's permission and removes that element
from the collection. The result remains separate from the remaining elements
when the collection had that separation guarantee. An indexed borrow retains
the appropriate loan of the collection or its storage.

After unknown-element removal, possible dependencies remain in the family summary.
Clearing the whole collection through valid destruction ends its element loans.

Record fields retain separate slots inside an element summary, so selection
preserves the distinction between unrelated fields.

## 6. Borrowing, Delegation, and Partition

### 6.1 Temporary Projections

A holder of exclusive permission can delegate a child loan. The parent retains
ownership of the relationship and suspends conflicting access while the child
is live. Shared delegation suspends the corresponding exclusive access until
the shared children end.

```text
struct MutCursor {
    buf: &mut [u8];
}

fn prefix(self: &mut MutCursor, n: usize) -> &mut [u8] {
    slice_prefix(&mut (*self).buf, n)
}
```

This operation borrows from the stored slice. The cursor keeps the parent
permission, and the result retains the lender relationship created by the call.

The retained loan determines which accesses are restricted. A loan of the whole
receiver restricts conflicting access to the whole receiver. A loan of a field
restricts overlapping access and operations that invalidate that field's storage.
Compatibility depends on the referents of the descriptors.

Ending a child restores access subject to the parent's remaining descendants.

### 6.2 Consuming Partition

```text
fn split_at<T>(whole: &mut [T], n: usize) -> (&mut [T], &mut [T]);
```

The direct form checks its bounds and aborts on an invalid bound. On success, it
consumes the original permission
and produces two permissions with a separation witness:

```text
whole permission -> (head permission, tail permission)
head and tail cover disjoint parts of the original footprint
both preserve the required original dependencies
```

The operation moves descriptors and preserves element addresses. Address-dependent
elements retain their movement restrictions.

The checked partition establishes separation and exact coverage of the consumed
permission. Further splits preserve separation from sibling parts. Dropping a
part releases its permission. Section 6.5 defines consuming recombination.

A recoverable `try_split_at` returns `Result`. Its error contract can return the
unconsumed descriptor with the bounds error. Its body must preserve that descriptor
until the check succeeds; the result type alone does not establish this guarantee.

### 6.3 Mutable Cursor Extraction

```text
fn advance(self: &mut MutCursor, n: usize) -> &mut [u8] {
    require(n <= len(&*(*self).buf));
    let whole = replace(&mut (*self).buf, empty_slice());
    let (head, tail) = split_at(move whole, n);
    (*self).buf = move tail;
    move head
}
```

The summary composes replacement, partition, and assignment:

```text
before:
    (*self).buf holds K_whole

after:
    result holds K_head
    (*self).buf holds K_tail
    K_head and K_tail have proven disjoint permissions
```

The empty descriptor has no element loan. The `require` check precedes changes to
the receiver and aborts if its condition is false. A recoverable variant returns
an explicit `Err` with its own receiver post-state.

The returned descriptor keeps the extracted capability's original dependencies,
including any existing dependency on cursor storage.

For views of an independent external buffer, the caller can retain successive
prefixes while advancing the residual suffix:

```text
let first = advance(&mut cursor, 4);
let second = advance(&mut cursor, 4);
use_both(move first, move second);
```

The same resource operations support collection in a loop:

```text
let @parts = array::<&mut [u8]>();

while (len(&*cursor.buf) != 0) {
    push(&mut parts, advance(&mut cursor, 1));
}
```

For slices of a live external buffer, the container-and-partition rule preserves
the following facts. Initially the empty collection is separate from the cursor's
permission. A split preserves separation from resources outside the consumed
permission. Appending the returned prefix transfers that prefix to `parts`.
The updated collection remains separate from the cursor's residual permission.
At a join, this relation is retained when every incoming path establishes it.

The loop uses this collection summary with the usual bounds, move, and cleanup
checks. Each result has an unknown range, its original lender dependency, and
exclusive access to its part. Each iteration obtains the next permission from
the remaining suffix.

### 6.4 Shared Extraction

```text
fn next_token(self: &mut Lexer) -> &[u8];
```

If the lexer stores a shared view of an external buffer, its summary can copy the
shared permission and update lexer metadata. The result retains the external
buffer as its lender.

Creating a projection into lexer-owned storage records a receiver dependency.
The result then retains the lexer as its lender, as established by the body summary.

### 6.5 Resource Families and Recombination

A concrete resource family contains one member permission for each member identity
in a domain `I`:

$$
\operatorname{Family}(I,K)=\mathop{*}_{i\in I}K_i.
$$

The abstract schema records member roles and their relations without enumerating
`I`. Regrouping changes which package holds each member permission. It does not
move the member's payload or create another permission for the same member.

For compatible parts of one resource domain:

$$
\operatorname{Family}(I_A,K)*\operatorname{Family}(I_B,K)
\cong\operatorname{Family}(I_A\uplus I_B,K).
$$

`Repartition` supports both directions. It checks member identity, permission mode,
provenance, and outstanding loans. It retains the lender and lifetime requirements
of every transferred member.

Separation and coverage are different guarantees. `Sep(A, B)` records disjoint
referent footprints. `Cover(origin, A, B)` records that the two groups contain
exactly the members of the stated source domain. Reconstructing that complete
domain requires coverage as well as compatible authority. A lost or released part
cannot be recovered merely because the remaining parts are separate.

Constructing a continuous slice also requires the corresponding layout, ordering,
and allocation provenance. Separate parts with a gap can form a grouped view,
but cannot authorize access to the gap. Numerically adjacent addresses from
different allocations do not establish one continuous source domain.

If a parent permission was only delegated, ending its children can restore its
access through `EndLoan`. Consuming recombination instead transfers permissions
that are currently held by the parts. Neither operation duplicates a parent token.

### 6.6 Programmable Grouping and Strided Views

A stable routing function assigns each member identity to one output label:

$$
r:I\rightarrow\{A,B\},\qquad
I_A=\{i\in I\mid r(i)=A\},\quad
I_B=\{i\in I\mid r(i)=B\}.
$$

For a total routing decision over this domain:

$$
I_A\cap I_B=\varnothing,\qquad I_A\cup I_B=I.
$$

The routing rule establishes a partition of member identities. If the input
family also guarantees pairwise disjoint referent footprints, the outputs inherit
cross-group footprint separation. Classifying arbitrary overlapping shared views
does not make their referents disjoint.

For a matrix whose rows have separate cell footprints, an ordinary classifier can
define the groups:

```text
enum RowGroup {
    Even,
    Odd,
}

let (even, odd) = partition_rows(
    &mut matrix,
    |index: usize| {
        if (index % 2 == 0) { RowGroup::Even } else { RowGroup::Odd }
    },
);
```

The `partition_rows` contract creates the input row-view package and transfers
its permissions according to the classifier. Both outputs retain their source
dependencies.
The checker derives separation from the family and routing rules. It does not
need a new trusted `split_even_odd` operation.

The input is a row-view capability package. If the matrix storage has a separate
owner, that owner remains the lender and its conflicting access stays restricted
while the views require it.

An implementation can classify members eagerly and transfer each permission once.
Completion establishes coverage of the whole input. A callback that aborts or
diverges produces no partition result. The checker does not assume that every
ordinary callback terminates.

A compact implementation can retain a routing descriptor. Its contract must
establish stable, total routing over the represented domain. This can follow from
checked construction, a verified rule, or a retained classification table. A
classifier that observes mutable external state cannot be recomputed as if its
earlier decision were still valid. Freeze those dependencies or retain the
decisions. Proof and descriptor data remain tied to the same source domain.

The view's indexing map determines its representation. For zero-based row indices,
the even and odd views can use:

$$
\phi_A(k,c)=(2k,c),\qquad\phi_B(k,c)=(2k+1,c).
$$

For $m$ source rows, the even view has $\lceil m/2\rceil$ rows and the odd view
has $\lfloor m/2\rfloor$ rows. A checked projection validates bounds, arithmetic,
and membership in the held group before creating access. An established mapping
rule can remove redundant checks. A descriptor containing a base address and
stride is not itself permission to access the computed address.

These rules permit ordinary code to define new classifications. They do not
promise automatic proofs or a constant-size representation for every classifier.
Runtime validation is explicit in the checked operations. Representation changes
must preserve the same capability contract and acceptance result.

#### Strided slice views

For a slice of length `n`, [`strided`](../std/slice/README.md#strided) and
`strided_mut` select indices `offset + i * stride < n` for integers `i >= 0`.
The offset must be at most `n`. The stride must be positive. A subview
restricts the logical index range. Stepping multiplies the old stride by
a positive factor. The product must fit in `usize`, even for an empty
view. The view can expose a contiguous slice only for a unit stride or
a selection of at most one element.

[`split_lanes_mut`](../std/slice/README.md#split_lanes_mut) transfers an
exclusive slice into a cursor with `width > 0` lanes. Lane `c` contains
exactly the source indices `j` for which `j % width == c`. Taking a lane
transfers those elements and leaves only the later lanes in the cursor.
Empty lanes count toward the width. Taking another lane cannot invalidate
an earlier view. All views retain the lifetime of the original storage.

### 6.7 In-Place Package Handoff

A shared slot can hold control of a capability package while no execution frame
is using that package. Multiple request handles can name the slot. A handle gives
the right to request control; it gives no direct access to the payload.

The basic exclusive protocol is:

```text
Available(package)
    -> Claimed(package, execution)
    -> Available(updated_package)
```

A successful claim atomically removes the available control package and gives it
to one execution. A competing claim cannot obtain the same control. A nonblocking
claim returns a variant that distinguishes success from unavailability. Waiting
must use a protocol that preserves the request's lifetime obligations.

The payload can remain at its existing address throughout the handoff. The
claimant can therefore receive an address-dependent object and its internal loans
without relocating it. Actual movement of the payload still uses `MoveOut`.

Publishing a package requires the state accepted by the shared slot's contract.
It also requires every outward loan to have ended or to be accounted for by that
contract. Publication cannot discard a child loan or advertise unrestricted
authority while another execution still holds it.

In particular, a claim can contain an exclusive reference to storage
outside the group. The claimant must restore the referenced value and
end reborrows of that value before calling `publish`. Dropping the
intermediate reference does not end a reborrow held by another binding.

Publication makes preceding payload writes visible to a subsequent successful
claim of that package. Atomic selection of the claimant and this visibility rule
are part of the runtime handoff contract. Static separation alone cannot establish
them. An implementation must preserve the contract under its target memory model.

After publication, the former claimant loses direct access and facts that depend
on its exclusive control. A later claim receives the state allowed by the protocol,
not a cached snapshot from a prior claim. Shared facts retained without control
must be stable under every transition admitted by the protocol.

A callback in a shared payload can change when another claimant publishes a
replacement. The checker collects the possible implementations at creation
and publication. It tracks each callback by its field path in the payload
and by its position in each enclosing closure. When an array loses its
indices, the checker combines the possible implementations for each field
across all elements. If a publication adds an implementation, the checker
revisits earlier claims before it classifies borrowing and parking at each
call.

The checker can narrow this set when all paths identify the same group
origin. A retained handle keeps that origin. If a join or an indexed access
loses the origin, the checker includes publications for all possible groups
of that payload type. A capture must be initialized in every implementation
that uses it. An implementation with fewer captures contributes no vacancy
for the extra fields. A call that consumes a capture must restore it before
another call can use it. A borrowed capture keeps the lender borrowed while
a handle or an active claim retains the dependency.

For a known group, the checker keeps a resource array empty or a variant
payload inactive only if every possible publication preserves that fact.
A claim associates each borrowed field with the loans on the current handle.
A publication that adds a borrowed field or makes a payload possible causes
the checker to revisit earlier claims.

Internal mutability uses this controlled access to an in-place package. A queue
can publish a package for another execution. Mutual exclusion returns it to the
same shared slot after use. These facilities compose the same transfer and access
rules; their scheduling and return behavior belong to their ordinary summaries.

If a shared slot accepts only `Full`, a claimant cannot publish `Vacant` on an
`Err` path. The body must restore the value, retain control while recovery continues,
or use a protocol that explicitly accepts the vacant state. `abort()` terminates
the process instead of publishing any package.

### 6.8 Shared Lifetime Claims

A resource group can own separate storage and the package associated with it.
An owning handle holds a lifetime claim on that group:

```text
handle -> lifetime claim -> group -> storage and capability package
```

Creating another claim uses the group's retain protocol. It does not copy payload
access authority. Ending one claim uses the release protocol. Reclamation requires
that no claim, active controller, or surviving dependent access still requires the
group. An active claimant must hold an adequate lifetime claim while the package
is outside its shared slot.

Retain, release, and the decision to reclaim must preserve this condition under
concurrent execution. Reference counting or tracing can implement a suitable
contract; the language does not infer safety from an unchecked integer counter.
A borrowed request handle can rely on another holder's claim while retaining the
corresponding lender dependency.

Constructing a group from an existing value checks any actual relocation into its
storage. A lifetime claim does not extend the lifetime of arbitrary stack storage.
Captured external lenders keep their original scope requirements.

The concrete number of claims can grow. Static roles summarize repeated claims
without duplicating the group's payload authority. Claim cycles can retain
resources indefinitely. Memory safety does not imply automatic cycle collection.

### 6.9 Concurrent Execution Frames

An independently scheduled execution frame receives a compatible capability
package, as a generator frame receives its captures. Creation checks each actual
capture move or borrow. The remaining parent package must be compatible with the
child package. Duplicable read access can be shared; independent exclusive access
requires the corresponding separation or handoff.

Package transfer does not itself relocate the referenced payload. Moving a frame
or capture still checks its address requirements. An external resource that is
bound to an execution context retains that requirement in its operation contract.

Completion returns the package and values described by the frame's result
summary. Joining a frame obtains only the resources that this summary returns.
It does not restore the entry package by assumption. Dropping a task handle does
not prove completion or release captured borrows. Scoped storage must remain live
until the corresponding child dependencies have ended.

Cancellation is cooperative. A frame observes a request at a specified operation
and returns an explicit result or performs its stated cleanup. The scheduler
cannot silently unwind or destroy an active frame at an arbitrary instruction.
Destroying a suspended frame requires a valid cleanup transition for that state.
`abort()` terminates every execution in the process; it is not a task-local escape.

The reference semantics interleaves frame steps and atomic handoff or lifetime
transitions. Each access uses authority owned by the executing frame or supplied
by an explicit shared operation. The safety proof must establish compatible
resources across all active frames and resource groups. It need not establish
deadlock freedom or eventual scheduling.

### 6.10 Scalar Atomics

`Atomic<T>` owns one opaque scalar cell. The supported types are `bool`,
`i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`, and `usize`.
`atomic(value)` creates an initialized cell. The cell is movable under the
ordinary relocation rules and is noncopyable. A shared `&Atomic<T>` grants
access through the operations below. The payload has no ordinary place
projection. A caller cannot take a reference to its scalar storage or mix a
plain write with atomic access. Destruction still requires all loans to end.

| Operation | Result and effect |
| --- | --- |
| `atomic_load(cell) -> T` | Read the current value. |
| `atomic_store(cell, next) -> void` | Write `next`. |
| `atomic_exchange(cell, next) -> T` | Write `next` and return the previous value. |
| `atomic_compare_exchange(cell, expected, desired) -> Result<T, T>` | Compare by scalar value. On equality, write `desired` and return `Ok(previous)`. On mismatch, return `Err(observed)` and leave the cell unchanged. A matching comparison always succeeds. |
| `atomic_fetch_add(cell, delta) -> T`, `atomic_fetch_sub(cell, delta) -> T` | For integers, apply the indicated arithmetic and return the previous value. On overflow, abort the process without writing a result to the cell. |

The first argument in each row is `&Atomic<T>`. Each update and its read of
the previous value form one indivisible operation. Checked arithmetic has the
same bounds in every build mode as ordinary integer arithmetic. A native
implementation must check overflow before committing the update.

All scalar atomic operations are sequentially consistent. There is one total
order across all scalar atomic cells consistent with happens-before. A read
observes the most recent write to its cell in this order, or the initialized
value if there is no such write. A write releases preceding actions. A read
that observes it acquires those actions. A successful read-modify-write does
both. A failed compare-exchange is a read. These rules also fix both sides of
compare-exchange without an order argument. Implementations may use locks.
This phase exposes no weaker order, fence, or lock-free progress guarantee.

Synchronization establishes visibility. The authority to access ordinary
payload storage still comes from the loan or handoff contract. In particular,
observing `true` in an atomic flag grants no new permissions over other
storage. The checker treats a shared cell's contents as subject to change
between operations. A loaded scalar is an ordinary value snapshot.

### 6.11 Task Operations

The [prelude](../std/prelude/builtins/README.md#tasks-and-cancellation)
provides the task operations. `spawn(work)` accepts a zero-argument callable returning `R`
and returns a noncopyable `Task<R>`. Evaluate and transfer the callable
using ordinary value and capture rules. The new execution owns its callable
environment and invokes it once. Writes before successful creation are
visible to the child. If the runtime cannot create the task, the process
aborts under the same resource policy as an infallible allocation.

`join(move task)` consumes a task handle and returns the child's `R`.
It waits if the child is still running. Completion makes the child's writes
visible to the joining execution. Apply the child's actual return variant
and surviving loans. A child returning `Result<T, E>` gives the caller that
same result. The caller chooses join order.

Every individual handle created in an activation must be joined before that activation
returns normally. The compiler rejects any path that would drop a live
handle, including scope cleanup on `?`, `break`, or `return`. A handle may
move to a local or to a helper that joins it. Returning an outstanding task
from its spawning activation is outside this interface. Divergence can keep
a task outstanding. Process abort still ends all frames immediately. These
rules allow the checker to diagnose a missing join at the exit without
inserting waits or inferring completion from handle destruction.

The checker analyzes the callable at spawn. A join consumes the child's
completion summary. The summary retains the lenders, result variants and
changes to caller storage. A returned borrow stays active in the result.
Moving a handle into a container transfers the obligation with it. A
consuming loop transfers one member per iteration. Only exhaustion of the
owned sequence proves that no members remain in its unvisited suffix.
An early exit must account for any unvisited handles. Moving a handle to
another collection preserves its obligation. The library function
[`join_all`](../std/task/README.md#join_all) consumes the input in array order.

`task_group()` creates an owned `TaskGroup`. Its creating activation must
consume the group with `join_group` before returning. A call to
`spawn_in(&mut group, work)` enrolls one child that returns `void`.
The group retains dependencies of enrolled work through the group wait.
The child can outlive a helper that enrolled it. Any borrowed storage must
outlive the wait. A group belongs to its parent task. It cannot be sent to
a child or used to join one member separately. The library operation
[`scope`](../std/task/README.md#scope) waits before returning the callback
result, including an error.

The root task starts and resumes on the native process's main thread.
During interpretation, ordinary C calls from the root run on the main
thread of the C host process. A child created by `spawn` or `spawn_in`
runs in the worker pool. A child does not inherit the parent's thread.

A worker can run another ready task at a call that can park the
current task. This also applies when the operation completes immediately.
Scheduling alone does not complete a child, publish a claim or end a
borrow. A child can resume on a different worker. [Foreign bindings](syntax.md#c-bindings)
can constrain that choice.

`request_cancel(&task) -> void` sets an idempotent request on that task.
`cancel_requested() -> bool` reads the request of the current execution,
initially false. These operations use the ordering of a sequentially
consistent boolean. A child chooses when to poll and what value to return.
Requesting cancellation of a completed task leaves its stored result intact.
The join obligation also applies after a cancellation request.

```text
let count: Atomic<i64> = atomic(0);
let worker = spawn(|| with (c = &count) atomic_fetch_add(c, 1));
let parent_old = atomic_fetch_add(&count, 1);
let child_old = join(move worker);
```

The two returned values are zero and one in either order. A subsequent
`atomic_load(&count)` returns two.

## 7. Self-Borrow and State-Dependent Movement

### 7.1 Self-Borrow Is a Dependency Relation

A self-borrow occurs when a value stores a loan that depends on its own storage
or on a subobject that would move with it. The expression:

```text
g in Dependencies(Cap(g))
```

is a useful whole-value description. The ledger records possible dependencies on
the relevant storage. It can summarize whether a blocking self-borrow may exist,
but must retain the distinction between inline storage, separate allocations,
and external lenders when that distinction determines an operation's validity.

For example:

```text
g.saved_view -> g.inline_buffer
```

requires the inline buffer's address to remain valid. For a separate allocation,
the required lifetime and address belong to the allocation.

The self-edge records restrictions while the object and its internal borrow
coexist. Cleanup ends the borrow before destroying its source.

### 7.2 The Movement Rule

`MoveOut` examines the storage and access identities that relocation would
invalidate. The operation is valid only if:

1. The source is initialized and the operation has the required access.
2. Each dependency represented as possibly active remains valid after relocation.
3. Resource ownership and all surviving loan relationships remain valid afterward.

The move consumes the supplied exclusive authority while respecting dependent
loans, including those stored inside the value.

Moving an outer aggregate checks all inline storage that moves with it. Moving
an owning handle checks the handle's relocation and preserves the separate
allocation. A valid move transfers authority to the destination binding.

Move validity is determined for each operation from its current environment.

### 7.3 Creation, Suspension, and Completion

Generator creation captures arguments and constructs a suspended computation.
Body execution starts at the first resume. Moved captures pass their move checks;
borrowed captures retain their source dependencies.

Before the first resume, the frame's stored borrow state comes from its captures.
It can move, enter an aggregate, or return from a factory when those dependencies
and any incoming loans permit the operation:

```text
let @g = each_mut(&mut array);
```

Captured external roots also constrain how long the frame can live.

A resume can create internal loans that remain across suspension. While those
loans require the frame's inline addresses, the frame cannot move. Ending all such
loans can make movement valid again. Completion permits movement only if its
summary establishes that no remaining dependency prevents it.

If resume has several possible post-states, the caller uses their conservative
summary. A possible internal address dependency is sufficient to block a move.
Definite cleanup or a specified variant refinement can remove that restriction.

### 7.4 Resuming an Owner of Internal Loans

Exclusive receiver access transports the owned capability package, including
suspended parent permissions and active children. This lets the computation
continue through its existing internal loans.

The resumed computation can use a stored child loan, modify disjoint available
fields, or end a child loan. A whole-frame move requires the addresses needed by
surviving loans to remain valid.

The retained-reference effects can be rendered as:

```text
Some: retain the receiver loan and the yielded child permission
None: apply the completion state proved by the resume summary
```

The generated summary records the retained destinations and the delegation of
exclusive permission between them.

A retained internal loan and a yielded projection can form a chain:

```text
frame storage -> stored internal loan -> yielded child loan
```

Ending the yielded child restores access to its internal parent. The frame can
remain address-locked until the internal parent loan also ends.

An outward loan held by the caller prevents conflicting re-entry into the receiver.

### 7.5 Two Generator Behaviors

A generator that only retains an external array and an integer index can use:

```text
gen each_mut<T>(arr: &mut Array<T>) -> &mut T {
    let @i: usize = 0;
    while (i < len(&(*arr)[..])) {
        yield &mut (*arr)[i];
        i += 1;
    }
}
```

After a yielded projection ends, this frame has no internal address dependency
from these operations. It can move if no other loan prevents movement. The external
array remains borrowed by the frame.

A generator that keeps a view into its inline scratch storage behaves differently:

```text
gen scratch_mut() -> &mut u8 {
    let @scratch: [u8; 32] = zeroed();
    let saved = &mut scratch[..];
    let @i: usize = 0;
    while (i < len(&*saved)) {
        yield &mut (*saved)[i];
        i += 1;
    }
}
```

At suspension, `saved` needs the address of the frame's `scratch` storage. That
internal loan remains active after the yielded projection ends, so it blocks a
frame move. Normal completion ends the loan and destroys the locals in dependency
order. The two generators thus acquire different movement restrictions from
their respective bodies.

### 7.6 Movement Before and After Resume

```text
fn step_and_return<T, G>(
    @g: G,
    @step: fn(&mut G) -> Option<&mut T>,
) -> G {
    {
        let item = step(&mut g);
    }
    move g
}
```

The `step` parameter supplies the resume operation for `G`. The ordinary generic
definition can pass type checking. Its summary includes both the incoming move
and the move after applying the concrete operation summary.

A call can succeed for a generator whose resume leaves no blocking dependency.
A call can fail for a fresh self-borrowing generator even though the incoming move
was valid: resume creates the internal loan, and the final move is then invalid.

### 7.7 Conditional Resume and Definite Cleanup

Here, `clear_frame` performs cleanup in place. Its summary guarantees that the
frame's internal address dependencies have ended on normal return.

```text
let @g = scratch_mut();

while (has_more_events()) {
    if (cond_A) {
        let _ = next(&mut g);
    }
    if (cond_B) {
        clear_frame(&mut g);
    }
}

return move g;
```

The checker rejects the final move. Resume can leave an internal loan, and the
cleanup branch can be skipped. The summary retains that possibility at the loop
exit, including when the loop can execute zero times.

For this check, a derived `MaySelfBorrow(g)` fact suffices. Creation starts with
that fact absent. A possible retained self-borrow sets it; definite cleanup
clears it. A join retains it if any incoming alternative has it. An absent fact
only removes this restriction; initialization, access, and external loans still
constrain movement.

Unconditional valid cleanup after the loop clears the internal-loan restriction.
The guarantee also crosses a function boundary. Let `run_events` contain the
event loop above without the final move, and let `MyGen` name the concrete frame
type:

```text
fn finish(g: &mut MyGen) -> void {
    run_events(&mut *g);
    clear_frame(&mut *g);
}
```

The summary of `finish` applies the cleanup effect of `clear_frame` after the
possible loans from `run_events`. Every return carries the cleanup guarantee.
An abort has no returning state. A fallible version must specify the state for each `Result`
variant and check cleanup on each returning path.

## 8. Generator Interfaces, Storage, and Recursion

### 8.1 Lending Interface

The prelude declares the operation and its frame implementation in source.

```text
struct Frame<G>;
interface<I -> Item> fn next(it: &mut I) -> Option<Item> = .next;
interface Iterator<Item> = next<Item>;
impl<G, Item> next<Item>(it: &mut Frame<G>);
```

A generator declaration and its type arguments identify its frame type. Its
yield type determines `Item`. A call to the frame implementation emits MIR
`GeneratorResume`. A call to a user implementation executes its checked body.
Both operation summaries record the receiver state on each result variant.
A frame that has completed returns `None` on every subsequent call.

A yielded reference keeps its target alive. A reference into frame storage can
prevent relocation of the frame. A loan on caller-owned storage can outlive a
move of the frame when no dependency requires its old address. The checker
also tracks references retained inside the suspended frame.

A shared reference to caller-owned storage can survive another resume,
completion or destruction of the generator when its entire grant chain
is shared. The caller must keep the source alive and unchanged for the
lifetime of each reference. This also applies to a slice that a generator
returns from a shared input. A shared reborrow through an exclusive input
still blocks re-entry. A reference to storage owned by the frame or a
nested generator also blocks re-entry until the caller releases the item.

### 8.2 Dynamic Dispatch with Retained Capability Flow

A bound selects the implementation for a concrete iterator type. A borrowed
dynamic view can select among several implementations at run time.

```text
fn static_step<I: Iterator<Item = _>>(it: &mut I) -> Option<Item> {
    next(&mut *it)
}
fn dynamic_step(@it: &mut dyn Iterator<i64>) -> Option<i64> {
    it.next()
}
```

The caller owns the cursor in both examples. The dynamic view holds an
exclusive reference to the concrete cursor. Dispatch reborrows the receiver
and applies the selected operation's checked effects.

### 8.3 Composition

```text
gen zip<T, U, G1, G2>(
    g1: &mut G1,
    g2: &mut G2,
    @step1: fn(&mut G1) -> Option<&mut T>,
    @step2: fn(&mut G2) -> Option<&mut U>,
) -> (&mut T, &mut U) {
    while (true) {
        match ((step1(&mut *g1), step2(&mut *g2))) {
            (Option::Some(x), Option::Some(y)) => {
                yield (move x, move y);
            },
            _ => { break; },
        }
    }
}
```

The zip frame retains two borrowed frames and their supplied resume operations.
Child projections remain live while zip is suspended. The outward result delegates
those permissions further.
The checker establishes compatibility from the projections' source permissions.

If either child completes, any other temporary projection ends before cleanup.
Movement of zip and its children follows the dependencies in their resulting
ledgers, including retained receiver loans.

### 8.4 Storage and Factories

Borrowing values can use stack, heap, arena, or caller-provided storage. Their
owners must preserve the dependencies for the values' lifetimes.

A fresh frame can be constructed, moved into owned storage, and then resumed:

```text
let g = scratch_mut();
let @owner = box(move g);
```

After the boxed frame acquires a self-borrow, its allocation stays at the same
address when the handle moves. The handle's own dependencies govern that move.
Releasing the allocation requires valid frame destruction first.

Boxing an already address-locked frame is rejected because the move into the
allocation would invalidate its address dependency.

A factory can return a fresh frame through an ordinary return. A factory that
resumes the frame before returning must also satisfy the resulting move check.

### 8.5 Recursive Suspension

Generators can advance a child frame and yield its items. The checker currently
rejects a recursive generator that retains an inline child of its own type and
iterates over that child across a yield.

A recursive generator keeps ancestor state while a child is suspended. An inline
child of the same frame type would require unbounded storage:

```text
struct TraverseFrame {
    parent_state: ParentState;
    child: TraverseFrame;
}
```

An indirect child gives each frame a finite layout:

```text
struct TraverseFrame {
    parent_state: ParentState;
    child: Option<Box<TraverseFrame>>;
}
```

A child can be created while it has no internal self-borrow, moved into its
allocation, and resumed there. A child that borrows parent storage adds the actual
parent dependency. That storage must remain valid and address-stable while the
child needs it.

Early termination destroys the active child chain and releases loans before their
sources become invalid. Each recursive call uses the same summary rules as an
ordinary call.

Section 9.2 summarizes the recursive frame and loan relationships, retaining
lender restrictions and the cleanup requirements of the child chain.

Another traversal uses one frame and an explicit work stack:

```text
struct Visit {
    node: NodeId;
    phase: Phase;
}
```

The frame owns `Array<Visit>` and borrows the tree. Each yielded payload is a
scoped projection. A caller-provided work buffer can replace dynamic storage if
the API defines the capacity limit and failure behavior.

Index-based traversal requires pending node identities to remain valid. An API
that permits topology changes through yielded access must also define how those
changes affect pending handles and traversal order.

### 8.6 Opaque Foreign Generators

For an external implementation with no available body or generated summary, the
checker requires an imported contract that conservatively covers the operation.

For the resume operation `fn(&mut G) -> Option<&mut T>`, the lending contract
specifies that a yielded result retains an
exclusive loan of the receiver. That loan blocks conflicting resume, destruction,
and relocation of the receiver until the result ends. Stored external lender
dependencies also remain in force. The internal state remains conservative on
`None`.

An opaque payload is accessed through an owning allocation or borrowed pointer.
Its conservative state permits internal self-borrows, so the payload remains
address-stable. Relocation and by-value unboxing are rejected. Recovering a
concrete ordinary type preserves the existing capability state.

Moving the box handle preserves the payload address. The checker evaluates
dependencies on the handle, loans of the payload, and allocation destruction
against their respective storage locations.

Foreign implementations preserve captured-view sources and retain loans only in
the destinations covered by their imported contracts. They respect the caller's
permissions and destroy address-dependent state in place. A cleanup operation
releases entry resources only under a validated postcondition. An adapter or
applicable compiler metadata supplies that contract and its preconditions.

## 9. Control Flow, Destruction, and Scope Exit

### 9.1 Conservative Branch Joins

Summary evaluation combines the possible states of a branch:

```text
if (condition) {
    return move pair.left;
} else {
    return move pair.right;
}
```

If the condition is unknown, the result may come from either field. Its summary
includes both possible lender dependencies and guarantees that hold for either
result. A possible dependency on a short-lived local restricts the result to
that local's scope.

Joins follow these rules:

- Join corresponding record fields. Keep unaffected fields separate.
- Include a possible dependency or restriction from either predecessor.
- Retain initialization, access, and cleanup guarantees only where all applicable
  predecessors establish them.
- Retain a separation relation when every predecessor establishes that relation
  between the corresponding output places or resource groups.
- Join possible method implementations together with their applicable receiver
  and capture states. Retain only guarantees valid for the resulting alternatives.
- Preserve the effects associated with a return variant when a later match can
  select that variant. Keep alternative ownership states mutually exclusive.

Joining identical states preserves the state. The checker also checks condition
evaluation and each intermediate operation in the branches.

For example, suppose `x` and `y` own separate permissions before a branch. One
branch swaps them and the other leaves them in place. The join can retain that
`x` and `y` are separate because both branches establish that fact. Their source
identities can remain unknown.

Field projection selects one component. An unknown choice between fields combines
their possible dependencies.

#### Automatic scalar analysis

One set of rules applies to all programs, including programs with no Lean
proofs. The checker uses scalar facts to answer specific ownership questions
in the current function. It can exclude an impossible control-flow edge,
end a borrow before a write, or distinguish two selections of one array.
The caller supplies no hints. [Chapter 2A](../skills/some-lang/references/02a-conditions.md)
works through the conditions at a read, a write and a borrow.

**Values.** Each integer or Boolean parameter starts with an unknown value
of its declared type. A local binding keeps the value of its initializer.
A copy keeps the same value. A direct assignment gives the destination
the value of the right operand. For example, after `let old = i; i += 1;`,
the relation `i == old + 1` holds wherever the addition succeeded.

The checker uses the following relations.

| Source operation | Information available after evaluation |
| --- | --- |
| Integer literal, unary sign, addition, subtraction | The corresponding mathematical integer expression |
| Multiplication with a constant integer operand | The constant times the other operand |
| Integer conversion | The same integer within the target type's range |
| Integer comparisons | Equality, inequality and order of the two values |
| Boolean equality, inequality, `!`, `&&`, `\|\|` | The Boolean result with the source evaluation order |
| Other integer or Boolean result, including an ordinary call or a projected load | A fresh value of the result type |

An integer literal is a constant. Copies and arithmetic on constants can
also supply a constant. A test such as `i == 3` constrains the value of
`i`. The test does not turn `i * j` into multiplication by a constant.

The checker uses the full signed or unsigned range of each integer type.
An operation that would abort cannot contribute an out-of-range result to
the next operation. The checker tests whether an operation can overflow
before it uses the successful result. These rules preserve the order of
intermediate checks. In particular, simplifying the final sum cannot
remove an earlier overflow.

A fresh value has an identity. If `z` holds the result of `i * j` for two
unknown integers, `z == 0` and `z != 0` still cover every case. Two separate
evaluations of the product supply no such relation. The same rule applies
to division, remainder, shifts and bit operations. Each floating-point
comparison supplies a fresh Boolean. Bind that Boolean to reuse it.

**Control flow.** A true edge supplies the condition. A false edge supplies
its negation. Nested tests accumulate the facts on the path to the access.
Only paths that continue past a `return`, `break`, `continue` or abort can
contribute facts at a subsequent operation.

In a condition, `a && b` evaluates `b` only on the true edge of `a`.
The expression `a || b` evaluates `b` only on the false edge. Negation
exchanges the two destinations. Thus the call to `use_value` below sees
the same conditions in both forms, including the effects of evaluating
the operands in order.

```text
if (a && b) { use_value(); }
if (a) { if (b) { use_value(); } }
```

At a join, a binding retains a common definition. Different definitions
give the binding a fresh value. A conditional expression supplies the
value of the selected arm. Consider these two declarations.

```text
let x = if (ready) { 1 } else { 2 };
let @y = 2;
if (ready) { y = 1; }
```

After the join, the checker can relate `x == 1` to `ready`. It can use
`y == 1` and `y != 1` as complementary tests of the same value, but it
cannot recover `ready` from `y == 1`. The checker tracks initialization
separately. Two assignments under complementary conditions can initialize
a binding even when they assign different numbers.

**Effects.** An exclusive borrow of a local permits a new value at that
location. The checker stops using the old definition for subsequent reads
of that local. Copies made before the borrow retain their values. Later
borrows cannot change earlier evaluations. An operation on unrelated
storage preserves the current facts.

The checker does not expand an ordinary function body to find a relation
between its scalar arguments and its result. A direct comparison `i != j`
can distinguish two array elements. A call to a helper that returns
`i != j` supplies an unknown Boolean. Saving that Boolean lets later tests
use the same result. The ordinary call rules still transport permissions,
known Boolean arguments, selected indices and the origins of counts.

Each loop header starts a new region. The condition supplies facts for
the current iteration. The checker does not infer arithmetic invariants
from previous iterations. The resource fixed point in Section 9.2 still
accounts for loans, vacancies and obligations that cross an iteration.

The resource checker also tracks small counters for three specific
questions. Can a loop move a field while it is vacant? Can a read of a
fixed array element see a vacancy? Which suspension follows each resume
of a generator? This rule applies to direct fields and elements of
unaliased, named owners. It follows Boolean literals, integer literals from
0 through 127, copies, direct assignments, addition, `==` and `<`.
It treats sums of 128 or more as one range. If a test has two possible
outcomes, both paths must satisfy the access check. The checker records
an exact suspension sequence only for a single terminating path with
known branch outcomes and no calls. These counters supply no general
arithmetic facts outside the loop.

**Decisions.** The checker uses facts at the operation that needs them.

| Operation | What the scalar facts can establish |
| --- | --- |
| Branch | An arm is unreachable when no input satisfies the path and the arm's condition. |
| Read | Every path to the read initializes the binding. |
| Last use of a reference | No continuing path needs the old reference. The compiler can release its loan. |
| Checked integer operation | All inputs that reach the operation fit the result type after evaluation. The operation cannot add an overflow to the function's abort summary. |
| Index, slice bound, `remove` or `split_at` position | All paths give the evaluated position the same value. The checker can use a fixed position. |
| Borrow, move or later access | The evaluated half-open intervals in the same sequence are disjoint. A later change to the index cannot move an existing loan or vacancy. |
| [Local assumption](unsafe-assumptions.md) | If the selections must overlap or the element must be vacant, the checker can refute the claim. |

A possible overlap alone does not refute an explicit assumption. The
author remains responsible for the claim. A separation result cannot
remove the runtime bounds check or authorize relocation of the owner.

If the available facts do not establish a required permission, the
checker reports the failed ownership check. A tool failure or exhausted
analysis resource stops compilation with a separate diagnostic. A
[diagnostic counterexample](../skills/some-lang/references/13-projects.md#checking-a-possible-counterexample)
can illustrate a rejected path. The search for an example has no effect on
acceptance.

### 9.2 Loops and Recursive Summaries

Loops and recursive calls compute stable conservative summaries over abstract
resource facts. The type graph fixes the slots; array and recursive backedges
revisit their family schemas.

The facts in those slots also have bounded abstract growth. They record storage
and borrow origins, family relationships, and operation-summary references.
Runtime instances retain distinct ownership through the family rules in
Section 2.2.

Control-flow backedges join these facts. Finite-height growth and monotone
transfer rules make the iteration converge under the schema and summary
conditions in Section 11. Those conditions also apply to higher-order calls,
erased implementations, and recursive type instantiation.

#### Loop Boundaries

The checker combines entry facts with facts from each backedge, applies the body
transfers, and repeats until the abstract summary is stable. It checks operations
against that stable summary. Loop exits, `break`, and explicit returns, including
`Err`, apply their own transfers and cleanup. An abort terminates the process.
Every retained alternative participates in the checks.

Loans that end before a backedge are removed from the live state. Possible
self-borrows use the joins in Section 7.7. Permission permutations retain common
separation facts while their original source identities can become unknown.

Growing view collections use the rules in Sections 5.6 and 6.3. Their summaries
retain lender restrictions, distinct ownership, and separation facts. Unknown
element selection receives the collection's common guarantees.

Each operation requires the permissions supplied by the summary. A possible
blocking dependency or missing permission causes rejection, with a diagnostic
that identifies the relevant rule and state.

#### Recursive Calls

Each recursive call uses the function's inferred capability interface with actual
arguments substituted for formal inputs. Mutually recursive functions have
related summaries. The analysis propagates their possible effects and required
checks until the abstract interfaces are stable.

For example, `swap_fields` below consumes a pair and constructs a pair with its
two fields exchanged:

```text
fn pick<T>(p: Pair<T, T>, n: i64) -> T {
    if (n <= 0) {
        return take_left(move p);
    }
    let q = swap_fields(move p);
    pick(move q, n - 1)
}
```

The base branch returns the input's left field. Substitution through the recursive
branch adds the right field as another possible source. Further substitution
adds no source. The resulting interface returns either field and retains the
associated move and destruction requirements. The source remains unknown for a
given `n`. Passing `p` unchanged would preserve a left-only source relation.

Recursive field access follows the existing type-schema backedges. A value
selected from a recursive family uses that family's element or node-role facts,
including its possible lenders. Fixed nonrecursive fields retain separate slots
through transparent wrappers.

Virtual calls use the operation-summary parameters attached to receiver slots.
Recursive summaries form a graph of references. Branches and container updates
join their effects together with the receiver state.

Recursive summaries check operations inside calls as well as their return
effects. These checks apply to both returning and non-returning paths. Runtime
instances remain distinct family members, and cleanup releases the resources
of the affected member.

### 9.3 Destruction and Failure

Recoverable failure is an ordinary `Result<T, E>` value. Both `Ok` and `Err` return
through the usual control-flow rules. Each variant carries its payload state and
the corresponding post-state of affected places. The language has no `throw`,
`catch`, panic, or stack unwinding.

For ordinary `&mut T`, every returning variant must establish `Full`. This includes
`Err`, early returns, and returns generated by error propagation. Returning an error
can change the value or its capabilities, but cannot weaken this initialization
contract. There is no promise to restore the old value or undo external effects.

The `?` operator evaluates its operand once. It unwraps `Ok` or returns `Err` from
the enclosing function. The generated return performs the same cleanup and checks
the same outgoing contracts as an explicit return. It does not add a recovery
action for a vacant argument.

Thus `foo(&mut (*self).data)?` cannot introduce a vacancy in `(*self).data` on its error
edge: an accepted ordinary `&mut T` call guarantees that the field is initialized.
Other cleanup, dependency, and enclosing-return requirements still apply. Matching
or ignoring the result does not change this initialization guarantee.

Only an explicit `vacant` parameter permits vacancies on `Err`. The caller
must opt in at the call site and use the variant-conditioned post-state. Consider
the following expression inside a function with ordinary `self: &mut State`:

```text
try_update_vacant(vacant &mut (*self).data, move f)?;
```

If the `Err` branch is reachable, this expression attempts to return with
`(*self).data` vacant. The enclosing receiver is then not fully initialized. The
compiler rejects that return, even if the receiver itself was never moved.
An explicit match can restore the field before returning the error, as in
Section 5.1.

A vacancy can propagate through an enclosing `vacant` error contract when
the actual post-state and cleanup satisfy that contract. It cannot propagate
through an ordinary `&mut T` boundary or be hidden by summary inference, a callback,
virtual dispatch, or `?`. Vacant local storage still uses state-aware cleanup.

`Drop` runs destruction at the value's current storage. It can end a stored
self-borrow before destroying that borrow's source.

A suspended frame uses the cleanup path associated with its suspension state.
That path destroys live locals and owned children in dependency order.

Outward projections must end before their lenders are destroyed.

Cleanup distinguishes initialized storage from vacant storage. It destroys only
the values that are present. When the distinction remains dynamic, the implementation
retains the initialization information required for conditional cleanup. A custom
destructor that requires a complete object cannot run on a partially vacant object;
the preceding path must restore its precondition or use another valid cleanup path.

Automatic destruction has no recoverable error return. A fallible close or commit
operation returns `Result` explicitly before destruction. A destructor can complete,
diverge, or abort under its summary; it cannot inject an exception into its caller.

Destroying a value and constructing a replacement at the same address is an
in-place state transition. `replace` instead moves the old value to its result
and checks that relocation.

`abort() -> never` is a terminal transition for the entire process. It does not
return a package, run language destructors, or enter a recovery handler. It must
not invoke language callbacks that inspect an intermediate state. No thread or
task in that process continues after the terminal transition. All reachable
operations before abort still require valid permissions and dependencies.
An abort does not roll back effects already made visible outside the process.

This terminal semantics allows an exclusive slot to remain vacant at abort. It
does not allow a task-local abort to abandon a hole while other executions continue.
Recoverable cancellation uses an explicit result and a valid package handoff.

In the examples, `require(condition)` tests the condition and aborts if it is false.
A recoverable check uses a `Result` operation. Allocation and indexing APIs specify
their error or abort behavior; neither form can cause implicit unwinding. A foreign
boundary must prevent foreign exceptions or nonlocal jumps from unwinding through
language frames. Any recovery occurs inside the boundary adapter and returns an
ordinary result.

### 9.4 Escape Checks

A reference holder is live if a continuing path can use its current value.
A loop can use a reference again on the next iteration. An assignment to
the whole holder replaces its old value. A call that returns a reborrow
transfers a dependency to the result. After the last use of a local
reference, the compiler can end that holder's loan before scope exit.
Other holders and surviving reborrows retain their own requirements.

An explicit drop uses the holder. A value with a destructor can use its
fields during cleanup. Last-use analysis preserves the point at which the
destructor runs.

At every scope exit, each surviving value must retain only dependencies whose
storage and lenders remain valid. Internal cleanup is checked before the storage
it releases becomes unavailable.

A callee-local root retains its identity and scope through capability parameters
and wrappers.

For example, the ordinary types of a function returning a view of a local buffer
can match. Its flow still fails when `ExitScope` observes that the returned term
needs storage destroyed by that exit.

An outer binding may temporarily contain a view of an inner local if every exit
ends the view before destroying the local. Assignment and cleanup update its
capability state to establish this condition.

These checks apply to every continuing exit, including explicit `Err` returns.
Process abort has no surviving language state and performs no scope cleanup.

## 10. Example Judgments

These examples show the judgments produced by the rules above.

| Case | Result |
| --- | --- |
| Define ordinary `replace<T>` | Accept ordinary types and derive its move-and-store summary. |
| Call `replace` on unborrowed integers | Accept; stored borrow terms are empty. |
| Call `replace` while a conflicting external loan retains the slot | Reject despite an empty inner coeffect. |
| Call `replace` on a fresh, otherwise unborrowed generator | Accept if its captures and actual move satisfy the ledger rules. |
| Call `replace` on a frame with a live loan into relocated inline storage | Reject at the move operation. |
| Use the same ordinary generator type in both preceding calls | Permit different verdicts for different capability states. |
| Move a suspended generator with no blocking internal or outward loan | Accept. |
| Move a containing aggregate whose inline frame remains address-locked | Reject. |
| Move a handle to a separately allocated address-locked frame | Accept if no dependency retains the handle itself. |
| Move an address-locked frame into a new allocation | Reject. |
| Resume through the frame's owned internal loan package | Accept if every operation uses valid available permission. |
| Resume while a yielded receiver-retaining projection is live | Reject. |
| Return a fresh generator from a factory | Accept subject to captured-root escape checks. |
| Resume a fresh self-borrowing generator inside `step_and_return`, then return it | Reject if resume leaves a dependency that the final move invalidates. |
| End the internal loans, then move the frame | Accept when the resulting summary permits all move conditions. |
| Conditionally resume and clear a frame in an event loop, then move it | Reject while an internal address dependency remains possible. |
| Unconditionally perform valid internal-loan cleanup after that loop | Remove that restriction; check other move conditions normally. |
| Call `finish` through its inferred summary | Preserve its definite normal-return cleanup guarantee. |
| Match a completion variant whose summary guarantees internal-loan cleanup | Apply that guarantee on the selected branch. |
| Put independent long and short slices in a pair | Preserve their separate capability terms. |
| Pass that pair through three transparent wrappers | Preserve the same product. |
| Extract the long-lived left slice and end the short-lived right slice | Accept if cleanup preserves the left slice's actual dependencies. |
| Keep the extracted left slice after the independent local root ends | Accept. |
| Keep the right slice after its required local root ends | Reject. |
| Return either field under an unknown condition | Include both possible lender dependencies; retain common access guarantees. |
| Join identical capability states after a branch | Preserve that state, including checks within the branch. |
| Conditionally swap two separate exclusive resources | Preserve their separation; their individual source identities may be unknown. |
| Require loop parity to recover a particular resource source | Use the conservative source summary; reject uses that require the missing distinction. |
| Copy an exclusive capability through a product constructor | Reject. |
| Replace a cursor's slice descriptor with an empty descriptor | Accept if the descriptor move and access are valid. |
| Advance a cursor twice and retain disjoint prefixes | Accept with the partition witnesses and preserved dependencies. |
| Collect successive `advance` results in a loop | Accept under the collection-and-partition rules and ordinary move, bounds, and cleanup checks. |
| Collect shared token views of one external buffer | Accept while the buffer and required permissions remain valid. |
| Take an unknown element from a collection of disjoint mutable slices | Transfer one mutable slice, preserve separation from the remainder, and use possible lender dependencies. |
| Let an unknown selection outlive one of its possible local lenders | Reject. |
| Infer non-overlap from repeated arbitrary index calculations | Reject when no defined operation supplies the required permission. |
| Retain a full mutable slice while returning an independent overlapping slice | Reject. |
| Push a fresh generator frame into an array | Accept if all moves performed by the push are valid. |
| Grow an array that contains an address-locked inline element | Reject if growth would relocate that element. |
| Erase a known generator's ordinary type | Preserve its stored capabilities and applicable method summaries. |
| Pass that value to a visible function taking `&mut DynMutGenerator<T>` | Substitute its operation summaries without requiring capability-specific machine code. |
| Join known implementations in a branch or erased-object array | Join their associated states and virtual-method effects conservatively. |
| Treat a completely unknown foreign payload as free of self-borrow | Reject the unsupported assumption. |
| Move a box handle whose opaque payload may be self-borrowed | Accept if no separate dependency prevents the handle move. |
| Relocate an opaque payload through an erased interface | Reject because the payload may be address-dependent. |
| Borrow differently sized generators through one interface | Accept when their declared summaries justify the operations. |
| Return a wrapped view of callee-local storage | Reject at scope exit. |
| Recursively embed an unbounded suspended frame chain inline | Reject the invalid layout. |
| Use owned indirect child frames with valid dependency and cleanup flows | Accept. |
| Infer the recursive `pick` summary | Return either input field without determining parity; retain move and drop checks. |
| Grow an array or nominal list | Update its type-defined element or node-role slots without growing a capability tree. |
| Store independent lists in two fields of a pair | Keep separate family states despite their identical ordinary types. |
| Infer referent separation only from a common element type | Reject; separation must follow valid resource operations. |
| Compute a replacement with a callback of type `T -> T` | Accept when moves and callback access are valid; every returning callback supplies the replacement. |
| Return `Err` with an ordinary `&mut T` target vacant | Reject the returning path; ordinary `&mut T` requires `Full` on every return. |
| Propagate `foo(&mut (*self).data)?` | Preserve initialization of the field; check the remaining cleanup and return obligations. |
| Return `Err` after consuming the target of a `vacant` parameter | Permit the declared error post-state and retain its affected field states. |
| Return `Ok` with a `vacant` target vacant | Reject; the weaker convention still requires `Full` on success. |
| Pass an unmarked reference argument to a `vacant` parameter | Reject the implicit weakening; require explicit `vacant` at the call site. |
| Propagate a vacant field through ordinary `self: &mut State` with `?` | Reject the enclosing error return until the receiver is fully initialized. |
| Ignore the result of a `vacant` call and read a possibly vacant slot | Reject until the slot is definitely restored. |
| Abort while an exclusively controlled slot is vacant | Permit the terminal process exit; all preceding accesses must still be safe. |
| Cancel a task by silently unwinding an active frame | Unsupported; cancellation requires a defined cooperative transition. |
| Partition disjoint matrix rows with an ordinary stable classifier | Preserve member ownership and derive separation between the output groups. |
| Regroup overlapping shared views by their indices | Preserve shared access; do not infer disjoint referent footprints. |
| Recombine parts into their original complete view | Require compatible authority, provenance, coverage, and the view's layout conditions. |
| Claim a shared package containing an address-dependent payload | Permit in-place control transfer when the protocol and lifetime claims are valid. |
| Publish a vacant package to a shared slot that requires `Full` | Reject until the package is restored. |
| Retain another owning request handle | Add a lifetime claim without duplicating payload access authority. |
| Drop a task handle while its frame still borrows scoped storage | Do not treat the frame as completed or the loan as ended. |

## 11. Semantics and Formalization

This section specifies a candidate finite abstraction for the rules above. It
defines the analysis state, family relations, movement checks, and summary space.
It also states the proof obligations that remain before the language has a full
memory-safety theorem. Finiteness alone does not establish soundness.

The concrete reference model is a well-typed machine with storage, execution
frames, resource groups, affine permissions, loans, and cleanup. Its steps include
ordinary frame execution and atomic handoff or lifetime transitions. `Result`
variants are ordinary return outcomes. Process abort is a defined terminal outcome
without a successor language state. There is no stack unwinding.

Invalid access, use after lifetime end, unauthorized permission duplication, and
conflicting concurrent access are unsafe outcomes. Foreign code, scheduling,
memory management, and shared operations must satisfy their declared contracts.
The concurrency obligations below extend the sequential simulation argument.

### 11.1 Finite Schemas and Their Limits

For each admitted ordinary type, construct a finite rooted role graph:

$$
\mathcal G_T=(S_T,E_T,s_T).
$$

An edge records a field, variant payload, indirect payload, or family-membership
role. A slot describes a role in a value. It does not name a concrete allocation
or a particular iteration of a loop.

Use the following construction rules:

1. Give each fixed product occurrence separate field slots. Preserve these slots
   through transparent wrappers and finite chains of indirect payloads.
2. Give each array occurrence an element-family schema. Its number of members is
   independent of its schema size. A nested array has another element-family
   schema; repeated use of the name `Array` does not itself create a backedge.
3. Close nominal recursion only at an equivalent active schema state on the
   current expansion path. The state includes the constructor and its relevant
   type-argument substitution. Sibling occurrences start separate expansions.
4. Represent a generic payload that the body cannot inspect by an opaque port.
   Whole-value operations act on that port. An allowed projection uses the shape
   supplied by the ordinary type or interface constraint.
5. Give callable and erased values finite opaque ports and operation references.
   Available implementations have finite capture-role schemas. Recursive capture
   and interface edges return to those schemas instead of copying their bodies.

Thus `Pair<List<T>, List<T>>` has independent left and right families. A list
family has a common role for node values. Nested arrays retain distinct levels.
The fixed fields of `Wrapper<Box<Wrapper<Pair<A, B>>>>` remain separate unless
an enclosing family already summarizes their runtime occurrences.

Matching constructor names is insufficient. For example, the expansion
`Nest<T> -> Nest<Pair<T, T>>` changes its type arguments on each traversal.
Finite physical layout does not by itself make that expansion regular. This
construction requires a finite regular schema after opaque ports are introduced.
An implementation that admits other recursive types must specify a sound finite
quotient for them. It cannot silently merge all occurrences of `Nest`.

The same condition applies to polymorphic recursion and implementation discovery.
Summary inference must not generate an unbounded sequence of type specializations
or new summary identities. Each checking unit uses a finite set of body identities,
imported references, and formal operation ports. An unknown foreign implementation
uses the contract from Section 8.6.

Let $S$ be the union of the role slots for the typed function, its boundary,
and its finite intermediate bindings. Allocate any selection slots before solving
control flow. Reuse these slots on backedges. The set $S$ is then finite under
the schema conditions above.

### 11.2 Concrete Instances and Bounded Observations

Concrete executions can create arbitrarily many objects and loans. Each concrete
instance has its own identity. The abstraction maps these identities to finite
origins and roles; it does not identify their ownership tokens.

For a concrete state $c$, let $\operatorname{Members}_c(s)$ be the runtime
occurrences represented by slot $s$. An exact slot represents at most one
occurrence. A family slot can represent any finite number. The distinction applies
to the current abstract state, not only to the slot's ordinary type. A record
inside an unknown array element can still represent many records.

Use a fixed finite vocabulary:

| Symbols | Meaning |
| --- | --- |
| $S$ | Value, field, family, and boundary roles. |
| $B$ | Abstract storage-cell and allocation origins. |
| $L$ | Loan origins from borrow sites, delegation sites, and input ports. |
| $K$ | Formal input-capability ports. |
| $J$ | Body identities, imported operation references, and formal operation ports. |

A loan origin is a static label. Its targets, address requirements, parent loans,
and holders are state facts. They are not fresh components of its name. Repeated
execution of one borrow site can leave several concrete loans with the same
abstract origin.

Reserved selection roles also have reserved storage and loan roles. Selecting a
member can distinguish its instances from residual instances of the same origin.
Keep possible aliases and parent edges during that split. Before reusing a
selection role, end its old instances or fold every surviving instance into the
appropriate residual family. An escaped instance cannot disappear when a role
is reused on the next iteration.

Storage observations distinguish these facts:

- A cell has an address, including a cell inside a separate allocation.
- An allocation has a lifetime and a stable identity until it is released or
  replaced by an operation such as array growth.
- A value can own an allocation through a handle whose own cell is elsewhere.

For example, `Cell(a, payload.saved)` names an abstract cell role inside allocation
origin `a`; `Allocation(a)` names the allocation's lifetime. A borrow of that cell
needs its address and the allocation's lifetime. It does not necessarily need the
address of the owning handle.

Allocation sites also represent families. Two allocations from one site do not
become the same object. Fresh allocation establishes a distinct concrete owner;
the abstract family rules retain the corresponding ownership and separation.
Unknown aliasing remains possible unless a rule supplies a separation guarantee.

Call substitution preserves input storage identities. Callee-local and suspended
frame storage use scoped roles with fresh concrete instances. Folding those
instances into a family must preserve their lender and escape obligations. Reusing
a static role never makes a reference to a dead invocation valid.

Add finite origins for resource groups, source domains, handoff slots, and execution
contexts. Creation sites and boundary ports determine these origins. Repeated
threads, claims, and routing instances use families. Protocol labels are finite
states such as `Available` and `Claimed`; a concrete claim count is not a fresh
abstract label for each integer value.

Routing descriptors retain their callable references and captured dependencies
through the existing schema rules. Separation and coverage are facts over fixed
ports. The checker does not construct an unbounded symbolic predicate or split
history each time a loop partitions a family.

### 11.3 The May/Must Domain

Fix two finite sets of atomic observations, $A_{\mathrm{may}}$ and
$A_{\mathrm{must}}$. The sets include the following relations, with arguments
drawn only from the vocabulary in Section 11.2.

Predicate arities and argument roles are fixed before iteration. A separation or
delegation witness is a fact over those roles, not a growing proof tree or a new
symbol for each concrete partition.

| Component | Representative observations |
| --- | --- |
| May dependencies | `Dep(s, b)`, `Dep(s, l)`, and `Dep(s, k)`. |
| May loans | `Live(l)`, `HeldBy(l, s)`, `Target(l, s)`, and `Parent(l, l2)`. |
| May requirements | `NeedsAddress(l, b)`, `NeedsLifetime(l, b)`, and retained lender obligations. |
| May multiplicity | Possible cardinality classes `Zero`, `One`, and `Many` for a role. |
| May initialization | Possible `Full` and `Vacant` states of represented places. |
| May dispatch | Possible implementations with their associated receiver and capture facts. |
| May protocol state | Possible shared-slot states, claim holders, and execution-context dependencies. |
| Must state | Definite initialization and guaranteed control of a capability package. |
| Must permission | Guaranteed ownership, readable access, and writable access. |
| Must relations | Separation, coverage, uniform family guarantees, and required ownership or delegation witnesses. |
| Must protocol facts | Valid lifetime claims, exclusive control, publication requirements, and facts stable under shared transitions. |

Permission facts have distinct meanings. Ownership records responsibility for a
resource and its cleanup. Active access records the operations currently available
on that resource. An owner can retain its ownership while a child loan suspends
direct access. Shared access does not confer ownership or permission to move out
the value. Therefore these facts do not form a chain such as
`Uninit < Locked < Shr < Excl < Own`.

Initialization is separate from permission. A move requires definite initialization,
the authority supplied by its access convention, and valid loan relationships.
Exclusive control of a generator's package can permit resume through stored child
loans without granting unrestricted writes to all frame storage.

Joining `Full` and `Vacant` retains both possible states and loses definite
initialization. A proved vacancy permits a store without destroying a nonexistent
value. Dynamic cleanup must discriminate the actual state before destruction.
An absent initialization guarantee alone does not prove vacancy.

For an aggregate, definite `Full` requires initialization of every component
required by the active schema. A vacant field removes this whole-value guarantee
without removing the initialized states of unrelated fields. Ordinary `&mut T`
return checks use this aggregate predicate, not only the root binding's existence.

Uniform guarantees over family members do not assert nonemptiness. An access to
one exact occurrence also requires its presence, established by its cardinality
facts or by a checked selection. An empty family's vacuous write guarantee cannot
authorize access to a nonexistent element.

The base domain and its non-bottom states are:

$$
D=\{\bot\}\uplus
\left(\mathcal P(A_{\mathrm{may}})\times
\mathcal P(A_{\mathrm{must}})^{\mathrm{op}}\right),
\qquad
\sigma=(M,G),\qquad
M\subseteq A_{\mathrm{may}},\quad G\subseteq A_{\mathrm{must}}.
$$

Here $\bot$ is a distinct unreachable element; the superscript reverses the
must-component order. An empty dependency set does not mean unreachable: a live
integer can have no stored dependencies. The order is:

$$
(M_1,G_1)\sqsubseteq(M_2,G_2)
\quad\Longleftrightarrow\quad
M_1\subseteq M_2\ \land\ G_1\supseteq G_2.
$$

Moving upward adds possible restrictions or removes guarantees. For reachable
states with corresponding slots, the join is:

$$
(M_1,G_1)\sqcup(M_2,G_2)
=(M_1\cup M_2,\;G_1\cap G_2),\qquad
\bot\sqcup\sigma=\sigma.
$$

All components participate, including loan ancestry, dispatch associations,
initialization, and separation. Before joining, align destination roles through
the branch's transfers. If both branches leave `x` separate from `y`, this relation
survives even when the branches exchange their resource sources.

Let $B_m=|A_{\mathrm{may}}|$ and $B_g=|A_{\mathrm{must}}|$. This domain has
at most $1+2^{B_m+B_g}$ elements and height at most $B_m+B_g+2$. These bounds
count the complete vocabulary, including loan and implementation relations.

### 11.4 Separation and Affine Family Ownership

For a runtime capability occurrence $x$, let $\operatorname{Foot}_c(x)$ be
the resource footprint addressed by that capability. This can differ from the
storage of its descriptor. Owning separate slice descriptors does not prove that
their referents are separate.

For distinct slots, define the meaning of a guaranteed separation fact by:

$$
\operatorname{Sep}(s,t)\Longrightarrow
\forall x\in\operatorname{Members}_c(s),\;
\forall y\in\operatorname{Members}_c(t),\quad
\operatorname{Foot}_c(x)\cap\operatorname{Foot}_c(y)=\varnothing.
$$

For the diagonal, exclude the same occurrence:

$$
\operatorname{Sep}(s,s)\Longrightarrow
\forall x,y\in\operatorname{Members}_c(s),\quad
x\ne y\Longrightarrow
\operatorname{Foot}_c(x)\cap\operatorname{Foot}_c(y)=\varnothing.
$$

The diagonal expresses pairwise separation within a family. It holds vacuously
for an empty or singleton family. Cross-family separation quantifies over every
pair of represented members. Separation is symmetric and is not transitive.
Dependencies on a common lender can coexist with proven separation of referents.

Coverage has a separate concrete meaning. For a source-domain instance `d`, let
`I(d)` be its members and `I(d, s)` the members held by output role `s`. Then:

$$
\operatorname{Cover}(o,a,b)\Longrightarrow
\forall d\in\operatorname{Domains}_c(o),\quad
I(d)=I(d,a)\uplus I(d,b).
$$

This guarantee is indexed by concrete source instances. Equal abstract origin
labels alone do not establish common provenance. Recombination also requires the
member permissions, compatible loan contexts, and the output layout contract.
Releasing one part can invalidate coverage even when separation survives.

Separation does not create permission. Every member still needs a valid affine
token, and the owner must transfer or delegate that token. An arbitrary index
calculation cannot manufacture an independent exclusive slice from a family fact.

The following rules describe successful permission transfers. Each rule also
checks initialization, access, movement, lender validity, and its explicit error
or abort behavior. Splitting is one direction of `Repartition`.

**Consuming split.** For an exact occurrence `whole`, a checked partition consumes
its permission and returns exact occurrences `head` and `tail`. Their footprints
are disjoint subparts of the consumed footprint. Both retain its required lenders.
For each unaffected external group $x$:

$$
\operatorname{Sep}(x,\mathrm{whole})
\Longrightarrow
\operatorname{Sep}'(x,\mathrm{head})\land
\operatorname{Sep}'(x,\mathrm{tail}).
$$

Also establish $\operatorname{Sep}'(\mathrm{head},\mathrm{tail})$. Consume the
source token; do not leave a usable whole permission beside its parts. If the
source is a family member, select that member under the rules below first.

For an exact partition, establish coverage of the original source domain by the
two outputs. A consuming recombination removes the input permissions and forms
their compatible union. Restoring the original whole additionally requires its
coverage witness. A stable routing partition from Section 6.6 supplies membership
coverage and inherits footprint separation when the input family guarantees it.

**Insertion.** Let $F$ be the old element family and $i$ one transferred
occurrence. The new family denotes $F\cup\{i\}$. A conservative transfer is:

$$
\begin{aligned}
\operatorname{Dep}'(F)&=\operatorname{Dep}(F)\cup\operatorname{Dep}(i),\\
\operatorname{Sep}'(F,F)&=
  \operatorname{Sep}(F,F)\land\operatorname{Sep}(F,i),\\
\operatorname{Sep}'(F,y)&=
  \operatorname{Sep}(F,y)\land\operatorname{Sep}(i,y).
\end{aligned}
$$

The last equation applies to unaffected external groups $y$. The Boolean
equations define guarantees retained by this rule. Failure to retain a guarantee
does not prove concrete overlap. Insertion consumes the item binding and combines
uniform access guarantees only when they hold for both old and new members.

If the incoming group can contain several members, its own diagonal separation
is an additional requirement. This is also the rule for folding several exact
slots into a family: preserve internal guarantees for each group and require
cross-group guarantees. A rename that merges slots cannot merely rename `Sep`.

**Selection and removal.** A finite selection slot can represent one chosen member
while a residual family represents the others. This operation is called
materialization. It uses a slot reserved for the relevant program point.
A consuming removal transfers one token to the selected slot. If the original
family had diagonal separation, the selected member is separate from the residual
family. A borrow creates a child token and retains the corresponding lender;
it does not transfer the owner's token.

Possible dependencies remain on the residual family unless the checker proves
that no residual member needs them. Ending one loan instance cannot erase every
instance with the same static loan origin. Folding a selected member back into
a family uses the insertion or group-fold rules.

Empty families have no member dependencies and satisfy separation from every
existing group. Valid destruction of every member can re-establish that state.
The domain can lose emptiness at a loop join while retaining uniform member
permission and diagonal separation.

### 11.5 The Cursor Loop Invariant

Use $P$ for `parts.elem` and $C$ for `cursor.buf`. For the external-buffer
case in Section 6.3, the relevant invariant is:

$$
I=\operatorname{Sep}(P,P)\land\operatorname{Sep}(P,C).
$$

The invariant also requires valid member permissions, preserved lender lifetimes,
and an initialized cursor. Initially `parts` is empty, so the separation facts
hold vacuously.

One successful iteration preserves them:

1. Move the cursor permission to `whole` and leave an empty cursor descriptor.
   Transport $\operatorname{Sep}(P,C)$ to the moved permission.
2. Split `whole` into $H$ and $T$. Establish
   $\operatorname{Sep}(H,T)$, $\operatorname{Sep}(P,H)$, and
   $\operatorname{Sep}(P,T)$.
3. Store $T$ in the cursor. Establish $\operatorname{Sep}(P,C)$ and
   $\operatorname{Sep}(H,C)$ for the new cursor state.
4. Transfer $H$ into $P$. The insertion rule retains
   $\operatorname{Sep}(P,P)$ and $\operatorname{Sep}(P,C)$.

Both separation facts survive the loop-header intersection. The loop therefore
has an inductive separation invariant without an index history or a growing tree
of split witnesses. Dependencies and other components can still change during
iteration. This proof does not imply that the complete analysis converges after
one iteration.

Array growth checks relocation of the stored slice descriptors. It preserves
the external buffer and the referents of these slices. A family of self-borrowing
inline frames would require different relocation checks. Recoverable bounds or
allocation errors use `Result` exits with explicit states. Direct aborting checks
have no continuation. Returning paths perform the required temporary cleanup.

### 11.6 Movement, Storage Invalidation, and Cleanup

For a concrete place $p$, let $\operatorname{Reloc}(p)$ contain the cells
whose addresses an actual move invalidates. It includes the source object and
its inline subobjects. It stops at separately allocated payloads. The abstraction
uses the corresponding finite cell roles and possible-overlap checks.

A borrow records address and lifetime requirements for its target footprint.
Delegation also records the parent permission and any retained receiver
obligation. Requirements on a referent do not automatically require every outer
handle's address.

Let $\operatorname{NeedAddr}^{\sharp}_{\mathrm{surv}}(\sigma,p)$ cover the
address requirements of every loan that can survive the move. Compute it from
the possible live-loan graph and dependency closure. Include:

- Loans stored outside the moved value.
- Loans stored inside the moved value and transported with it.
- Parent loans, scoped result carriers, and retained receiver obligations that
  remain active even when no ordinary field directly names them.

The relocation condition is:

$$
\operatorname{NoPossibleOverlap}\bigl(
  \operatorname{NeedAddr}^{\sharp}_{\mathrm{surv}}(\sigma,p),
  \operatorname{Reloc}^{\sharp}(p)\bigr).
$$

`NoPossibleOverlap` uses storage containment, indirect edges, and valid separation
witnesses. A plain intersection of symbolic names is sufficient only when those
names already encode every possible overlap. Distinct static allocation labels
or two field paths are not a general alias proof.

`MoveOut(p)` additionally requires definite initialization, transfer authority,
and compatible surviving ownership and loan relationships. A checked move consumes
the source binding, transfers the capability package, and changes the value's
location. It does not retarget a surviving pointer from an invalidated source
cell to a new destination cell.

These rules distinguish the required cases:

| Operation | Address effect |
| --- | --- |
| Move an inline suspended `scratch_mut` frame | Its stored view needs a relocated cell; reject while that loan survives. |
| Move a containing inline aggregate | Its inline frame cells also relocate; apply the same rejection. |
| Move the owning `Box` handle | The payload cells keep their addresses; check dependencies on the handle itself. |
| Move the payload out of `Box` | Payload cells relocate even if the allocation stays live for the moment; check the payload's self-borrows. |
| Grow an array by moving elements | Element cells relocate; check all represented surviving element loans. |
| Destroy a box allocation | Check payload cleanup and all surviving lifetime and address requirements. |

Thus classifying every borrow below an indirect edge as only `Allocation(a)`
would lose a necessary distinction. The allocation's stable address permits
handle movement; it does not permit arbitrary movement of objects inside it.

**Strong updates.** Replacing an old abstract state requires proof that the update
affects exactly the selected occurrence, with the required control. A known field
of an exact owner can satisfy this rule. A role shared by unknown family members
cannot. Materialization can isolate a member for a local update, but merging it
back must retain restrictions that may remain on other members.

**Cleanup.** `Drop` and cleanup functions execute verified transitions in order.
Each step can end a loan only after the required child loans have ended. A source
can be invalidated only after all surviving requirements on it have been checked.
An outward projection can prevent cleanup even when an internal self-borrow could
otherwise be ended in place.

For `scratch_mut`, valid cleanup ends the saved view before invalidating scratch
storage. Cleanup can then install fresh state in the same cells. The resulting
strong update removes the ended internal dependencies. It preserves external
dependencies and restrictions that still have live holders.

Cleanup of a whole known collection can end all element loans even though its
elements have a family schema. Conversely, a nonrecursive record selected from
an unknown collection is not automatically a singleton. The criterion is which
instances the operation definitely updates or destroys.

A cleanup summary states a postcondition established by its body or validated
contract. A declaration alone does not authorize deletion of dependencies. Movement and destruction also remain distinct: destruction
does not relocate the frame, but can release allocations and invalidate lenders.

### 11.7 Bounded Variant and Implementation Correlations

Return variants must select the corresponding post-call environment, including
updated receiver state. A tag attached only to the returned payload is insufficient.

Let $V$ be a finite set of tag-observation positions. Each position is a static
binding, result carrier, or reserved selection slot, not a dynamic SSA history.
Its finite label set contains the possible variants and an inactive label.
Define:

$$
Q=\prod_{v\in V}\operatorname{Labels}(v),\qquad
\widehat D=D^Q.
$$

Each entry is a whole-environment state or $\bot$. Order and join are pointwise.
A match selects compatible entries. An ordinary Boolean branch does not add a
new partition key. Its outcomes join within the existing partitions.

`Result` uses the same rule as other variants. Matching `Ok` or `Err` selects the
associated environment post-state. Compiler-maintained initialization and protocol
discriminants can also occupy fixed observation positions when an operation checks
them. They do not create a history of arbitrary Boolean conditions.

For an ordinary `&mut T` parameter, every reachable returned entry must establish
`Full`, so forgetting the result tag cannot remove initialization. A `vacant`
parameter can lose that guarantee when `Ok` and `Err` states are joined. Neither
case prevents other capabilities or dependencies from differing between variants.

Assignment forgets the old observation by joining over its possible labels,
then installs the new value's labels and effects. A move can transfer the tag
association to its destination. Destroying a carrier removes its association.
Mutations update every affected partition; a later match must not restore an old
snapshot of receiver state. Alias-mediated writes require the same update or a
conservative loss of the affected correlation.

For `next`, the `None` entry can establish internal-loan cleanup when its summary
proves that effect. The `Some` entry retains its outward loan and applicable
internal dependencies. A second mutation of the receiver changes both entries
as specified by that mutation.

Implementation identity needs a similar association. For an exact erased value,
retain alternatives `(implementation, receiver state, captures, operation ports)`.
Apply a method only to the state associated with that implementation. Then join
the applicable results. A finite implementation-label dimension can encode these
alternatives.

A family can contain several implementations at once. Its schema therefore uses
implementation-conditioned member facts, with labels from the finite set $J$.
Selection of one member exposes the corresponding alternatives. A single global
implementation tag for the entire array would be incorrect. Retain the family's
uniform permission and separation facts across all possible member kinds.

The number of positions and labels is fixed, but $|Q|$ can be exponential in
the number of live positions. This construction proves boundedness, not a
polynomial complexity bound. Any smaller partition policy must be specified and
must still preserve the correlations required by Sections 4.5 and 8.2. A resource
limit cannot silently change the language's acceptance rule.

### 11.8 Transfer Contracts and Monotonicity

Define each transfer on the finite state domain. Include returning variants, an
abort observation, and a possible-check-failure observation `Bad`. `Err` is a
returning variant; `Bad` is a static rule violation. Unreachable input remains
unreachable. A state that lacks a required guarantee cannot pass the operation
merely because its possible effects are empty.

The following table gives the obligations for the vocabulary in Section 4.2.
Family insertion and removal additionally use Section 11.4.

| Operation | Required transfer contract |
| --- | --- |
| `FreshPlace` | Create a fresh concrete instance; use its reserved abstract origin without duplicating an old token or erasing surviving old instances. |
| `Project` | Preserve the selected role, aliases, lenders, and access restrictions; materialize only under an applicable selection rule. |
| `Construct` | Check compatible input tokens and each actual move; transfer fields and establish only justified structural relations. |
| `Access` | Require a present initialized target and compatible read or write authority; preserve the applicable shared-operation contract. |
| `MoveOut` | Apply Section 11.6; consume the source and transfer its package on success. |
| `Store` | Check destination validity and any required prior cleanup; use a strong update only when its instance conditions hold. |
| `Copy` | Duplicate only copyable values and duplicable permission; preserve source dependencies and require retain for each new owning lifetime claim. |
| `Borrow` | Check access and overlap; create a loan instance with target, holder, address, lifetime, and lender facts. |
| `Delegate` | Create a valid child permission; record its parent and suspend conflicting parent access. |
| `Repartition` | Consume the input member permissions; transfer compatible parts with the separation, coverage, and provenance required by the output. |
| `EndLoan` | End only the affected instances; require ended dependents and restore only justified parent access. |
| `Transfer` | Consume the sender's control and establish the receiver's package contract; preserve storage identities when payloads stay in place. |
| `Handoff` | Atomically select one claimant or publish one package; enforce state, lifetime, outstanding-loan, and write-visibility conditions. |
| `Retain` | Establish a distinct valid lifetime claim without copying payload authority or extending an external lender's scope. |
| `Release` | End the selected claim; reclaim only under the group's verified quiescence and cleanup conditions. |
| `Drop` | Run cleanup in dependency order; check every storage or permission invalidation. |
| `Call` | Check entry initialization and declared conventions; substitute actual ports and ambient obligations, preserving required return guarantees on every exit. |
| `Abort` | Record a possible process termination and no successor environment; retain every check already required by the reachable prefix. |
| `Choose` | Join aligned roles and retained partitions; include checks performed before either exit. |
| `ExitScope` | Run required cleanup; check outgoing initialization contracts and surviving storage or lender requirements on each continuing exit. |

Each transfer must satisfy:

$$
\sigma_1\sqsubseteq\sigma_2
\Longrightarrow
\operatorname{Step}^{\sharp}_{op}(\sigma_1)
\sqsubseteq\operatorname{Step}^{\sharp}_{op}(\sigma_2).
$$

Tests for valid operations use guaranteed preconditions. More uncertain input
cannot turn a failed safety check into a successful one. One total representation
uses a greatest unsafe result, which sets `Bad` and makes successor states unknown.
This avoids treating `Reject` as an unrelated value outside the ordered domain.

`Abort` is a defined terminal result, not this unsafe greatest result. A valid abort
adds no uninitialized state to a later join because it has no continuation. It
cannot clear `Bad` contributed by an earlier reachable operation.

A strong update can remove a may fact and still be monotone. Overwrite of a fixed,
definitely exclusive singleton discards the same old component for all comparable
inputs. When less precise input loses that guarantee, the transfer must use a sound
weaker update or report `Bad`. It cannot reuse the singleton deletion rule.

Materialization, folding, variant forgetting, and call substitution are part of
this obligation. In particular, an abstract loan-origin cycle can represent a
concrete chain of distinct instances. It does not justify ending that entire chain
by deleting one origin from `Live`.

These are proof requirements on the rules. Their monotonicity does not follow
merely from the use of sets or from the finiteness of the state space.

Shared transitions additionally obey the protocol's interference contract. While
a frame holds exclusive control, local transfers can update that package. When it
publishes control, it retains only facts stable under all permitted transitions.
A subsequent claim uses the protocol's possible current states. The finite
protocol abstraction must cover interleavings rather than assume other frames
leave a released package unchanged.

### 11.9 Finite Function Summaries and Ordered Checks

A summary must preserve intermediate checks as well as exit states. For example:

```text
cleanup_internal_loan(&mut x);
return move x;
```

can accept a state rejected by the reverse order. An unconditional entry predicate
`ReqRelocate(x)` would reject the first body incorrectly. An exit-only dependency
graph would fail to check the second body's unsafe intermediate move.

For a fixed finite interface, let $I_f$ be the domain of abstract entry states,
including the relevant surrounding environment. The interface must represent
incoming external loans, aliasing among actual arguments, and surviving caller
obligations. Argument payloads alone do not suffice. Unmentioned caller resources
remain unchanged under a proved boundary or frame rule.

Let $E_f$ be the finite set of continuing interface exits: returned variants,
including `Ok` and `Err`, and explicit suspension outcomes where applicable.
Each returning path includes its required local cleanup. Abort has no exit
environment. Define the summary result domain:

$$
O_f=\{0,1\}_{\mathrm{Bad}}
\times\{0,1\}_{\mathrm{MayAbort}}
\times\prod_{e\in E_f}\widehat D_{f,e}.
$$

Both Boolean components join by disjunction. Exit states join in their respective
domains. The bottom result is `(false, false, unreachable on every exit)`. It means
that no bad prefix, abort, or exit has yet been discovered. It is not a proof that
a recursive call is safe or returns.

After convergence, `MayAbort = true` records a possible defined terminal outcome.
It does not reject a call by itself. A `never` computation can also diverge without
aborting. Neither possibility produces a returning environment. `Bad` remains the
acceptance condition for resource safety.

Parameter contracts restrict which return states are valid. Let $P_f^{ord}$ be
the target roles of ordinary `&mut T` parameters. Let $P_f^{vac}$ be the target
roles of explicit `vacant` exclusive-reference parameters. Both sets require
definite `Full` at entry. The latter contract requires a `Result` return type.

For a returning exit $e$, define the parameters that must remain fully initialized:

$$
R_f(e)=P_f^{ord}\cup
\begin{cases}
P_f^{vac}, & e=\mathrm{Ok},\\
\varnothing, & \text{otherwise}.
\end{cases}
$$

Every reachable return partition must satisfy:

$$
\sigma_e\ne\bot\quad\Longrightarrow\quad
\bigwedge_{p\in R_f(e)}\operatorname{DefFull}(\sigma_e,p).
$$

`DefFull` checks the active component schema of the entire referenced target.
The check uses the state after required local cleanup. A violation contributes `Bad`; it
must not be hidden by deleting an exit or strengthening its reported state.
`vacant` error exits still check their exact reported state, dependencies,
cleanup, and any other outgoing contracts.

`?` lowers to a match and a return transition with this same check. Therefore a
vacant field cannot cross an ordinary `&mut T` receiver boundary through early
error propagation. Abort and divergence have no returning partition to check.
The convention is fixed interface metadata, so these obligations introduce no
unbounded abstract vocabulary.

For operation-summary parameters $\mu$, use:

$$
F_f:I_f\times\mathcal M_f\longrightarrow O_f.
$$

Here $\mathcal M_f$ ranges over finite-domain monotone operation transformers
for the function's fixed operation ports. Each interface state space is finite,
so this extensional function space is finite. A finite table provides a semantic
representation even when it is too large for a practical implementation.

Summaries are monotone in their entry states and operation parameters. Their
order is pointwise: $F\sqsubseteq H$ when $F(i,\mu)\sqsubseteq H(i,\mu)$ for
every interface entry $i$ and operation assignment $\mu$.

A compiler can use a shared graph, decision structure, or canonical relation to
encode that table. Recursive references remain references to a finite set of
unknown transformers. Substitution must normalize to this finite representation.
An unrestricted expression tree, recursive AST expansion, or an ever-growing set
of nested obligation expressions does not establish finite-height inference.

Generic ports preserve whole-value state symbolically. At an instantiation, actual
type schemas and capability observations supply those ports. The finite-interface
claim requires the regular-schema and specialization conditions of Section 11.1;
it does not bound all possible source programs or all possible type arguments at
once.

An unchanged payload port forwards its structured input state, including separate
fields, when the caller substitutes the actual capability. Its dependency union
does not replace that structure. Exported generic summaries must provide a finite
symbolic encoding whose instantiation has these semantics. A finite table for one
fixed instantiation does not by itself prove that encoding adequate for all types.

An implementation can export deferred verification conditions as a representation
of `Bad`. Such a condition must refer to the state at the relevant operation.
Possible predicate forms include relocation, drop-survivor validity, compatible
access, initialized use, ended loan children, and escape validity. The complete
condition language must have finite argument roles and a finite canonical
interpretation. A finite list of predicate names alone does not ensure this.

The dependency part of a summary can resemble an input-output graph. The complete
summary also expresses conjunctions, separation relations, variant effects,
ordered cleanup, explicit error post-states, protocol effects, and possible aborts.
A bipartite dependency graph alone cannot represent those requirements.

### 11.10 Recursive Inference and Nonreturning Paths

For a mutually recursive component with functions $f_1,\ldots,f_n$, let
$\Phi$ analyze their finite control-flow graphs using the current summaries
at recursive calls. Joins collect all reachable abstract states and checks.
Under the monotonicity contracts above, solve:

$$
\mathbf F^{(0)}=\bot,\qquad
\mathbf F^{(k+1)}=\mathbf F^{(k)}\sqcup\Phi(\mathbf F^{(k)}).
$$

Each function is analyzed for the entries and operation parameters in its finite
interface space. The extensional definition can be implemented lazily, provided
the result is the same fixed point. A call applies its completed transformer;
it does not expand a new copy of the recursive body.

An operation before a recursive call contributes its check even when the call
has no known return. For example:

```text
fn spin<T>(x: &mut T) -> never {
    perform_invalid_access(&mut *x);
    spin(&mut *x)
}
```

has `Bad = true` although it has no normal output. Tracking only returning states
would miss this defect. More generally, safety covers every reachable finite
execution prefix, including prefixes of infinite executions. Inference need not
prove that the source program terminates.

The same rule applies to aborting paths. An invalid access followed by `abort()`
still contributes `Bad`. An ordinary move followed by a valid abort can leave its
source vacant because no language execution observes a later state.

For `pick` in Section 9.2, let $L$ and $R$ denote the original input fields.
The normal-return source component satisfies:

$$
X=\{L\}\cup\operatorname{swap}(X).
$$

Its iteration is:

$$
\varnothing\;\longmapsto\;\{L\}
\;\longmapsto\;\{L,R\}
\;\longmapsto\;\{L,R\}.
$$

This calculation concerns only the source component. The complete transformer
also checks entry moves, aggregate destructuring, moves performed by `swap_fields`,
drop of the unreturned field, the recursive argument move, return moves, and every
explicit error-return cleanup path. Both field orders contribute their applicable
drop-survivor checks. These obligations are evaluated at their actual intermediate states;
they are not exhausted by two relocation predicates and two drop predicates.

The abstraction does not retain a parity relation for `n`. A safe call must work
for both represented return sources. Passing the pair unchanged instead yields
the left-only source equation.

### 11.11 Concretization and Local Soundness

Use labeled concrete states that include storage instances, initialized cells,
ownership tokens, active loans, and their role interpretation. Concrete permission
delegation has distinct instances and valid ancestry even when abstract origins
repeat. The interpretation also identifies the members of each family and the
current variant and implementation labels. Global states include execution frames,
parked packages, lifetime claims, and the synchronization relation for handoffs.

For a concrete state $c$, define:

- $\operatorname{MayObs}(c)$: the finite observations of its actual dependencies,
  loans, initialization states, protocol states, cardinality classes, and applicable
  implementations.
- $\operatorname{MustObs}(c)$: all vocabulary guarantees true of its permissions,
  initialization, lifetime and control claims, stable protocol facts, and universally
  quantified family relationships.

The concretization is:

$$
\gamma(M,G)=\{c\mid
\operatorname{MayObs}(c)\subseteq M
\ \land\ G\subseteq\operatorname{MustObs}(c)\},
\qquad \gamma(\bot)=\varnothing.
$$

For a nonempty set of concrete states $X$, define:

$$
\alpha(X)=\left(
\bigcup_{c\in X}\operatorname{MayObs}(c),\;
\bigcap_{c\in X}\operatorname{MustObs}(c)
\right),\qquad \alpha(\varnothing)=\bot.
$$

These definitions give the adjunction:

$$
\alpha(X)\sqsubseteq\sigma
\quad\Longleftrightarrow\quad X\subseteq\gamma(\sigma).
$$

For a partitioned state, take the union of the concretizations of its entries,
restricted to the labels of each entry. Implementation-conditioned family facts
are quantified over members with the stated implementation label. Absent members
make uniform guarantees vacuous; they do not provide a member for an access.

For each operation, prove a local simulation lemma. If $c\in\gamma(\sigma)$
and the abstract operation reports no `Bad`, each concrete continuing step allowed
by its contract must be defined and have a represented outcome:

$$
c\xrightarrow{op,e}c'
\quad\Longrightarrow\quad
c'\in\gamma\bigl(\operatorname{Step}^{\sharp}_{op}(\sigma)_e\bigr).
$$

A concrete transition to the terminal outcome `Aborted` must be covered by
`MayAbort`. It has no successor to place in an exit concretization. Blocking or
scheduling behavior uses defined machine transitions; lack of progress is not
permission to perform an invalid access.

Also prove that an enabled concrete operation cannot become stuck when its
abstract checks succeed. The simulation implication alone would be vacuous for
an unsafe operation with no defined successor.

The family rules require particular lemmas:

- Freshness preserves distinct ownership despite reuse of an abstract origin.
- Materialization partitions member identities and transfers or delegates the
  correct token without copying exclusive authority.
- Repartition preserves member authority, lender obligations, and the claimed
  separation, coverage, provenance, and layout relationships.
- Insertion and folding preserve the universal separation formulas.
- Member cleanup removes only affected instances; whole-family cleanup ends all
  members before releasing their lenders.

The call rule additionally needs substitution and framing lemmas. They must
preserve actual aliases, external incoming loans, scoped local origins, and the
association between an implementation and its receiver state. They must also
preserve the declared parameter contracts and their initialization guarantees on
each returning variant. Error propagation uses the same return-contract lemma.

Concurrent execution needs a global compatibility invariant. Every active or
parked package has a valid controller, and simultaneous access permissions must
be compatible. Handoff transfers authority once and preserves its visibility
contract. Retain and release preserve the lifetime of every still-required group.
Claims returned by a protocol must remain valid under permitted interference.

Frame creation, completion, cooperative cancellation, and suspended-frame
destruction must preserve this invariant. Dropping a task handle cannot be used
as proof of completion. A target implementation also needs a refinement proof
for its scheduler, atomic operations, and memory model. The local sequential
simulation lemma alone does not establish data-race freedom.

### 11.12 Termination and Safety Statements

**Termination of analysis.** Fix a well-typed checking unit that satisfies the
finite-schema conditions. Fix the observation vocabulary, partition policy,
operation and protocol interfaces, and monotone transfers. Require each
transfer and canonicalization procedure to terminate.

Then control-flow and recursive-summary inference terminate without an iteration
budget. The proof is finite-height iteration:

1. There are finitely many schema slots, origins, observation atoms, and partition
   labels. Dynamic allocation, borrowing, claims, and execution frames add
   instances, not new labels. Routing and protocol state use the fixed schemas.
2. $D$, $\widehat D$, and each summary input and output domain are finite.
   The monotone function spaces between fixed finite domains are also finite.
3. Program points and recursive body references form a finite equation system.
   The joins and transfer contracts make its defining operator monotone.
4. Ascending iteration from bottom stabilizes. Fair evaluation of the same
   equations computes their least fixed point.

This proof follows the finite-lattice abstract-interpretation framework [AI77].
It does not imply a small state space or fast inference. An implementation can
report resource exhaustion as a compiler failure, but cannot use it to substitute
a different acceptance verdict. Optimizations must preserve the specified result.

**Conditional memory safety.** Assume the local simulation and non-stuck lemmas,
the family and call-boundary lemmas, the concurrent compatibility invariant and
its preservation, and valid contracts for all trusted operations.
In particular, each [local assumption on array access](#local-assumptions-on-array-access)
must hold for the actual selection on every execution that reaches it.
Let an initial concrete state be represented by an accepted abstract entry. If the
completed summary has `Bad = false`, every reachable finite execution prefix
preserves valid initialization states, ownership, loan validity, storage lifetime,
and access compatibility. Each returned variant or suspension outcome is represented
by its corresponding abstract exit. Each process abort is represented as a terminal
outcome and has no cleanup or restoration guarantee.

The proof composes the local and interference lemmas along execution prefixes.
The fixed-point solution covers loop backedges, recursive calls, and the specified
protocol effects. Infinite executions are safe when all their finite prefixes are
safe. Source termination, deadlock freedom, fairness, and eventual reclamation are
separate properties.

This is a theorem schema for the proposed checker, not a completed proof of an
implementation. The remaining work is to give executable rules and prove their
contracts for the operation vocabulary, family selection and regrouping, carrier
lifetimes, destructors, result-conditioned cleanup, generic or erased call boundaries,
and shared lifetime and execution protocols. In particular, no unproved deletion
of a family loan or omission of an ambient dependency can be hidden inside cleanup,
substitution, or canonicalization.

The distinction between exact occurrences and summary families follows the
summary-node approach used in shape analysis [Shape02]. That framework motivates
the bounded materialization discipline; the language-specific permission and
cleanup rules still require the proofs above.

References:

- [AI77] Patrick Cousot and Radhia Cousot. *Abstract Interpretation: A Unified
  Lattice Model for Static Analysis of Programs by Construction or Approximation
  of Fixpoints.* POPL, 1977, pages 238-252.
- [Shape02] Mooly Sagiv, Thomas Reps, and Reinhard Wilhelm. *Parametric Shape
  Analysis via 3-Valued Logic.* ACM Transactions on Programming Languages and
  Systems, volume 24, issue 3, 2002, pages 217-298.
