# Sequential PoC Compiler Implementation Plan

## 1. Purpose and Authority

This plan turns [compiler-poc.md](compiler-poc.md) into implementation work. The
repository currently contains specifications and examples. It has no Cargo
package, compiler, interpreter, or automated test suite.

Apply each document to its subject:

1. [syntax-poc.md](syntax-poc.md) defines accepted source programs and observable
   language behavior.
2. [notes-v2-draft.md](notes-v2-draft.md), especially Sections 11.1 through 11.12,
   defines the capability model and its proof obligations.
3. [compiler-poc.md](compiler-poc.md) selects the PoC implementation architecture.
   Its tabulated solver replaces the draft's proposed summary representation.
4. [examples/row_pipeline.md](examples/row_pipeline.md) fixes the integration
   example's contracts, resource events, matrix contents, and standard output.
5. This plan selects internal representations, interfaces, work order, and tests.

A conflict between source behavior and this plan requires a design correction.
Do not change an expected result to accommodate an implementation shortcut.
The draft's concurrency, foreign interfaces, and general type erasure extensions
remain outside this sequential PoC.

Code sketches below specify contracts and fields. They are not complete Rust
declarations. IDs, collection element types, and helper types are defined in the
surrounding sections. Add implementation detail only when a milestone needs it.

### 1.1 Required Result

Deliver one Rust package with a library and a `some-lang` binary. The package must:

- Parse the complete PoC surface syntax.
- Type-check every body, including bodies unreachable from `main`.
- Lower bodies directly to typed, non-SSA control-flow MIR.
- Check requested roots with one interprocedural capability worklist.
- Interpret the same checked MIR using an independent concrete resource model.
- Expose deterministic MIR, schema, context, and diagnostic dumps.
- Check and execute the matrix calibration example.

Do not add a HIR, effect-expression language, summary compiler, bytecode,
incremental query engine, native backend, or user protocol system.

### 1.2 Design Invariants

| ID | Invariant |
| --- | --- |
| I01 | Source evaluation order remains visible in MIR. Each source operand is evaluated once. |
| I02 | Types describe shape. Initialization, ownership, access, and dependencies have separate state. |
| I03 | Static origins identify sites. Runtime IDs identify instances. Equal origins do not imply equal instances. |
| I04 | The schema, origins, observation positions, and implementation labels are fixed before capability iteration. |
| I05 | A context key is immutable. Exit and status updates modify solver tables, not the key. |
| I06 | A return reaches only the callers registered for its context, through each caller's own boundary map. |
| I07 | Replacement of affected caller state cannot reintroduce stale pre-call facts. |
| I08 | Dropping one family member cannot erase loans or dependencies of other members. |
| I09 | A return tag selects a current whole-environment state. It cannot restore an earlier receiver snapshot. |
| I10 | Cleanup runs in place and respects initialization and dependency order. Abort runs no source cleanup. |
| I11 | `Bad` propagates through nonreturning calls. An empty exit table is not a successful return. |
| I12 | A resource limit produces an incomplete-analysis failure. It never produces acceptance. |
| I13 | Generic forwarding preserves the actual payload's field structure. |
| I14 | Abstract transfers and concrete resource checks have independent implementations. |

## 2. Package and File Organization

Create files as their first milestone needs them. Do not create empty modules for
future work. Keep one Cargo package throughout the PoC.

```text
Cargo.toml
Cargo.lock
rust-toolchain.toml
src/
  lib.rs
  main.rs
  driver.rs
  ids.rs
  source.rs
  diagnostic.rs
  dump.rs
  frontend/
    mod.rs
    token.rs
    lexer.rs
    ast.rs
    parser.rs
    resolve.rs
  types/
    mod.rs
    definitions.rs
    interner.rs
    infer.rs
    properties.rs
    specialization.rs
  mir/
    mod.rs
    body.rs
    place.rs
    lower.rs
    finalize.rs
    patterns.rs
    cleanup.rs
    frames.rs
    verify.rs
    visit.rs
  schema/
    mod.rs
    graph.rs
    build.rs
    vocabulary.rs
    boundary.rs
  analysis/
    mod.rs
    state.rs
    facts.rs
    partitions.rs
    query.rs
    transfer.rs
    intrinsics.rs
    families.rs
    cleanup.rs
    boundary.rs
    context.rs
    solver.rs
    evidence.rs
  runtime/
    mod.rs
    machine.rs
    storage.rs
    value.rs
    loans.rs
    cleanup.rs
    frames.rs
    prelude.rs
    numeric.rs
    trace.rs
  prelude/
    mod.rs
    definitions.rs
    contracts.rs
    library.lang
  validation/
    mod.rs
    observe.rs
    correspondence.rs
  support/
    mod.rs
    arena.rs
tests/
  support/
    mod.rs
    mir_builder.rs
    fixtures.rs
  lexer_parser.rs
  typing.rs
  lowering.rs
  abstract_domain.rs
  tabulation.rs
  concrete_resources.rs
  conformance.rs
  differential.rs
  matrix_pipeline.rs
  cases/
    parse/
    type/
    capability/
    run/
  snapshots/
docs/
  implementation-decisions.md
  transfer-contracts.md
  conformance-map.md
```

### 2.1 Module Responsibilities

| Module | Owns | Must not own |
| --- | --- | --- |
| `source` | Source buffers, byte spans, line lookup, symbol interning | Type or resource state |
| `diagnostic` | Structured messages, labels, codes, rendering | Acceptance decisions |
| `frontend` | Tokens, syntax, lexical scopes, declaration and capture resolution | Capability propagation |
| `types` | Declaration shapes, inference, type substitution, copy-shape rules | Concrete permissions |
| `mir` | Executable control flow, places, lowering, frame layout, structural verification | Solver contexts |
| `schema` | Finite role graphs and the fixed observation vocabulary | Runtime identities or evolving facts |
| `analysis` | Abstract states, checked transfers, call boundaries, fixed-point tables | AST traversal or execution |
| `runtime` | Storage, values, loans, execution, concrete failures | Abstract-state decisions |
| `prelude` | Intrinsic names, signatures, contract descriptions, ordinary library source | Special treatment of ordinary function names |
| `validation` | Concrete observations and abstract coverage checks | Normal execution or source acceptance |
| `driver` | Phase order, roots, options, output routing, completion status | Transfer rules |
| `dump` | Stable textual views of compiler data | Mutable compiler state |

`support::Arena<I, T>` supplies typed indexing over an owned `Vec<T>`. Keep this
helper small. Use ordinary Rust collections for worklists, fact sets, and maps.

### 2.2 Dependency Rules

```text
main -> driver
driver -> frontend -> source, ids, diagnostic
driver -> types    -> frontend declaration metadata, source, ids, diagnostic
driver -> mir      -> frontend, types, source, ids, diagnostic
driver -> schema   -> mir, types, ids
driver -> analysis -> schema, mir, types, prelude contract definitions
driver -> runtime  -> mir, types, prelude definitions
driver -> validation -> analysis read views, runtime read views, schema
driver -> dump     -> read views of the completed phases
```

`analysis::intrinsics` calls analysis transfer helpers. The solver dispatches an
intrinsic through this adapter. `runtime::prelude` executes the concrete contract
without calling `analysis`. Prelude definitions depend on neither engine.

Do not put mutable global state in module statics. A compilation owns its source,
definitions, types, and MIR. An analysis run borrows the prepared program and owns
its tables. An execution borrows typed MIR and owns its machine state. Only the
driver assembles these objects.

The library returns structured errors. `main` alone selects an exit code. No
library component calls `process::exit`, and source `abort()` is not a Rust panic.

## 3. Pipeline and Phase Contracts

```text
load sources and prelude definitions
  -> lex and parse
  -> collect declaration headers
  -> resolve declaration types
  -> lower bodies and emit type constraints
  -> solve types and finalize type-dependent MIR
  -> validate patterns, MIR, and finite specialization
  -> prepare frames, cleanup metadata, schemas, and boundary layouts
  -> verify prepared MIR
  -> tabulate capabilities from requested roots
  -> issue a checked-program result
  -> execute typed MIR when requested
```

| Phase | Input | Output | Required exit condition |
| --- | --- | --- | --- |
| Parse | UTF-8 sources | `AstUnit` | Every node has a source span; parse errors are retained. |
| Collect | Item headers | `Definitions` | Names and generic arities are unique; forward references resolve. |
| Lower | AST bodies and declarations | `DraftProgram` | CFGs, scopes, captures, constraints, and unresolved operations exist. |
| Infer/finalize | Draft MIR and constraints | `TypedProgram` | No unresolved type or operation remains. |
| Prepare | Typed MIR | `PreparedProgram` | Frames, cleanup sets, roles, origins, and labels are fixed. |
| Analyze | Prepared program and roots | `AnalysisReport` | Worklist is empty, or a reported failure prevents acceptance. |
| Check | Complete report | `CheckedProgram` | Requested roots have no `Bad`; the typed program is unchanged. |
| Execute | Checked program | `ExecutionOutcome` | Returned, source-aborted, or execution limit reached. |

Use a shared generic body container for draft and typed MIR. Draft operations can
contain compact type-dependent requests. Typed operations cannot contain them.
Converting a draft body consumes it. Keep source metadata, not an AST backpointer.

```rust
struct Body<Ty, Op> {
    id: BodyId,
    signature: SignatureId,
    kind: BodyKind,
    locals: Arena<LocalId, LocalDecl<Ty>>,
    places: Arena<PlaceId, Place>,
    blocks: Arena<BlockId, BasicBlock<Op>>,
    scopes: Arena<ScopeId, ScopeData>,
    entry: BlockId,
    return_local: LocalId,
}

type DraftBody = Body<TypeTerm, DraftOperation>;
type TypedBody = Body<TypeId, Operation>;
```

Private constructors protect `PreparedProgram` and `CheckedProgram`. The test
harness can execute structurally verified typed MIR without capability approval.
Do not expose an unchecked execution flag in the normal CLI.

```rust
struct TypedProgram {
    sources: SourceMap,
    definitions: Definitions,
    types: TypeInterner,
    constants: ConstantPool,
    bodies: Arena<BodyId, TypedBody>,
    target: TargetSpec,
}

struct PreparedProgram {
    code: TypedProgram,
    frame_layouts: FrameLayouts,
    body_shapes: BodyShapeTable,
    schemas: SchemaTable,
    vocabulary: Vocabulary,
    boundaries: BoundaryLayoutTable,
    origins: OriginTable,
}
```

`BodyShapeTable` maps a body and admitted type substitution to its schema arguments
and prepared role layout. `OriginTable` maps final MIR sites to reserved creation
roles and diagnostic spans. These tables are immutable during analysis and run.

Release each body AST after lowering has collected its constraints and metadata.
Type inference, frame preparation, and capability checking operate on MIR.

## 4. IDs, Ownership, and Source Metadata

Use distinct integer newtypes. Do not use one `usize` namespace for unrelated
identities. Check allocation overflow when a `u32` ID arena grows.

| ID group | Examples | Scope and meaning |
| --- | --- | --- |
| Source | `FileId`, `SymbolId` | One compilation |
| Declarations | `DefId`, `TypeDefId`, `SignatureId`, `GenericParamId` | One compilation |
| Code | `BodyId`, `BlockId`, `LocalId`, `PlaceId`, `ScopeId`, `CallSiteId` | Body IDs are global; local IDs require a body. |
| Types | `TypeId`, `TypeVarId` | Interned resolved type or inference variable; never interchangeable |
| Schema | `SchemaId`, `SlotId`, `BoundaryPortId`, `SelectionId` | Fixed abstract roles |
| Resource roles | `StorageRoleId`, `AllocationRoleId`, `LoanRoleId`, `DomainPortId` | Reserved exact/selected/residual roles linked to static origins |
| Origins | `StorageOriginId`, `LoanOriginId`, `DomainOriginId`, `GroupOriginId` | Fixed creation sites or boundary ports |
| Observations | `ObservationId`, `ImplementationId`, `FrameStateId` | Fixed labels used by partitions |
| Solver | `ContextId`, `WaiterId`, `BoundaryMapId` | Interned table entries, not source identities |
| Runtime | `CellId`, `AllocationId`, `LoanInstanceId`, `PermissionId`, `DomainInstanceId`, `GroupInstanceId`, `ActivationId` | Concrete instances, never abstract origins |

Runtime IDs use non-reused `u64` counters for the first interpreter. Reaching the
counter limit is an execution failure. Avoid a free-list generation scheme until
memory measurements justify one.

```rust
struct Span { file: FileId, start: u32, end: u32 }
struct SourceRef { primary: Span, generated_from: Option<Span> }
struct ProgramPoint { block: BlockId, operation: u32 }
```

`Span` is a half-open UTF-8 byte range. `operation == block.operations.len()` names
the terminator. Program points become stable after finalization and frame
preparation. Dump output names both the body and the point.

Use a `BTreeMap` or `BTreeSet` for persistent fact data and canonical keys. Use a
`VecDeque` and a membership set for the worklist. ID assignment and traversal
order must not depend on randomized map iteration.

## 5. Frontend and Type Checking

### 5.1 Lexer and Parser

The lexer produces `Token { kind, span }`. Literal tokens retain the source span
and decoded string bytes or numeric spelling. Numeric type selection happens
later. Reject invalid escapes, unterminated comments, and malformed separators
with source-local diagnostics.

The parser owns a token cursor. A cursor operation can split `>>` only while a
type list expects closing brackets. A Pratt table defines prefix, postfix, and
binary binding powers. Record expressions, closure pipes, `::<...>`, and the
single numeric type token after `as` have explicit parser functions.

Use AST enums for items, types, statements, expressions, and patterns. AST nodes
contain ordered children. Record initializers and capture initializers preserve
written order. Do not store fields in a map that changes evaluation order.

Recover at statement and item boundaries to report several syntax errors. A
body with an error node cannot enter lowering as if it were valid syntax.

### 5.2 Declaration Collection and Resolution

`Definitions` contains type declarations, field and variant IDs, callable
signatures, generic parameter lists, source spans, and prelude identities.
Collect all headers before lowering any body.

`resolve.rs` provides a scope stack with distinct namespaces for types and values.
Each local name maps to a `Binding { local, mutability, declaration_span }`.
Resolve a binding initializer before inserting its new names. Reject duplicate
names in one scope and permit shadowing in a child scope.

The prelude has fixed compiler-known types and intrinsic declarations. Reserve
those names. Put ordinary prelude library bodies in an outer lookup scope so a
source definition, such as the documented `replace`, can take precedence.
Specification fragments that illustrate `Option` or `Result` definitions are
documentation, not files compiled together with duplicate prelude types. Record
this lookup choice with the other surface defaults in Section 17.

### 5.3 Type Representation

```rust
enum TypeKind {
    Bool, Void, Never,
    Integer(IntType), Float(FloatType),
    Tuple(Vec<TypeId>),
    InlineArray { element: TypeId, length: u64 },
    Slice { element: TypeId },
    Reference { mode: RefMode, target: TypeId },
    Nominal { definition: TypeDefId, arguments: Vec<TypeId> },
    Function(CallableSignatureId),
    Closure { body: BodyId, arguments: Vec<TypeId> },
    GeneratorFrame { body: BodyId, arguments: Vec<TypeId> },
    Parameter(GenericParamId),
    Internal(InternalType),
}

struct ParameterContract {
    passing_type: TypeId,
    permits_vacancy_on_error: bool,
}
```

Compiler-known nominal definitions include `Array`, `Box`, `String`, `Matrix`,
and `RowView`. Their storage layouts are known to the schema builder. Source code
cannot construct or mutate their private resource representation.

`Function` stores the callable shape and parameter conventions. Implementation
identity and capture state belong to the callable value and its analysis facts.
Converting a closure to a callable shape does not delete that information.

`InternalType` covers typed place handles and prepared iterator state. These types
cannot appear in source annotations or escape through a source signature. Their
schemas still record storage and lender requirements. A string literal refers
to immutable program-lifetime byte storage registered before root execution;
it does not allocate an owned `String` value.

Calling a `gen` declaration produces its `GeneratorFrame` type. The declaration's
written result type is the yielded type. It is not the constructor's return type.

### 5.4 Constraints and Finalization

Use union-find for type variables plus a worklist of structured constraints:

- Type equality and generic substitution.
- Numeric category, literal fit, and operator admissibility.
- Field and variant projection.
- Array literal shape and length.
- Callable arguments, result, and parameter conventions.
- Iterator source and item type.
- Known generator receiver and yielded type.
- Block and branch result agreement.
- A deferred copy-shape request.

Every constraint records its primary span and the source of the expected type.
Apply literal defaults only after contextual constraints stop changing. A signed
literal is range-checked after its direct unary sign. A conversion target never
constrains its operand's type variable.

An unresolved MIR request contains operand IDs, destination IDs, a type variable,
and a source span. Examples are `SelectField`, `ReadPlace`, `ArrayLiteral`, and
`Iterate`. Finalization replaces each request with concrete MIR operations and
edges. It can add blocks before program points are frozen.

Type inference and request resolution can alternate on the constraint worklist.
They do not rerun source desugaring. If no request makes progress and variables
remain unresolved, report the missing type information.

Check generic bodies with rigid parameters. A generic `T` does not gain fields,
numeric operators, or implicit copy because one call supplies a convenient type.
Whole-value moves, borrowing, forwarding, cleanup, and declared callable
operations remain available. An implicit copy of an unconstrained `T` is an
error. A callable-shape copy becomes a typed `Copy` operation whose environment
copy requirements remain a capability obligation.

Expected callable types must flow into closure parameter inference. In the matrix
example, the child frame types determine zip's operation parameter types, which
then type the two `|frame| resume(move frame)` closures. Keep this dependency on
the same constraint worklist.

### 5.5 Patterns

Lower patterns to typed tests, projections, binding actions, and discard actions.
Keep a compact `PatternMatrix` containing constructor/literal patterns and spans
for coverage and usefulness checks. This is pattern metadata, not a second
general expression IR.

Validate irrefutability for bindings and `for` items. Validate exhaustiveness and
unreachable arms for matches. Integer patterns require a wildcard. Nested tuple
and enum patterns must work for zip. Borrowed matches create component loans;
owned matches transfer components and clean up ignored initialized components.

## 6. MIR Representation and Lowering

### 6.1 Locals, Places, and Operands

```rust
struct LocalDecl<Ty> {
    ty: Ty,
    source: SourceRef,
    scope: ScopeId,
    role: LocalRole,
    binding_mutability: BindingMutability,
}

enum LocalRole { Parameter, Binding, Temporary, Return, Environment, Frame }

struct Place { base: LocalId, projections: Vec<Projection> }
enum Projection {
    Field(FieldId),
    TupleField(u32),
    VariantPayload(VariantId, u32),
    Dereference,
    Index(LocalId),
    Subslice { start: LocalId, end: LocalId },
}

enum Operand { Constant(ConstantId), Local(LocalId) }
```

Operands contain prepared values. Reading a source place is an explicit `Copy`,
`Move`, or `Borrow` operation. An operand does not conceal a move or borrow.
Each temporary has one explicit cleanup responsibility even though MIR is not SSA.

Use an internal `PlaceHandle` result for a destination resolved before an effectful
right-hand side. It identifies storage and evaluated indices. It does not grant
access. Both checkers track its storage-validity requirement until its last use.
If its lifetime crosses a suspension, store the handle in the frame schema.

### 6.2 Operations and Terminators

```rust
enum Operation {
    StorageLive(LocalId),
    StorageDead(LocalId),
    ResolvePlace { source: PlaceId, handle: LocalId },
    Constant { value: ConstantId, destination: PlaceId },
    Copy { source: PlaceId, destination: PlaceId },
    Move { source: PlaceId, destination: PlaceId },
    Borrow { source: PlaceId, mode: RefMode, destination: PlaceId },
    Construct { kind: AggregateKind, fields: Vec<Operand>, destination: PlaceId },
    Unary { op: UnaryOp, argument: Operand, destination: PlaceId },
    Binary { op: BinaryOp, left: Operand, right: Operand, destination: PlaceId },
    Convert { argument: Operand, target: NumericType, destination: PlaceId },
    Store { destination: LocalId, incoming: Operand },
    Drop { target: PlaceId, reason: CleanupReason },
    Cleanup { set: CleanupSetId, reason: CleanupReason },
}

enum Terminator {
    Goto(BlockId),
    Branch { condition: Operand, then_block: BlockId, else_block: BlockId },
    SwitchTag { value: PlaceId, targets: Vec<(VariantId, BlockId)> },
    Call { site: CallSiteId, target: CallTarget, arguments: Vec<CallArgument>,
           destination: PlaceId, continuation: BlockId },
    Return,
    Suspend { yielded: Operand, state: FrameStateId, continuation: BlockId },
    CompleteGenerator,
    Abort,
    Unreachable,
}
```

Each operation and terminator has a `SourceRef` outside its kind enum. Runtime
checks within an operation can produce `Aborted` without an unwind successor.
`Unreachable` is a structural assertion, not a substitute for source abort.

`CallTarget` distinguishes a direct body, a callable place, a generator
constructor, a generator resume operation, and an intrinsic ID. Calls to ordinary
functions remain ordinary calls regardless of spelling.

`Construct` consumes its prepared field temporaries. `Store` consumes its prepared
incoming value after the old destination has been cleaned up or proved vacant.
These transfers still check relocation. No value is duplicated by copying an
operand record in the host implementation.

### 6.3 Lowering Interfaces

```text
lower_value(expression, destination, expected_type) -> continuation
lower_place(expression) -> place or resolved place handle
lower_condition(expression, true_target, false_target)
lower_pattern(pattern, source, mode) -> tests and binding actions
emit_scope_exit(scope_chain, exit_kind, surviving_values) -> cleanup edge
```

`LoweringContext` owns the body builder, lexical bindings, loop targets, current
scope, return target, and constraint emitter. It does not own the capability state.

### 6.4 Evaluation and Exit Rules

For `destination = expression`:

1. Resolve the destination and evaluate its index operands.
2. Evaluate the incoming expression into a temporary.
3. Verify that the saved destination still identifies valid storage.
4. Clean up the destination's old initialized components.
5. Store the incoming value.
6. End the saved handle and temporary lifetimes.

The saved handle must permit `x = move x` when the storage remains valid. It must
reject a right-hand side that destroys an ancestor or invalidates a saved indexed
destination through reallocation. Treat the handle as a storage requirement, not
as an invented exclusive borrow that rejects every read of the destination.

Compound assignment also resolves the destination once. Lower its read,
right-hand operand, numeric operation, and write in the specified source order.

Short-circuit operators produce branches. Block, `if`, and match results use an
explicit destination. A moved result survives cleanup of the source scope.
`break`, `continue`, explicit return, and `?` use `emit_scope_exit`.

The `Err` edge of `?` constructs the enclosing error result, performs cleanup,
and reaches the ordinary return-contract check. A generator body cannot use `?`.
An abort edge bypasses cleanup. Discarded values still have checked destruction.

Range and collection `for` loops prepare their source once. Iterator state is an
ordinary internal local with a fixed schema. Borrowed iteration ends the current
item loan before advancing. Consuming iteration drops unvisited items on early
exit. Generator iteration ends the yielded value on early exit without claiming
completion of the generator.

### 6.5 MIR Verification

Before analysis or execution, verify:

- Block targets, IDs, types, projections, and operand arities are valid.
- Each block has one terminator and no operations after it.
- All type-dependent operations have been resolved.
- Call destinations and argument conventions match signatures.
- Result projections are dominated by the appropriate tag test.
- Scope exits contain the required cleanup set.
- Frame accesses refer to declared slots and suspension states.
- Every allocation, loan, selection, call, and result carrier has prepared metadata.

The verifier checks representation correctness. It must not make a source program
safe by deleting an invalid operation or an inconvenient exit.

## 7. Closures, Frames, and Cleanup Structure

### 7.1 Closures

A closure has an environment aggregate and a separate `BodyId`. The body has a
hidden environment port. It uses ordinary field projections for captures.

Resolve explicit capture initializers in the enclosing scope. Emit their effects
in written order. Add remaining implicit captures in first resolved-use order.
Resolve nested closures lexically; do not use a textual identifier search.
Parameters and capture names must be unique within the closure.

Partially initialized environments have field initialization state. If a capture
initializer returns early, cleanup visits only fields already constructed.
An initializer's `?` targets the enclosing computation. The body has its own return
target. Explicit unused captures remain owned fields.

Calling a callable place supplies the environment's existing control and binding
mutability to the hidden port. Reading a capture, changing an owned capture,
using a captured exclusive reference, and consuming a capture require their
respective ordinary permissions. Do not infer a `Fn`/`FnMut`/`FnOnce` hierarchy.
A consumed field can make the next invocation invalid while leaving the remainder
of the environment available for cleanup.

The hidden environment port transports package control. It is not an invented
ordinary `&mut Environment` parameter that would require every consumed capture
to be restored. Written source parameters retain their own Full contracts.

### 7.2 Generator Frame Layout

For the first implementation, place every generator local in its generated frame.
Avoid a liveness-based storage optimization. This makes frame identities stable
and exposes all initialized fields to suspension cleanup.

```rust
struct FrameLayout {
    generator: BodyId,
    slots: Vec<FrameSlot>,
    states: Vec<FrameState>,
    constructor_entry: FrameStateId,
    completed_state: FrameStateId,
}

struct FrameState {
    resume_block: Option<BlockId>,
    active_scopes: Vec<ScopeId>,
    cleanup_set: CleanupSetId,
}
```

State labels distinguish initial, each static yield position, and completed.
Actual initialization flags remain separate because paths reaching one yield can
initialize different components. An active scope does not imply every field is
Full.

A well-formed frame validates its state and initialization map. Its generated
active-value schema excludes source locals that are legitimately vacant or dead;
it does not require every declared local to contain a value. This distinction
must not weaken restoration obligations on independently borrowed source targets.

The constructor transfers parameters into the initial frame. It executes no body
operations. Resume enters the block selected by the frame state. Suspension
retains the frame and the required receiver/delegation loans. Completion cleans
up active locals and installs the completed state.

Represent resume as a body operation with a fixed receiver interface. A yield
produces an `Option::Some` exit plus the updated frame state. Completion produces
`Option::None`. The caller continuation is registered through the same tabulation
mechanism used by ordinary calls.

A yielded loan's end can restore the internal parent without releasing an
internal self-borrow. Resuming or destroying a receiver with a surviving outward
loan fails. Moving a Box handle preserves frame payload cells; unboxing moves
those cells' values and performs relocation checks.

### 7.3 Cleanup Requests and Execution

MIR explicitly identifies where cleanup occurs and which roots it owns.
`CleanupSet` contains roots, scope boundaries, surviving result carriers, and
frame-state dispatch. It does not contain an unchecked, fixed reverse-declaration
order.

Both engines implement the following cleanup contract independently:

1. Determine the initialized components in the requested roots.
2. Retain all holders and requirements outside those roots.
3. End eligible child loans before their parent loans.
4. Destroy initialized dependents before invalidating their lenders.
5. Release owned allocations after their payload cleanup.
6. Mark destroyed storage or components vacant/dead as appropriate.

Use reverse declaration order only to break ties between independent candidates.
State tests used by cleanup have fixed observation positions. Analysis checks
each represented cleanup alternative; execution follows the actual state.

An external survivor that needs a candidate's storage prevents that invalidation.
A source `drop` does not silently drop unrelated surviving values to make itself
legal. The return value is a survivor during function-local cleanup.

For a whole collection or recursive owned subtree, use a separately specified
whole-region cleanup rule. The rule must establish that every represented member
is destroyed and that no external dependent survives. A cycle of abstract loan
origins can denote a finite concrete chain. It is not permission to erase the
cycle. Reject an unsupported cleanup case until its transfer rule is validated.

Runtime cleanup uses an explicit task stack for recursive aggregates and frames.
Abstract cleanup uses fixed schema roles and the whole-region rule; it cannot
unroll one abstract node per recursive runtime child.

## 8. Finite Schemas and Prepared Vocabulary

### 8.1 Role Graph

```rust
struct Schema {
    root: SlotId,
    nodes: Arena<SlotId, RoleNode>,
    edges: Vec<RoleEdge>,
}

enum RoleKind {
    Value,
    InlineCell,
    AllocationLifetime,
    AllocationCell,
    MemberFamily,
    OpaquePayload,
    CallableEnvironment,
    FrameStorage,
}

enum EdgeKind {
    Field(FieldId),
    Variant(VariantId),
    IndirectPayload,
    FamilyMember,
    RecursiveBackedge,
}
```

Separate storage cells from allocation lifetimes. A borrow of a field inside a
Box requires that field's address and the allocation's lifetime. Moving the Box
handle preserves both. Moving the field's value out can invalidate an address
requirement even while the allocation remains live.

Expand each fixed product occurrence separately. In `Pair<List<T>, List<T>>`, the
two list families have independent role graphs. Nested arrays have separate
family levels. Close recursion only against an equivalent active expansion state
on the current path, including type substitution. Do not use a global visited
type-name set that merges sibling fields.

Opaque generic ports retain a link to the actual structured schema at a call.
The generic body cannot inspect undeclared structure. Whole-value transfers still
transport the full structured state through that port.

### 8.2 Specialization Admission

Compute the finite set of body/type/implementation shapes before capability
iteration. This is a type and schema preparation pass, not an effect pass.
Discover direct callees and the finite source implementations compatible with
callable ports. Runtime dispatch later narrows this conservative set.

Ordinary recursion with unchanged arguments is admitted. Finite parameter
permutations and finite closed substitutions are admitted. A substitution cycle
that grows a constructor around an argument, such as `f<T> -> f<Array<T>>`, is
outside the PoC unless a specified opaque boundary makes the schema regular.
Reject a proved expanding cycle with a specialization diagnostic. A preparation
resource limit is a compiler failure, not proof of nonregularity.

Nominal recursive data behind indirection is admitted when its constructor and
substitution state repeat. Inline layout recursion is rejected. A recursive
generator's inline child can therefore require boxing before its frame layout
is finite.

Do not monomorphize by runtime value or context history. The prepared shape table
can share one typed body with several schema substitutions. No MIR body cloning
is required for each capability context.

### 8.3 Reserved Roles

For each prepared body shape, reserve:

- Storage and loan origins for each creating MIR operation.
- Formal parameter, result, environment, and ambient boundary ports.
- Selection roles, including their storage and loan roles, for each selecting site.
- Residual family roles for repeated instances and recursive activations.
- Tag observations for variant carriers and their relevant nested components.
- Implementation observations for exact callable values and conditional family facts.
- Frame-state and cleanup initialization observations.
- Source-domain and permission-group roles for member operations.

Repeated execution of a site reuses this vocabulary. A selected instance that
survives must be folded into a designated residual role before the selection role
is reused. A local from a dead invocation cannot become live because the next
invocation uses the same static origin.

`Vocabulary` fixes predicate argument domains. A fact may be stored lazily, but
its arguments must come from these domains. No iteration number, runtime counter,
call string, fresh proof tree, or dynamic split history enters an abstract key.

## 9. Abstract State and Query Interfaces

### 9.1 Base State

```rust
enum BaseState {
    Unreachable,
    Reachable {
        may: BTreeSet<MayFact>,
        must: BTreeSet<MustFact>,
    },
}
```

Use the following predicate payloads as the initial fact vocabulary. Additional
predicates need a fixed argument domain and a stated concrete interpretation.

```rust
enum DependencyTarget {
    Cell(StorageRoleId),
    Allocation(AllocationRoleId),
    Loan(LoanRoleId),
    Input(BoundaryPortId),
}

enum MayFact {
    Depends(SlotId, DependencyTarget),
    LiveLoan(LoanRoleId),
    HeldBy(LoanRoleId, SlotId),
    Targets(LoanRoleId, SlotId),
    Parent(LoanRoleId, LoanRoleId),
    NeedsAddress(LoanRoleId, StorageRoleId),
    NeedsLifetime(LoanRoleId, AllocationRoleId),
    RestoreOnEnd(LoanRoleId, RestorationContractId),
    Cardinality(SlotId, CardinalityClass),
    Initialization(SlotId, InitAlternative),
    MayAlias(StorageRoleId, StorageRoleId),
    Implementation(SlotId, ImplementationId),
}

enum MustFact {
    ValidStorage(StorageRoleId),
    Full(SlotId),
    Vacant(SlotId),
    Owns(SlotId),
    ControlsPackage(SlotId),
    CanRead(SlotId),
    CanWrite(SlotId),
    Separate(SlotId, SlotId),
    BelongsTo(SlotId, DomainPortId),
    SameSource(SlotId, SlotId),
    Covers(DomainPortId, GroupMask),
}
```

`CardinalityClass` is Zero, One, or Many. `InitAlternative` is Full or Vacant.
`RestorationContractId` names prepared target/convention metadata. `GroupMask`
contains a sorted subset of fixed group-role IDs; it can start as an ordered set.

A reserved `LoanRoleId` links to one static loan origin and an input, creation,
selection, or residual role. Targets and parents are facts, not fields in the
origin's identity. Storage roles use the same distinction. This permits several
instance classes of one origin without allocating a new role per iteration.

Facts about callable-family members also carry a fixed scope selecting the
family schema and implementation label. This scope is a finite coordinate, not
a recursively nested fact wrapper. An exact callable uses its observation label.

Define consistency and normalization rules for these redundant observations.
For example, definite Full implies Full is the only possible initialization for
the same present leaf; Full and Vacant cannot both be guaranteed there. Aggregate
Full is derived from the active component schema. Keep derived queries out of
stored sets unless their normalization rules are tested with join and transfer.

| Family | Required facts or queries |
| --- | --- |
| Dependencies | Value-to-storage, value-to-loan, and value-to-formal-port requirements |
| Loans | Possible liveness, holders, targets, parent edges, address needs, lifetime needs, restoration obligations |
| Multiplicity | Possible cardinalities `Zero`, `One`, and `Many` for represented occurrences |
| Initialization | Possible Full/Vacant component states; definite Full; proved vacancy |
| Control | Guaranteed ownership, package control, read access, and write access as separate predicates |
| Storage | Validity, containment, inline relocation extent, indirect allocation membership, possible aliasing |
| Families | Uniform member guarantees, diagonal/cross separation, group membership, source association, exact coverage |
| Dispatch | Possible implementation labels associated with environment and operation-port state |
| Frames | Possible active states, saved storage, retained receiver loans, and active initialization flags |

Use typed fact enums with fixed argument types. Do not encode facts as strings.
Keep restoration obligations attached to their originating loan or boundary.
Nested or forwarded ordinary obligations survive an explicit `vacant` call.

For reachable states:

```text
less_or_equal(a, b) = a.may is a subset of b.may
                  and a.must is a superset of b.must

join(a, b).may  = union(a.may, b.may)
join(a, b).must = intersection(a.must, b.must)
join(Unreachable, b) = b
```

No may facts and no dependencies do not imply unreachability. Missing definite
Full does not prove vacancy. Full for an aggregate means Full for all components
required by its active schema. A family's uniform Full guarantee does not prove
that the family has a member.

The first implementation does not infer arbitrary integer predicates. It can
propagate Boolean possibilities and constants evaluated before analysis. The
constant vocabulary is fixed during preparation. Loop arithmetic cannot create
new numeric labels. Bounds and numeric failures remain checked runtime outcomes.

### 9.2 Bounded Partitions

```rust
struct PartitionKey { labels: Vec<ObservationLabel> }
struct AbstractState { entries: BTreeMap<PartitionKey, BaseState> }
```

The label vector follows a fixed observation order. Labels include inactive,
enum tags, exact callable implementations, frame states, and necessary internal
initialization tests. An absent map entry means unreachable. Store only reached
combinations; do not enumerate the Cartesian product.

Every partition contains the current whole environment. Join is pointwise.
An ordinary Boolean condition branches without creating a new observation key.
Enum tests filter compatible entries.

Carrier operations have explicit contracts:

| Operation | Association update |
| --- | --- |
| Move | Transport the tag/implementation association to destination observations. |
| Copy | Relate both carriers to the same current label where copying is permitted. |
| Overwrite | Join away the old destination labels, then install the incoming associations. |
| Drop | Remove the carrier association after checked cleanup. |
| Receiver mutation | Apply the change to every affected partition. |
| Unknown alias write | Update all possible affected carriers or forget their correlations conservatively. |

For callable families, condition member facts on implementation labels. One
global implementation label cannot describe a collection containing several
closure implementations. Selection exposes the alternatives associated with the
selected member; dispatch uses each alternative's own state.

### 9.3 Queries

Centralize semantic questions in `analysis::query`:

```text
definitely_full(state, place)
definitely_vacant(state, place)
has_present_occurrence(state, role)
has_access(state, place, operation)
has_package_control(state, role)
may_overlap(state, footprint_a, footprint_b)
surviving_address_requirements(state, moved_region)
surviving_lifetime_requirements(state, destroyed_region)
can_strong_update(state, selected_occurrences)
check_exit_obligations(state, boundary, exit_label)
```

Queries are pure. They return evidence for a guarantee or a structured missing
precondition. Absence of a may alias is usable only when the representation proves
that the may-alias relation is complete. Distinct symbolic names are not a general
separation proof.

### 9.4 Failure and Monotonicity

Define a checked-result order before implementing transfer helpers. Use an
absorbing unsafe top for a failed required safety check. A safe result below it
contains continuing states and a `MayAbort` bit. Unsafe top implies `Bad` and
conservatively covers all outcomes.

The implementation can represent unsafe top with a context status bit and avoid
materializing all successor tops. Every dependent caller must become unsafe.
This short circuit is valid because the root is rejected; it must not be printed
as a successful result with no exits.

When `bad` is true, stored exits and `may_abort` are diagnostic observations, not
a safe semantic result. The unsafe-top interpretation dominates those fields.

For safe inputs `a <= b`, require `step(a) <= step(b)`. If less precise input loses
a strong-update guarantee, use a sound weaker transfer or produce unsafe top.
Never let greater uncertainty turn a safety failure into success.

Source abort produces `MayAbort` and no continuing state. It is not unsafe top.
A possible bounds failure likewise does not set `Bad` if the source operation
defines that failure as abort.

## 10. Transfer Rules and Resource Families

### 10.1 Transfer API

```text
transfer_operation(program, context_shape, point, input) -> CheckedStep
transfer_terminator(program, context_shape, point, input) -> CheckedEdges
```

Transfers return new states and evidence. They do not mutate solver tables or
create contexts. Calls return a call request for the solver. Intrinsic transfers
use the same result and failure conventions.

Keep transfer composition explicit: validate access, perform the state change,
then validate the established invariant. Do not use a generic mutable fact-set
API that lets each caller delete arbitrary dependencies.

### 10.2 Core Operations

| Operation | Preconditions | State change |
| --- | --- | --- |
| `Copy` | Full source, read authority, copyable shape and duplicable capabilities | Construct independent value storage; retain dependencies and shared loan holders. |
| `Move` | Full source, transfer authority, valid surviving loans, relocation safety | Transfer the package; mark the source vacant; preserve referent identities. |
| `Borrow` | Present target, compatible control/access, valid lenders | Add a loan instance abstraction, holder, target, parents, and requirements; suspend conflicting access. |
| `Store` | Valid destination, suitable write authority, completed old-value cleanup | Install incoming structured state; use an exact update only for the selected occurrences. |
| `Drop` | Valid cleanup order and no incompatible external survivor | Destroy initialized components in place and release only their instances. |
| `Construct` | Compatible field packages and valid component transfers | Preserve separate field roles and dependencies. |
| `Project` | Valid active variant/index/field and access convention | Preserve target identity, dependency, and possible alias relationships. |
| Numeric/check operation | Correct ordinary types | Produce a value, a defined error variant, or possible abort. |

Incoming external loans participate even when a value has no stored dependencies.
Moving an integer's owner can be invalid because another value borrows that
storage. Movement checks also include loans transported inside the moved value.

An update of an exact controlled field can discard its old state. An update of
one unknown family member cannot discard all old family facts. Materialize the
selected member, update it, then fold it back under the family rules.

### 10.3 Selection and Folding

`Materialize(F, selection)` separates one selected occurrence from the residual
family. It preserves possible dependencies, aliases, and loan ancestry on both
parts where those facts can still apply. Consuming removal transfers the member's
token. Borrowing delegates a child token and keeps the owner token.

Before reusing a selection role:

1. Check whether the old selected occurrence is dead.
2. If it survives, identify its destination residual family.
3. Fold its complete state into that family.
4. Preserve its outstanding lender and escape requirements.
5. Reset only the now-free selection role.

Ending one loan with origin `l` does not clear `Live(l)` when other represented
instances may remain. A whole-family clear can remove that family contribution
only after proving destruction of every member. External holders remain tracked.

### 10.4 Separation

Store symmetric `Sep(a, b)` facts in a canonical pair order. The diagonal means
pairwise separation between distinct members of one family. Separation is not
transitive and does not itself provide permission.

When inserting an exact item `i` into family `F`, retain:

```text
Sep(new_F, new_F) only if Sep(old_F, old_F) and Sep(old_F, i)
Sep(new_F, y)     only if Sep(old_F, y) and Sep(i, y)
```

When the incoming group can have several members, require its own diagonal
separation as well. Union possible dependencies. Intersect applicable uniform
guarantees. Consume the incoming binding.

For a proven empty family, member dependencies are empty and member separation
is vacuous. Descriptor metadata and any independently retained source/lifetime
requirements remain separate. Empty-member guarantees cannot authorize indexing.

### 10.5 Coverage and Source Association

Coverage needs more than a binary split tree. Use a finite role mask:

```text
Cover(domain_port, role_mask)
SameSource(group_a, group_b)
BelongsTo(group, domain_port)
```

The mask ranges over the fixed group roles of the prepared interface. Its width
is fixed; the finite vocabulary includes all masks that rules can express. Store
only observed facts. This avoids a new witness node on each loop iteration.

`Cover(d, {A, B, R})` means that, for each represented concrete source instance,
the associated groups contain its complete disjoint domain. `BelongsTo` preserves
that instance association. Equality of `DomainOriginId` values cannot establish
`SameSource` or couple unrelated group instances.

Use these checked rewrites:

- Split replaces one covered role by its consumed outputs.
- Extract replaces the remaining role by selected-plus-residual roles.
- Append replaces a destination-plus-incoming group by the new destination.
- Proven-empty elimination removes a zero-member role from a coverage mask.
- Recombination consumes the complete covered groups and creates the whole role.
- Releasing a possibly nonempty group invalidates coverage that needs it.

Every rewrite also checks affine authority, source association, separation,
lenders, and layout requirements. A mask alone cannot create a group token.
Implement transport through many-to-one role maps with the fold rule, not simple
textual renaming of facts.

For `partition_rows`, the required sequence is:

```text
loop entry:  Cover(I, {A, B, R}) and pairwise group separation
take Some:   Cover(I, {A, B, selected, R})
route to A:  Cover(I, {A, B, R})
route to B:  Cover(I, {A, B, R})
take None:   R is empty; Cover(I, {A, B})
```

Normalize both routing branches to the destination roles before intersection.
This is how the backedge retains coverage. The proof must not mention classifier
parity, an integer loop counter, or the spelling `partition_rows`.

## 11. Interprocedural Boundaries and Tabulation

### 11.1 Solver Data

```rust
struct ContextKey {
    body: BodyId,
    schema_arguments: SchemaArgumentsId,
    entry: CanonicalEntryState,
    callable_bindings: CallableBindingsId,
}

struct ContextData {
    key: ContextKey,
    nodes: BTreeMap<ProgramPoint, AbstractState>,
    exits: BTreeMap<ExitLabel, AbstractState>,
    bad: bool,
    may_abort: bool,
    waiters: BTreeSet<WaiterId>,
}

struct Waiter {
    caller: ContextId,
    call_site: CallSiteId,
    callee: ContextId,
    continuation: BlockId,
    destination: PlaceId,
    boundary_map: BoundaryMapId,
    suspended_caller: AbstractState,
}

enum WorkItem {
    Visit { context: ContextId, point: ProgramPoint },
    ApplyExit { waiter: WaiterId },
}
```

`ExitLabel` distinguishes ordinary result alternatives and generator suspension
or completion alternatives. Nested result carriers remain in the exit state.
Status changes notify waiters even when the exit map is empty.

`CallableBindings` maps formal operation ports to finite implementation labels
and their schema interfaces. State-dependent capture facts remain in the entry
state and its associations. A changed exit does not create a context revision.

```rust
struct BoundaryMap {
    caller_shape: BodyShapeId,
    callee_shape: BodyShapeId,
    value_roles: RoleRelation<SlotId>,
    storage_roles: RoleRelation<StorageRoleId>,
    allocation_roles: RoleRelation<AllocationRoleId>,
    loan_roles: RoleRelation<LoanRoleId>,
    source_roles: RoleRelation<DomainPortId>,
    observations: ObservationMap,
    replaced_support: InterfaceSupport,
    frame_rule: FramingRuleId,
}
```

`RoleRelation<I>` is a sorted relation between callee and caller IDs of kind `I`.
It can express aliases and family folds; it is not assumed to be a bijection.
`InterfaceSupport` lists the role coordinates whose old facts the mapped exit
replaces. `ObservationMap` transports carrier labels. `FramingRuleId` identifies
the rule that permits preservation of the omitted caller component. None of
these fields contains a concrete runtime ID or an unbounded activation path.

### 11.2 Boundary Preparation

The boundary layout includes parameter values, referent storage, hidden callable
environments, results, incoming external loans, parent chains, and relevant
caller obligations. Start from these roots and close over storage, loan, holder,
source, and coverage relations that can affect an operation or escape check.

Summarize repeated ambient instances into predeclared boundary family roles.
Do not copy a fresh caller frame graph into a context key on each recursive call.
All boundary roles belong to the finite prepared vocabulary.

Classify caller state into:

1. The imported boundary component, including every cross-boundary relation.
2. The unaffected component justified by the frame rule.

Begin with a conservative boundary that includes the complete relevant connected
component. Omit more facts only after a framing test and argument establish that
the omitted component cannot be read, changed, invalidated, or retained by the
callee. Resource usage is preferable to an unsound omission.

### 11.3 Normalization

Normalize actual boundary roles to formal roles in parameter order, environment
order, and schema-edge order. Preserve shared targets, possible aliases, source
coupling, incoming loans, parent relations, and restoration obligations.
Use finite residual roles when several instances share a formal family.

Canonicalization sorts finite facts and partition labels. It does not unfold
recursive graphs or drop obligations. The reverse mapping stays in the waiter;
it is not part of the callee key. Two alpha-equivalent entries can therefore share
one context while returning to different caller storage.

Normalize incoming storage and loan origins to the corresponding formal ports.
Keep their concrete caller identity and diagnostic provenance in the boundary
mapping. Callee-created origins retain their prepared site labels. Otherwise two
equivalent borrows created at different call sites could never share an entry.

Alias-related arguments must not become independent merely because they occupy
different formal parameter positions. Formal-to-actual maps can be many-to-one.
Conflicting access is checked before the call and during the callee transfer.

### 11.4 Call Algorithm

For each applicable caller partition and implementation:

1. Validate the entry types, call-site `vacant` markers, initialization, and control.
2. Prepare argument transfers and the receiver environment.
3. Construct and canonicalize the callee boundary entry.
4. Intern the immutable context key.
5. Register or update a waiter for that caller, call site, context, and boundary map.
6. Seed a new context's entry point when needed.
7. Apply existing exits and status to the waiter.

Deduplicate waiters by those structural identities. If the suspended caller state
grows, join it only with states using the same boundary recipe, then reapply known
exits. A changed entry creates or reuses a different immutable context key; it
does not mutate an old key in place.

### 11.5 Applying an Exit

`apply_exit(waiter, callee_exit)` performs these steps:

1. Map the callee's result and affected boundary state back to caller roles.
2. Remove the saved facts about the boundary component that the exit replaces.
3. Install the mapped current state, including changed loans and obligations.
4. Combine it with the justified unaffected caller component.
5. Rebuild cross-component relations from the complete mapped boundary.
6. Install return-tag and implementation associations.
7. Join the result into the matching caller continuation.

This is replacement of the projected component, not union with the pre-call
component. The projection must include incoming loans that survive. A cleanup
effect cannot remove an unrelated external holder. Weak updates inside a family
are already reflected in the callee's conservative exit state.

Check return obligations after callee-local cleanup. Every ordinary exclusive
target must be Full on each returning partition. A declared vacant target must
be Full on `Ok`. `Err` can expose only the allowed vacancy while preserving all
other obligations. The violation sets `Bad`; do not hide it by deleting the exit.

### 11.6 Worklist Algorithm

```text
seed requested roots
while worklist has an item:
    remove the item from the pending set
    if item visits a point:
        read the joined input state
        execute the operation or terminator transfer
        join continuing states into successor points
        register calls through the call algorithm
        join return/suspension states into the context exit table
        update Bad and MayAbort
        notify waiters when any exit or status grows
    if item applies an exit:
        propagate callee status to the caller
        map each available callee exit through this waiter
        join mapped states into the caller continuation
```

Enqueue only changes. Use deterministic FIFO scheduling first. Recursion and
mutual recursion require no separate summary compiler or recursive Rust analysis
call stack. A recursive context with no discovered exit leaves its callers'
continuations unreachable.

If a callee discovers an invalid prefix before divergence or abort, all waiters
receive `Bad`. If a callee only aborts, callers receive `MayAbort` and no return
state. Safe nontermination can leave both the return table and `MayAbort` empty
after convergence.

### 11.7 Finiteness and Limits

The implementation must account for finite body shapes, schemas, atoms, labels,
entry states, callable assignments, points, and boundary maps. Contexts are
created only when reached. This can still produce a large finite table.

This solver tabulates whole entry states. It relies on monotonicity and does not
claim fact-wise IFDS distributivity or the associated complexity bound. Related
loan, ownership, and source facts stay together throughout a transfer.

Do not introduce context subsumption, widening, path-count cutoffs, or dropped
correlations in the initial solver. Memory/context/partition limits return
`AnalysisIncomplete` with counts and the active body. They do not turn an
unfinished table into a checked program.

Use an injectable limit in tests to force each failure path. A scheduling
watchdog in a regression test can fail the test; it cannot define language
acceptance or replace the fixed-point termination argument.

## 12. Concrete Interpreter

### 12.1 Machine State

```rust
struct Machine {
    storage: Storage,
    permissions: PermissionStore,
    loans: LoanStore,
    domains: DomainStore,
    activations: Vec<Activation>,
    output: Vec<u8>,
    trace: TraceSink,
    limits: ExecutionLimits,
}

struct Activation {
    id: ActivationId,
    body: BodyId,
    type_arguments: Vec<TypeId>,
    locals: Vec<CellId>,
    point: ProgramPoint,
    return_to: Option<ReturnContinuation>,
    frame: Option<CellId>,
}

struct Cell {
    allocation: StorageRegionId,
    ty: TypeId,
    state: CellState,
}

enum CellState { Vacant, Present(RuntimeValue) }
```

Use an explicit activation stack. Source recursion must not use recursive host
interpreter calls. A return continuation records its caller activation,
destination, and continuation point. Generator resume reuses saved frame storage
instead of reconstructing locals from a new activation's values.

`RuntimeValue` covers primitive bits, products, tagged variants, owner handles,
references, callables, iterator state, and generator frames. Aggregate components
have explicit cells so partial initialization can be observed and cleaned up.
A reference contains a target descriptor, metadata, and its authority/loan IDs.
It never contains a Rust reference into a host vector.

Do not implement general `Clone` for affine runtime values. Diagnostic snapshots
use a separate observation type that cannot enter execution as a value.

### 12.2 Storage and Relocation

Allocate distinct concrete IDs for calls, frame instances, heap allocations,
loan instances, source domains, and permission groups. Preserve their static
origin as separate trace metadata.

Moving an inline value transfers its initialized content into destination cells.
Stored references keep their original target IDs. They are never rebased to make
a move appear safe. Moving an owner handle preserves the separately allocated
payload cells. Unboxing or array growth can relocate those payload values.

A move out of a borrowed slot leaves that slot's storage alive and vacant. The
controlling reference can restore the slot. Do not invalidate every reference to
the slot by incrementing an epoch on any move. Check the operation's surviving
address requirements and authority before moving its content.

`StorageDead` and allocation release invalidate storage after cleanup. A stale
reference still names the dead storage and produces a resource violation if used.
Array growth allocates new backing storage, checks every actual element move,
then releases the old storage. Array handle movement does not perform that growth.

### 12.3 Concrete Loans and Permissions

```rust
struct LoanInstance {
    origin: LoanOriginId,
    mode: RefMode,
    target: ConcreteFootprint,
    parents: BTreeSet<LoanInstanceId>,
    holders: BTreeSet<ValueOccurrenceId>,
    address_requirements: BTreeSet<CellId>,
    lifetime_requirements: BTreeSet<StorageRegionId>,
    restoration: Vec<RestorationObligation>,
}
```

The permission store records ownership tokens, delegated access, group membership,
and current controllers. Child loans can suspend parent access without removing
ownership. Shared-reference copy adds a holder under the shared rules. Exclusive
authority is transferred, not copied.

Before each operation, validate initialized use, access compatibility, target
liveness, parent relations, and the relevant movement or cleanup requirements.
After each operation, check token uniqueness and valid ownership relationships
in test/debug mode.

Exact footprints can use ordered cell sets in the first interpreter. Row member
identity remains separate from cell footprints: a zero-column row has a member
identity even though it contains no cells. This prevents empty footprints from
creating duplicate member authority.

### 12.4 Outcomes

```rust
enum ExecutionOutcome {
    Returned { value: ObservedValue, output: Vec<u8> },
    Aborted { reason: AbortReason, span: Span, output: Vec<u8> },
    ResourceViolation { violation: ResourceError, trace: TraceId },
    Incomplete { limit: ExecutionLimit, point: ProgramPoint },
}
```

A normal checked run that reaches `ResourceViolation` is a compiler defect. Direct
interpreter tests can intentionally reach this outcome. Bounds failure, checked
arithmetic failure, and allocation failure are source aborts where the contract
specifies abort. Layout failure and parse failure return ordinary error values.

An execution instruction limit reports incomplete execution. It does not prove
source divergence or trigger source cleanup. Source abort also performs no source
cleanup. Host memory disposal after stopping the machine is not a language event.

### 12.5 Numeric Semantics

Use a fixed initial target with 64-bit `usize`. Store this in `TargetSpec`; do not
derive it from the interpreter host. All size calculations use the target's
checked arithmetic before conversion to a host allocation length.

Represent integers as a signedness/width plus canonical bits. Use widened checked
arithmetic for the supported widths. Check division by zero and signed minimum
divided by minus one. Validate shift counts before shifting. Define signed right
shift, integer division, and checked left shift explicitly.

Represent floats by binary32/binary64 bits. Isolate arithmetic and conversion in
`runtime::numeric`. Host operations are permitted only where the implementation
has validated the required precision and rounding. Do not combine separate source
operations into fused arithmetic.

For float-to-integer conversion, classify NaN/infinity, truncate, then check the
mathematical integer against the target range. Avoid a range test that converts
`i64::MAX` or `u64::MAX` to a rounded float. A bit-decomposition implementation
can make those boundaries explicit. Host saturating casts are not the language
conversion rule.

Integer-to-float and float narrowing need nearest, ties-to-even rounding. Test
halfway values, precision loss, signed zero, subnormals, overflow to infinity,
and all integer range boundaries. NaN payload preservation is not required.

Do not erase intermediate conversions in a chain. A defined abort in the middle
of a chain remains observable. Constant evaluation, if added later, must use the
same source semantics and preserve handled `Err` outcomes.

## 13. Prelude Contracts and Matrix Representation

### 13.1 Registry

Each intrinsic has an `IntrinsicId`, ordinary signature, parameter conventions,
resource contract ID, abstract implementation, concrete implementation, and tests.
The registry is the only name-to-intrinsic binding point.

```text
source name -> intrinsic definition -> IntrinsicId
IntrinsicId -> analysis::intrinsics transfer
IntrinsicId -> runtime prelude operation
```

Contract descriptions are data about parameters, storage effects, outcomes, and
required rules. Do not build an interpreter for a new contract-expression language.
Write explicit Rust transfers for the small trusted primitive set.

Ordinary library functions are parsed and lowered with the user program.
`replace`, `partition_rows`, `cells_mut`, and `zip` must use checked bodies when
provided. Neither code spelling nor a recognized callback body grants effects.
The integration example supplies its own routing and generator bodies.

### 13.2 Minimum Operations

| Group | Operations | Required resource behavior |
| --- | --- | --- |
| Arrays | `array`, `len`, `push`, `remove`, `clear`, indexed access | Transfer elements, check relocation on growth/removal, retain family facts, clean up all members on clear. |
| Boxes | `boxed`, `unbox` | Distinguish handle movement, payload movement, and allocation release. |
| Replacement | Ordinary `replace` body | Return the old structured state; install the incoming state; check both moves. |
| Slices | `split_at`, compatible recombination, checked projection | Consume or delegate permissions with source, separation, coverage, and layout evidence. |
| Text/numeric I/O | `print`, `print_i64`, `parse_i64` | No hidden retained input loan; preserve defined parse errors and exact output bytes. |
| Termination | `abort` | No return, no source cleanup, and no loss of earlier `Bad`. |
| Generators | Known-frame constructor and `resume` | Build frames, dispatch states, retain yield loans, and establish only proved completion effects. |
| Matrices | All interfaces in `row_pipeline.md` Section 2 | Validate dimensions, transfer row authority, retain membership, validate layouts, and recombine complete groups. |

Freeze precise signatures for the prose-only operations before their milestone.
For example, use `remove<T>(&mut Array<T>, usize) -> T` and
`clear<T>(&mut Array<T>) -> void`. A compatible slice recombination API must make
its invalid-source/layout outcome explicit. Keep these additions in the decision
record and conformance map.

### 13.3 Matrix Data

```rust
struct MatrixValue {
    source: DomainInstanceId,
    allocation: AllocationId,
    rows: u64,
    columns: u64,
}

struct RowViewValue {
    source: DomainInstanceId,
    permission: GroupInstanceId,
    columns: u64,
    layout: RowLayoutValue,
}

enum RowLayoutValue {
    IndexTable { table: AllocationId, count: u64 },
    Stride { first: u64, count: u64, step: u64 },
}
```

The permission ledger records exact member authority for the concrete oracle.
The layout is the execution representation used to map logical rows. Do not treat
the ledger's diagnostic membership data as a hidden replacement index table.
After compaction, indexing computes the mapping from the stride and verifies
authority without reading a saved routing table or rerunning the classifier.

Matrix storage remains fixed while row permissions or child loans require it.
Grouping moves descriptors and permissions, not matrix elements.

### 13.4 Primitive Transition Contracts

`matrix_from_values` validates dimensions, count, and allocation arithmetic before
construction. It transfers values in source order. Its resource checks include
any physical relocation performed by that construction.

`matrix_rows` creates a domain-bound full group from the matrix's exclusive
package. Matrix elements remain initialized. Source and lender requirements stay
with the group.

`split_rows` consumes the input group. It returns ordered prefix and suffix groups
with exact coverage. Empty groups retain source-domain metadata and no members.

`take_row` returns `Some` with the first row's transferred authority and leaves
the residual descriptor Full. The extracted permission depends on source storage,
not merely on the mutable remainder descriptor. `None` establishes exhaustion.

`append_rows` consumes incoming member authority. It requires compatible source
identity and disjoint authority. The abstract transfer uses insertion/fold rules
for separation and coverage. Concrete execution appends the stored row decisions
in order; it never invokes the classifier.

`try_row_layout` uses a validation phase before a commit phase:

1. Check source association and descriptor invariants.
2. Require a positive step.
3. Compute candidate indices with checked arithmetic.
4. Check bounds and uniqueness.
5. Compare the candidate's complete ordered membership with the held group.
6. On failure, return the unchanged view and a layout error.
7. On success, install the stride representation and release the index table.

Overflow here is `Err`, not ordinary arithmetic abort. Empty layouts enumerate no
member and cannot access an element. They still require a positive step and the
same source association. State the treatment of unused `first` values explicitly
in the contract; the proposed default is to permit them for count zero.

`element_mut` validates logical bounds, layout, and held authority. It creates a
child loan with the view/receiver and source requirements. Different numbers
within one group do not independently authorize overlapping live exclusive loans.
Separate groups can authorize simultaneous access after their separation checks.

`recombine_rows` consumes complete compatible groups after conflicting children
end. It checks source instance identity and exact coverage, restores source row
order, and forms the full view. Separation alone is insufficient. It cannot grant
authority for a missing or previously released member.

### 13.5 Representation Tests

Trace `IndexTableAllocated`, `IndexTableReleased`, `GroupTransferred`,
`ElementBorrowed`, and `SourceCellWritten`. A compact-layout success must release
its table. A failed conversion must retain the original representation and tokens.
Check table allocation IDs, not only a final live-table counter.

The interpreter's ghost permission data can remain proportional to the source
size. The compactness assertion concerns the view's execution descriptor and its
membership table. Document this distinction so tests do not claim a constant-space
interpreter merely because the production-style descriptor became compact.

## 14. Diagnostics, Dumps, and CLI

### 14.1 Diagnostics

```rust
struct Diagnostic {
    code: DiagnosticCode,
    message: String,
    primary: Span,
    related: Vec<RelatedSpan>,
    notes: Vec<String>,
}
```

Separate syntax, type, capability, resource-limit, and internal-invariant errors.
Capability diagnostics identify the attempted operation, missing guarantee or
surviving dependency, its creation site, and the relevant call/exit site.

Store evidence outside semantic states and context keys. Use bounded witness
records keyed by rule, point, and context. Recursive evidence uses references to
existing records, not an expanding call-history tree. Prefer one short stable
witness per failure before adding alternate explanations.

Use `ariadne` only to render diagnostics. Tests also inspect structured error
codes and labels so a snapshot update cannot conceal a changed acceptance result.

### 14.2 Command Surface

```text
some-lang check program.lang
some-lang run program.lang
some-lang dump mir program.lang
some-lang dump schema program.lang
some-lang dump analysis program.lang
```

Default source checking uses `main` as the capability root and checks all body
types. Missing or invalid `main` is a diagnostic for this executable workflow.
Tests use the library API to select other bodies and supply explicit entry states.

`run` requires a complete successful analysis result. Program output goes to
stdout; diagnostics and optional trace output go to stderr or a specified file.
Dump commands produce deterministic text. A failed analysis dump is labeled
rejected or incomplete and cannot be reused as a checked result.

Use a small standard-library argument parser. Suggested exit codes are: `0` for
success, `1` for source rejection, `2` for usage/I/O/resource-limit failure, `3`
for source abort, and `4` for an internal defect or accepted-program resource
violation. Freeze these codes with CLI tests.

### 14.3 Dump Contents

| Dump | Required contents |
| --- | --- |
| MIR | Body/signature, local types and roles, places, blocks, spans, cleanup edges, calls, and frame states |
| Schema | Separate field roles, family and indirect edges, recursion backedges, reserved selections, boundary ports, and origin tables |
| Analysis | Immutable context keys, point states, exits, status, waiter mappings, and counts |
| Trace | Concrete instances, static origins, call/return events, permission transfer, cleanup, suspension, allocation, and source writes |

Sort facts by semantic IDs and labels. Do not expose pointer addresses, hash
iteration order, or process-specific values in snapshots.

## 15. Verification Strategy

### 15.1 Test Layers

| Layer | Purpose | Pass condition |
| --- | --- | --- |
| Syntax/type fixtures | Establish source-language conformance | Exact success/failure class and relevant spans |
| MIR assertions | Establish lowering behavior | Required operations, control edges, evaluation counts, and cleanup survivors |
| Domain properties | Check algebra and transfer laws | Join laws, partial-order laws, and monotonicity on valid states |
| Solver fixtures | Check matching and convergence | Expected contexts, exits, status propagation, and caller mappings |
| Concrete resource tests | Validate the interpreter's independent checks | Expected transitions and violations for deliberately invalid MIR |
| Differential tests | Detect abstract under-approximation | Every checked small concrete execution is covered |
| Integration | Exercise the complete source path | Expected source cells, output, and resource events |

Snapshots support these assertions. They are not the semantic oracle.

Track the source specification by section, with these implementation owners:

| Syntax section | Implementation owner | Main completion milestone |
| --- | --- | --- |
| 1. Lexical rules and files | Lexer, parser, declaration collection | M2 |
| 2. Types and values | Type interner, inference, copy rules, runtime values | M2; resource-bearing cases extend through M6 |
| 3. Bindings and places | Resolution, place lowering, access and relocation | M2/M3 |
| 4. Expressions and blocks | Pratt parser, numeric semantics, CFG lowering | M2 |
| 5. Functions and contracts | Signatures, boundaries, tabulation | M3/M4 |
| 6. Structs, enums, patterns | Type definitions, pattern checking, structured state | M2/M4 |
| 7. Branches and loops | CFG lowering, iteration, cleanup, family transfers | M2/M5/M6 |
| 8. Errors and vacancy | Result partitions, return checks, `?` lowering | M4 |
| 9. Closures | Capture resolution, environments, implementation associations | M4 |
| 10. Lending generators | Frame preparation, resume, relocation, cleanup | M6 |
| 11. Prelude and resource loop | Registry, ordinary library code, array/slice contracts | M5 |
| 12. Matrix views | Row contracts, coverage, layout validation, integration | M7 |
| 13. PoC boundaries | Driver rejection paths and complete conformance audit | M8 |

Each row in `docs/conformance-map.md` must name a rule, positive fixture where
applicable, negative fixture where applicable, and a semantic assertion. A parser
fixture alone cannot cover a rule about capabilities or execution.

### 15.2 Concrete-to-Abstract Correspondence

`validation::observe` computes `MayObs` and `MustObs` from concrete storage,
permission, and loan data. It uses a role interpretation supplied by prepared
schemas, current activations, and boundary maps. It does not call an abstract
transfer to predict which facts should exist.

For each reachable concrete observation at a MIR boundary, require:

```text
MayObs(concrete) is a subset of abstract.may
abstract.must   is a subset of MustObs(concrete)
concrete labels select a reachable abstract partition
```

A loan can have the same origin as another concrete loan while occupying a
different selected/residual role. The role interpretation must preserve both
instances. No comparison may equate them solely through the origin field.

Trace correspondence starts from the checked root context. At a concrete call,
follow the compatible registered boundary/context mappings and implementation
labels. At return, follow their matched waiter continuations. A context match
must account for ambient obligations, not just the callee body and payload types.
Several abstract alternatives can cover one execution; retain the compatible
alternatives instead of guessing one by body name.

Check coverage before and after each MIR operation and terminator. Internal
cleanup microsteps run their concrete invariant checks and have dedicated local
contract tests. A terminal abort must be represented by the context's `MayAbort`.
Reject a resource violation reached by a statically accepted trace immediately.

Small-state tests can enumerate short legal operation sequences and several
branches. `proptest` can generate concrete states, abstract them, and derive
comparable abstract pairs by sound joins or loss of guarantees. Do not generate
arbitrary contradictory fact sets and call them valid states.

### 15.3 Required Regressions

| Area | Required cases |
| --- | --- |
| Lexer/parser | Nested `>>`, specialization beside comparisons, closure pipes beside Boolean operators, comments, strings, record conditions, tuple patterns, and all `as` precedence cases |
| Types | Contextual literals, direct signed minima, no implicit numeric conversion, independent `as` operand inference, rigid generic parameters, callable conventions, and nonregular specialization rejection |
| Lowering | Left-to-right calls and fields, short-circuit side effects, saved assignment destinations, partial capture construction, `?`, and every loop exit |
| Initialization | Partial records, moved fields, known vacancy, uncertain vacancy, ignored values, and cleanup of only present components |
| References | Shared copies, affine transfers, reborrows, shared access to an exclusive descriptor, lender escape, and immutable descriptors used to mutate referents |
| Boundaries | Ordinary Full on both Result tags, marked vacancy, ordinary ancestor restoration, and vacancy propagation through callbacks and `?` |
| Correlations | Match selects the right current receiver state; overwrite, drop, copy, move, and alias mutation do not resurrect old state |
| Callables | Capture-at-creation versus use-at-call, unused captures, nested captures, consumed capture on a second invocation, mutable captured fields, and heterogeneous callable families |
| Storage | Inline movement, Box handle movement, unboxing, moving a containing aggregate, array growth, array removal shifts, and allocation release |
| Families | Empty insertion, diagonal separation, selected/residual separation, escaped selections, origin reuse, whole clear, and non-transitive separation |
| Coverage | Both routing branches, permutation of resources, exhausted remainder, released nonempty group, wrong source instance from the same origin, and incomplete recombination |
| Recursion | Direct and mutual recursion, unchanged and swapped field sources, shared entry reuse, recursive local escape, and no-return fixed points |
| Status | Bad before abort, Bad before infinite recursion, callee status changes with no exits, and late exit updates reaching existing waiters |
| Frames | Fresh/suspended/completed moves, outer aggregate moves, boxed suspended frames, outward loan blocking re-entry, completion refinement, conditional cleanup, and child-first destruction |
| Numeric behavior | Every integer boundary, divide/shift failure, float rounding, NaN/infinity, signed zero, truncation, and chained intermediate conversions |
| Limits | Forced preparation, context, partition, and execution limits; none can produce acceptance |

For the shared-context test, use two callers with alpha-equivalent entries and
different concrete/abstract destinations. Assert one reused callee context and
two correct independent return mappings. Add a third caller with different alias
or incoming-loan state and assert that it is not merged unsafely.

For stale-state replacement, have a callee end an internal restriction. Assert
that the caller can perform the newly permitted move, while a separate surviving
external loan still blocks an invalid move. This detects both stale joins and
over-aggressive deletion.

### 15.4 Matrix Acceptance

Compile and run `examples/row_pipeline.lang` without a special entry in the
intrinsic registry. Compare stdout byte-for-byte with `row_pipeline.stdout`.
Check the matrix independently:

```text
15 14 19 26
24 38 34 28
19 30 43 58
72 62 50 36
27 46 67 90
```

Assert five classifier invocations, eight yielded zip pairs, twenty source-cell
writes, group totals 454 and 344, checksum 798, and truncated mean 39. Count the
two initial swap writes separately from the twenty calibration writes.

Require these trace properties:

- The first layout conversion returns the original view with an error.
- Both successful stride conversions release their membership tables.
- Indexing never invokes the classifier again.
- The ninth zip attempt resumes both children in left-to-right order.
- The unmatched left projection is destroyed without a calibration write.
- The left child can remain suspended when zip completes.
- Zip is destroyed before children; children are destroyed before view reborrows.
- The tail revisits the unprocessed source cell and writes 27 to it.
- Recombination consumes the complete groups and allows a fresh full view.
- All source cell writes use held authority for those exact cells.

Repeat the case with empty, equal-length, left-shorter, and right-shorter groups.
Add zero rows, zero columns, one row, and odd row counts. Add a stateful lookup
classifier whose groups cannot use a stride. The same body and contracts must
work without classifier recognition.

### 15.5 Evidence and Limits of Testing

`docs/transfer-contracts.md` records each primitive's preconditions, concrete
transition, abstract transition, footprint, local simulation argument, and tests.
Give separate arguments for freshness, materialization, folding, loan end,
cleanup, call substitution, framing, and carrier updates.

Property tests and execution agreement can find defects. They do not complete
the memory-safety theorem in the semantic draft. Do not advertise a proof until
the stated local obligations and their composition have been established.

## 16. Implementation Work Packages

Each milestone must leave an executable test path. Extend that path through the
next feature instead of creating disconnected subsystem prototypes. Do not start
the full surface frontend before the first resource transitions can execute.

```text
M0 contracts and package
  -> M1 MIR + concrete storage + base transfers
  -> M2 early source path
  -> M3 calls, boundaries, and recursion
  -> M4 variants, vacancy, and closures
  -> M5 families and coverage
  -> M6 lending frames
  -> M7 matrix integration
  -> M8 complete conformance and review
```

Numeric conformance begins in M1 and expands in M2. Differential checks begin in
M1 and expand with every transfer. Full-surface parser tests can grow after M2,
but they must not delay boundary, family, and frame validation.

### M0. Freeze Contracts and Create the Package

**Files:** Cargo metadata; `ids`, `source`, `diagnostic`, `support::arena`;
the three implementation documents under `docs/`.

Tasks:

1. Select and pin an exact stable Rust release available when implementation starts.
2. Add only `ariadne`, plus `insta` and `proptest` as development dependencies.
3. Generate `Cargo.lock` and retain it with the package.
4. Establish typed IDs, source spans, deterministic arenas, and structured diagnostics.
5. Record the defaults and unresolved contract points in Section 17.
6. Create a conformance inventory from all 13 syntax sections and matrix checks.
7. Specify the base-domain order and unsafe-top semantics in executable test terms.

**Exit gate:** The package builds; CLI argument errors render; every documented
rule has a proposed fixture ID; no capability fact is justified by a function name.
Do not label a contract gap as solved because a placeholder test exists.

### M1. Execute a Small MIR Resource Model

**Files:** `mir::body/place/verify`; runtime storage, values, loans, numeric, and
machine; base analysis facts, queries, and transfers; MIR test builder.

Tasks:

1. Implement constants, fields, copy, move, borrow, store, drop, branch, and return.
2. Represent vacant fields and incoming loans explicitly.
3. Implement concrete storage and token validation independently of abstract rules.
4. Implement base joins and a one-body worklist.
5. Add concrete observation checks for this subset.
6. Execute deliberate invalid MIR to validate resource-violation reporting.

**Exit gate:** Tests distinguish Full, ownership, and access; an internal or
external live address requirement blocks an invalid move; in-place cleanup can
end an internal dependency; all accepted small traces satisfy abstract coverage.

Required fixtures include an integer replacement, a partially moved record,
shared-reference copying, child reborrowing, a source abort with no cleanup, and
an invalid prefix before that abort.

### M2. Connect Source to the Same MIR

**Files:** Lexer, parser, declaration resolution, type inference, lowering,
patterns, MIR finalization, and driver.

Tasks:

1. Parse the core source subset and declaration signatures.
2. Lower expressions and statements while collecting constraints.
3. Add scalar/tuple/record/enum typing, references, branches, loops, and early exits.
4. Resolve implicit copy requests and numeric operations.
5. Add scope cleanup requests and saved assignment destinations.
6. Expose `check`, `run`, and MIR dumps for this subset.

**Exit gate:** A source program uses the M1 runtime and checker with no second
execution model. Evaluation-order tests observe real side effects. AST bodies
are released before analysis. Undefined source features produce explicit
development-stage diagnostics rather than fabricated semantics.

### M3. Add Calls, Boundaries, and Recursive Tabulation

**Files:** Schema construction and vocabulary; specialization; analysis boundary,
context, and solver; runtime call/return support.

Tasks:

1. Construct regular schemas and reject expanding specialization cycles.
2. Implement boundary closure, canonicalization, and exact inverse mappings.
3. Intern immutable context keys and register waiters.
4. Replace affected caller state on return.
5. Propagate status independently of returned states.
6. Add generic forwarding with structured actual payloads.
7. Add direct and mutual recursion through the same worklist.

**Exit gate:** Equivalent entries reuse a context without crossing callers;
incoming loans and aliases survive normalization; a recursive invalid prefix is
rejected with no discovered return; safe no-return recursion stabilizes; generic
wrapper chains preserve independent fields.

Do not continue to high-level integration if stale caller facts or ambient
dependency loss remain unresolved.

### M4. Preserve Variants, Vacancy, and Callable Environments

**Files:** Partition domain; closure resolution/lowering; callable dispatch;
return obligations; diagnostic evidence.

Tasks:

1. Add fixed variant and implementation observation positions.
2. Transport, overwrite, forget, and refine carrier associations.
3. Check ordinary and vacant entry/exit conventions.
4. Lower explicit and implicit closure captures in source order.
5. Check environment transitions at each invocation.
6. Implement `?` with the normal cleanup and return contract.

**Exit gate:** The documented `try_update` and `configure` behaviors work; ordinary
Full is retained on error without rollback; invalid vacancy forwarding fails;
capture initialization and invocation have different effects; a consumed capture
cannot be called again; receiver mutation cannot resurrect an old tag-conditioned
guarantee.

### M5. Establish Family and Coverage Rules

**Files:** Family transfers; selection preparation; array and slice contracts;
concrete group/token operations.

Tasks:

1. Implement fixed selection/residual roles.
2. Implement consuming split, selection, insertion, folding, and whole clear.
3. Add diagonal separation and fixed-mask coverage.
4. Preserve per-source instance associations across calls.
5. Add owned and borrowed array iteration.
6. Add array growth and removal relocation checks.
7. Run the `single_bytes` loop and a minimal two-output routing loop.

**Exit gate:** The loop retains separation and coverage without new abstract
origins per visit; escaped selections survive reuse; ending one origin instance
does not erase another; wrong-source recombination is detected even when both
sources share an allocation site.

Prove and test the n-ary coverage rewrites before relying on the complete matrix
program. A test that only checks final numeric output does not pass this gate.

### M6. Add Lending Frames and Their Cleanup

**Files:** Frame preparation; generator typing/lowering; resume boundary;
runtime frame operations and cleanup.

Tasks:

1. Build constructor, initial, yield, and completed frame states.
2. Keep all generator locals in the frame and track active initialization.
3. Integrate suspension exits into context/waiter tables.
4. Implement retained receiver and yielded child loans.
5. Implement state-aware in-place destruction.
6. Test frame relocation through values, aggregates, arrays, and boxes.
7. Run ordinary zip over lending sources, including unequal lengths.

**Exit gate:** `Some` and `None` expose the correct current frame state; ending a
yielded child does not erase an internal self-borrow; Box handle movement succeeds
where unboxing fails; unfinished children can be destroyed in valid order; zip
completion does not assert child completion.

Admit recursive frame schemas only when their owned layout and cleanup rule pass
the regular-schema and whole-region checks.

### M7. Complete Matrix Routing and Calibration

**Files:** Matrix and row-view concrete operations; their abstract contracts;
matrix tests; trace assertions.

Tasks:

1. Add dense matrix storage and domain-bound row groups.
2. Add consuming row split, extraction, append, access, and recombination.
3. Add index-table layout and checked stride conversion.
4. Run the ordinary `partition_rows` body with parity and stateful lookup callbacks.
5. Run the complete calibration example through parsing, checking, and execution.
6. Verify resource traces and all edge-size variants.

**Exit gate:** Every assertion in Section 15.4 passes. Both stride tables are
released. Callback counts and source-cell writes are correct. No routing-specific
intrinsic or trusted zip implementation exists.

### M8. Complete Conformance and Review

**Files:** Remaining syntax cases, diagnostics, snapshots, driver limits,
conformance map, and transfer argument records.

Tasks:

1. Complete the syntax/type/runtime inventory, including numeric edge behavior.
2. Add all negative capability and early-exit cases.
3. Run property and small-program differential tests with reproducible seeds.
4. Exercise every resource-limit outcome.
5. Review all fact deletion, role merging, and call-boundary omission sites.
6. Measure context, partition, fact, and trace counts on acceptance programs.
7. Remove temporary scaffolding and duplicated transfer logic.

**Exit gate:** The conformance map has no unimplemented required case; normal
`run` cannot bypass analysis; all milestone tests pass; the transfer records state
remaining proof limitations without claiming a completed safety theorem.

## 17. Decisions to Record Before Implementation

The source documents leave some execution details and proof constructions open.
Use this table to prevent an accidental host-language default from becoming a
language rule. The defaults below are implementation proposals. Add them to the
decision record, and synchronize the normative documents where source behavior
is affected.

| Topic | Proposed decision or required resolution | Deadline |
| --- | --- | --- |
| Target object width | Use an explicit 64-bit `usize` target; do not inherit host width. | M0 |
| Prelude lookup | Reserve intrinsic/type names; let source definitions shadow ordinary prelude library bodies. | M0 |
| Completed resume | Return `None` again, with no repeated cleanup or new loan. Record this behavior explicitly. | Before M6 |
| Empty stride layout | Require positive step; do not evaluate a member index when count is zero; permit unused `first` values. | Before M7 |
| Text parse details | Define exact `parse_i64` grammar. A small default is optional ASCII sign plus decimal digits, full-input consumption, no whitespace/separators, and range failure as `Err`. | Before text runtime tests |
| Missing prelude signatures | Freeze remove, clear, slice recombination, and any owned-text construction needed by fixtures; specify abort versus error outcomes. | Before the relevant contract is coded |
| Vacant call and loan restoration | Identify which marked call-created loan can adopt the error vacancy convention. Preserve every independently existing ordinary ancestor obligation. Specify behavior for forwarding an existing ordinary reference. | Before M4 |
| Cleanup order | Define dependency-valid order with deterministic ties and a separate whole-region rule. Specify rejection when no verified order exists. | M1, extended before M6 |
| Finite boundary quotient | Give the ambient/recursive instance fold and its preservation argument. A bounded name set alone is insufficient. | Before M3 exit |
| Coverage transport | Define source-indexed masks, empty elimination, selection, append, and many-to-one folds as checked rules. | Before M5 exit |
| Unsafe result order | Use absorbing unsafe top; ensure status propagation preserves failure independently of exits. | M0/M1 |

For vacancy, do not implement a general rule that deletes an ordinary Full
obligation when a value passes through a weaker callable shape. The documented
fresh marked-borrow examples and the existing-loan cases need separate tests.
Until the contract is explicit, conservative rejection is acceptable for a
development build, but it does not count as completion of a required positive case.

The finite boundary quotient, family folding, and cleanup rules are design work,
not routine serialization tasks. Complete their small executable examples and
preservation arguments before adding the features that depend on them. If a
proposed rule cannot pass those checks, revise the rule rather than bypass it in
the integration example.

## 18. Interface Ownership and Change Discipline

Use narrow library entry points:

```text
compile_sources(sources, target) -> PreparedProgram or Diagnostics
analyze(program, roots, limits) -> AnalysisReport
check(program, complete_report) -> CheckedProgram or Diagnostics
execute(checked_program, input, limits) -> ExecutionOutcome
dump_program(program, mode, output)
dump_analysis(report, output)
```

Tie a report to the immutable prepared program it analyzed. A checked result must
not be paired with different or subsequently modified MIR. Rust borrowing or an
owned bundle can enforce this without a cache invalidation system.

Only `solver` owns context and waiter tables. Only boundary code constructs the
mapping used for return replacement. Only family code performs selection/folding.
Only checked cleanup helpers remove live resource requirements. These ownership
rules make unsafe state mutations reviewable.

The concrete interpreter can expose an explicit validation/test API for executing
typed MIR directly. The normal command path uses only `execute(CheckedProgram)`.
Keep unsafe-program fixtures on that explicit test path.

When adding an operation:

1. Specify its concrete outcomes and resource transitions.
2. Specify its abstract preconditions and post-state.
3. Reserve any needed static roles before solver iteration.
4. Implement concrete checks.
5. Implement the abstract transfer separately.
6. Add local simulation and monotonicity tests.
7. Add source lowering only if the operation requires syntax support.
8. Add a conformance entry and an integration fixture.

Do not merge an operation whose only validation is a changed snapshot.

## 19. Risks and Review Priorities

| Risk | Observable defect | Required control |
| --- | --- | --- |
| Boundary state omitted | A callee moves storage borrowed by an unmentioned caller value | Closed boundary import, explicit frame rule, incoming-loan regressions |
| Stale caller state joined back | Valid cleanup appears ineffective, or old permissions reappear | Component replacement with complete cross-boundary transport |
| Origin confused with instance | Two loans or matrices from one site are treated as one | Runtime unique IDs, family-role interpretation, same-site tests |
| Weak update implemented as strong | Updating one member erases another member's restrictions | Exact-occurrence query, materialization, checked fold |
| Lost coverage or invented coverage | Routing fails recombination, or missing permissions reappear | Fixed-mask rewrite rules plus instance association and affine checks |
| Snapshot-style tag refinement | Matching an old Result restores a receiver's obsolete state | Whole-environment partitions and mutation tests |
| Cleanup assumed from declaration order | A lender is destroyed before a surviving dependent | State-aware dependency cleanup and whole-region validation |
| Empty return table treated as success | Invalid prefixes before recursion escape checking | Status notifications independent of exit discovery |
| Schema specialization grows | Analysis creates unbounded shapes before fixed-point iteration | Regularity checks with explicit diagnostics |
| Partition/context explosion | Small source requires excessive memory | Sparse tables, measured counts, explicit incomplete-analysis outcome |
| Shared checker/runtime rule bug | Both engines accept the same invalid operation | Independent resource implementations and deliberately invalid runtime fixtures |
| Numeric host behavior leaks | Saturating conversion or overflow differs by build mode | Isolated numeric rules and boundary tests in debug and release |

Measure before optimizing. Initial measurements should report prepared schema
sizes, contexts per body, peak partitions per point, fact counts, waiter counts,
and worklist processing counts. Bitsets or cached derived queries can replace a
measured bottleneck after semantic equivalence tests exist. Context subsumption
and a different partition policy require a separate design review.

## 20. Completion Checklist

- One package contains the complete source-to-check-to-run path.
- The compiler uses no AST capability analysis or separately compiled effect IR.
- Typed MIR contains no unresolved requests.
- Source order, early exits, cleanup, and abort behavior match the specification.
- Prepared vocabularies remain fixed through loops and recursion.
- All call returns use matched waiter mappings.
- Ordinary and explicit vacant contracts survive generic and callable boundaries.
- Family selection, folding, separation, and coverage pass local contract checks.
- Generator movement and destruction use the active frame state and live loans.
- Concrete execution distinguishes all runtime instances and validates authority.
- The matrix example passes cell, output, callback, and representation assertions.
- Required negative cases fail for the intended reason.
- Analysis and execution limits cannot masquerade as successful completion.
- Dumps and diagnostics are deterministic.
- Dependency versions and the toolchain are pinned when implementation starts.
- Remaining formal proof obligations are documented as such.
