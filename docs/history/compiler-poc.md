# PoC Compiler Implementation Decisions

This document records implementation choices for the sequential PoC defined in
[the syntax specification](../syntax.md). The capability rules come from
[the semantic design](../semantics.md). Choose the smallest implementation that
preserves those rules and can test their observable effects.

## 1. Execution Target and Structure

| Area | Decision |
| --- | --- |
| Implementation | Rust and Cargo, in one package. |
| Frontend | Handwritten lexer, recursive-descent parser, and Pratt expression parser. |
| Program representation | Lower the AST directly to a control-flow MIR with type variables. Resolve types on that MIR. |
| Capability checking | One interprocedural worklist with matched calls and returns and tabulated entry/exit states. |
| Function effects | Keep effects in solver tables. No separate summary IR, summary language, or summary compilation pass. |
| Execution | Interpret checked MIR with an explicit concrete storage and resource model. |
| Native backend | Deferred. No native code generation or additional bytecode format in this PoC. |

Provide `check`, `run`, and MIR/analysis dump modes. Normal `run` requires a
successful check. Tests can invoke the concrete interpreter directly to validate
its detection of invalid resource operations.

## 2. Lower to MIR Early

The frontend pipeline is:

```text
source -> tokens -> AST -> MIR with type variables -> typed MIR
```

Collect declaration headers before lowering bodies so declaration order does not
matter. Resolve local names, binding mutability, and captures during lowering.
Emit type constraints while constructing MIR. Solve constraints and resolve
type-dependent operations on MIR. There is no separate HIR.

Use the AST for parsing and lowering only. Do not run type inference, capability
propagation, escape analysis, or repeated desugaring passes over the AST. Retain
source spans and the declaration metadata needed for diagnostics, then release
the body ASTs.

| Source construct | MIR form |
| --- | --- |
| Block result, `if`, and `match` | Basic blocks, explicit result destinations, tests, and projections. |
| `&&` and `||` | Conditional edges that preserve short-circuit evaluation. |
| `while` and `for` | Loop blocks, explicit state, and the required range or iteration operations. |
| `?` | Result-tag branch, payload extraction, and an ordinary return with cleanup. |
| Closure | Environment construction and a separate body with an environment parameter. |
| `yield` | Explicit suspension and continuation points in a generated frame. |
| `break`, `continue`, and scope exit | Explicit control-flow edges with required cleanup. |
| `as` | A numeric conversion operation with the language's conversion rules. |

When lowering needs an unresolved type, retain a small unresolved MIR operation
or projection. For example, iteration kind, field selection, and implicit copying
can be resolved after type constraints are solved. Do not embed a source AST
subtree in MIR. Finalize all such operations before capability checking or
execution. Check match coverage and pattern validity from the lowered case data.

Preserve source evaluation order and evaluate each operand the specified number
of times. Assignment must finish evaluating its incoming value before cleanup and
replacement of the destination. Type inference must also preserve source rules
such as the independence of an `as` operand's type from its target type.

## 3. MIR and Storage Roles

Use basic blocks, explicit local storage, and temporary values. MIR is not SSA.
Each block has a sequence of operations and one terminator. Every operation has
a source span or a link to the source construct that created it.

Value operations include constants, arithmetic, conversion, construction, copy,
move, borrow, store, and drop. Terminators include jumps, Boolean or tag branches,
calls, returns, suspension, and abort. A call names its return destination and
continuation. Generic prelude operations use explicit resource contracts.

A place contains a local ID and projections such as field, variant payload,
dereference, or index. Keep these identities separate:

| Identity | Meaning |
| --- | --- |
| Local or temporary ID | A storage position in a function or frame. |
| Schema slot ID | A fixed abstract role supplied by the type and analysis schema. |
| Static origin ID | A source or MIR site for allocation, borrowing, or selection. |
| Concrete instance ID | One runtime allocation, loan, member, or frame instance. |

Define frame slots and suspension states before capability checking. Analyze
references to suspended locals as references to frame storage. Keep cleanup
explicit, with state-aware handling of initialized components and valid dependency
order. Abort has no source-language cleanup edge.

Separation, coverage, joins, and family folding are analysis facts or operations.
They need no runtime instruction merely because the semantic ledger names them.
Use generic checked primitives for member access and layout validation. Derive
`partition_rows` from its ordinary MIR body, without a function-name special case.

## 4. Interprocedural Tabulation

### 4.1 Solver Boundary

Use tabulation to reuse results for equivalent entries and to match each return
with the calls that requested it. The resulting table entries implement the
function effects described as summaries in the semantic design. No independently
constructed transformer expression, obligation AST, or serialized summary is
required for this PoC.

The classic RHS/IFDS algorithm requires a finite fact domain and flow functions
that distribute over the confluence operator [RHS95]. The current capability
rules require monotonicity; distributivity has not been established for the full
domain. Therefore the initial solver tabulates whole abstract entry states and
uses monotone state transfers. This follows the value-context approach [PK13].
It retains matched calls and returns without claiming the IFDS complexity bound.
Do not split related facts into independent paths to force an IFDS encoding.

### 4.2 State and Tables

Use the finite may/must state from semantic Sections 11.2-11.7. Unreachable is a
distinct state. Join may facts by union and must facts by intersection. Keep
initialization, ownership, and available access separate. Retain the bounded
variant and callable associations required by the language.

Reserve schema roles, selection roles, observation positions, and origins before
iteration. Loop visits and recursive calls do not create new abstract origins.
Normalize call interfaces to formal roles, while preserving actual aliasing,
incoming loans, lender relations, closure state, and relevant caller obligations.
Omit caller facts only when the boundary's frame rule justifies doing so.

The solver needs the following data:

```text
ContextKey = (BodyId, SchemaArguments, CanonicalEntryState, CallableBindings)
NodeState  = (ContextId, ProgramPoint) -> AbstractState
ExitState  = (ContextId, ExitLabel) -> AbstractState
Status     = ContextId -> (Bad, MayAbort)
Waiters    = ContextId -> caller continuations and boundary mappings
Worklist   = changed program points and caller continuations
```

These are solver tables, not a second program representation. Context keys are
immutable. Updating an exit or status does not create a new context version.
Allocate only entries reached by analysis; do not enumerate the full state space.

### 4.3 Propagation

1. Seed the requested program or test roots with their entry states.
2. Process MIR operations in order and join results into successor states.
3. At a call, construct the normalized callee entry and register the matching
   caller continuation. Reuse its context or schedule a new entry.
4. Apply available callee exits through the saved boundary mapping. Preserve
   unaffected caller state and replace affected components with callee results.
   Do not join a stale pre-call value back into a component the callee changed.
5. When an exit or status grows, reschedule its registered callers.
6. Continue until the worklist is empty, then report the requested roots' results.

Recursion and mutual recursion use this same worklist. An entry with no discovered
return has unreachable exits; it does not imply a successful call. Propagate
`Bad` and `MayAbort` even when no return exists. An invalid operation before an
abort or infinite recursion must remain a failure.

Check ordinary exclusive-reference Full obligations on every returning variant
after required cleanup. Apply the declared `vacant` exception only to the permitted
error returns. The early return introduced by `?` uses these same checks.

Type-check every body. Instantiate capability contexts on demand for calls from
the requested roots. Generic forwarding must preserve the payload's structured
state. Admit only the finite regular schemas and specialization patterns required
by the semantic design. Cross-library effect export is outside this PoC.

Use monotone updates over the finite state space. A resource limit reports an
analysis failure; it cannot accept an unfinished result. Context subsumption,
fact-wise IFDS encodings, and specialized scheduling are later optimizations.

## 5. Concrete Execution and Validation

Interpret the same typed MIR using concrete storage, initialization, permissions,
loans, and source-domain identities. Give repeated runtime instances distinct IDs
even when they share a static origin. References identify simulated storage and
positions, rather than borrowing host Rust objects. Model inline relocation and
indirect allocations separately.

The interpreter and checker share type and MIR definitions. Implement concrete
execution and abstract transfer separately so agreement can expose transfer bugs.
For small executions, project concrete observations into the abstract vocabulary
and check that the states computed at corresponding MIR points cover them.

A resource violation in a statically accepted execution is a compiler defect.
Defined bounds failures, `Result::Err`, and abort remain language outcomes.
Represent source abort as a terminal interpreter outcome without source cleanup.
Implement numeric semantics explicitly, including checked integer operations and
the specified `as` behavior; host operators are not the specification.

Matrix tests must check actual source-cell writes, permission transfer, layout
validation, compact-table release, and recombination. Generator tests must execute
suspension, resumption, relocation checks, and cleanup with the active frame state.

## 6. Technology Stack

Use a pinned stable Rust toolchain and commit `Cargo.lock`. Keep one Cargo package
with modules for the frontend, MIR, types, analysis, concrete execution, and
diagnostics. Use enums, structs, owned vectors, and typed integer IDs. Start with
ordered fact sets for reproducible dumps; introduce bitsets only where measured
cost justifies them.

| Dependency | Planned use |
| --- | --- |
| Rust standard library | Core data structures, worklist, CLI, and execution support. |
| `ariadne` | Source diagnostics with related spans. |
| `insta` | MIR, analysis-table, and diagnostic snapshot tests. |
| `proptest` | Generated invariant-preserving states and small-program tests. |

Avoid a generic compiler framework, parser generator, incremental query engine,
SMT solver, or native backend dependency in the initial implementation. Add a
dependency only for a demonstrated requirement of the agreed PoC.

## 7. Delivery and Acceptance

First establish a small MIR test harness with concrete execution and abstract
transfers. Connect source lowering early, then extend the same path to recursive
calls, closures, family loops, matrix routing, and lending generators. Avoid a
large frontend milestone before the resource model can execute any test.

Required checks include:

- Lowering preserves operand order, short-circuiting, capture initialization,
  cleanup, and all early exits.
- Loop and recursive-call contexts converge without an iteration cutoff.
- Two callers reuse an equivalent entry without mixing their return mappings.
- Changed exits and failures reach existing callers, including nonreturning paths.
- Join laws and monotonicity hold for valid generated abstract states.
- Accepted concrete executions remain covered by their abstract states.
- All positive and negative cases in the syntax specification have tests.

Use the [matrix calibration example](../../examples/row_pipeline.md) as a combined
positive case. It specifies source-cell results, standard output, and the prelude
contracts needed to check the program.

Snapshots support review; semantic assertions and execution checks determine
correctness. No separate summary compiler or AST analysis framework is part of
the acceptance criteria.

## References

[RHS95] Thomas Reps, Susan Horwitz, and Mooly Sagiv. *Precise Interprocedural
Dataflow Analysis via Graph Reachability*. POPL 1995. DOI: 10.1145/199448.199462.

[PK13] Rohan Padhye and Uday P. Khedker. *Interprocedural Data Flow Analysis in
Soot using Value Contexts*. SOAP 2013. arXiv:1304.6274.
