# Checking lowered programs

The checker accepts only a [lowered program](../../../representations/lowered-program/lowered_program_ir.omg) and a mutable verdict. Its [type facts](../../../representations/lowered-program/lowered_types.omg) retain type and field IDs, array lengths, contracts, domain masks and Build selections. The checker never needs to reopen a syntax page.
The checker verifies that the frozen declaration and type tables share one ID domain. The checked representation consists of the frozen program and its [verdict](../../../representations/checked-program/checked_program_verdict.omg). Stage 07 borrows both rows directly so the checker never copies the program.


Start at [check_lowered.omg](check_lowered.omg). Follow [call arguments](calls)
or [storage places](storage/places) for a particular operation.
[Verdict publication](publication/verdict_publication) collects the result.
Links marked Mark 3 describe the original checks.

## Internal checker rooms

The root package keeps its public entry points (`check_lowered.omg`, `proof_read_deps.omg`) at the top level and groups its internal checker modules into six rooms alongside the stage's nested subpackages (`calls/`, `control_flow/`, `discharge/`, `effects/`, `obligations/`, `proofs/`, `publication/`, `reports/`, `storage/`, `verdict/`):

- [`engine/`](engine/): per-machine/block/instruction checking dispatch, workspace, instruction shapes, layout queries, block arguments, deadlock graph, and final verdict checks
- [`dataflow/`](dataflow/): CFG construction, dominance/SSA, local-state joins, canonical fact DAG, and inline bitmask sets
- [`bounds/`](bounds/): scalar facts, domain casts, index/field/element bounds, and degree-2 embed equations
- [`borrows/`](borrows/): borrow/loan checks, partial-update field restoration, value storage/transfer, and waiting guarantees
- [`invocations/`](invocations/): call preconditions, guarantees, recursive progress, boundary calls, crash contracts/conditions, entry guards, and parameter indices
- [`results/`](results/): return checks, result-field equations, and result lifetime checks

## From entry to verdict

`check_wave` accepts the next half-open machine range from Stage 05. It
checks declaration contracts once, then resets the dense value rows and
sparse proof facts whenever an instruction slot can be reused. Stage 07
can consume those facts until the next wave. Only `finish_waves` admits
the complete sequence, after checking recursion, waiting guarantees and
the transitive unsafe atom closure. Gaps, repeats and partial sequences
are refused.

For a rejected program, `diagnose_bodies` can still check the other bodies
in the active wave. Earlier waves have passed. If any later machines have
yet to be lowered, the diagnostic reports incomplete counts. A separate
verdict keeps these diagnostics from changing the primary refusal.

A recursive helper may inherit a scalar ranking measure. The checker
records successful parameter comparisons and exact forwarding relations
while the caller still has live values. Each unproved call retains its own
range of comparisons, including an empty range when no comparison is
proved. After computing the strongly connected components, the checker
propagates measures within each component and takes the weakest proof
across every call to the same callee. Stage 07 uses absolute instruction
slots to connect the resulting progress evidence to the correct call
ordinal, even when subsequent waves reuse local slots.

[Machine checks](engine/machine_checks.omg) reuse one [workspace](engine/check_workspace.omg)
across machines. They collect [crash contracts](invocations/crash_contracts.omg), build
the [control-flow graph](dataflow/machine_graph.omg), compute [dominance](dataflow/ssa.omg)
and merge [local states](dataflow/local_states.omg) before checking each [block](engine/check_block.omg).
An unconditional jump to the next block in traversal order can carry the live
table directly when it is the only incoming edge. Branches and joins still use
exit snapshots. The workspace grows to the active machine's instruction span,
local count and block-by-local row count. A smaller machine can reuse that
storage. Only its own IDs and rows are in scope.

The [call graph](invocations/call_progress.omg) grows as bodies record call
sites. Its sparse indices preserve the site IDs and block chains when they
grow. The [proof-read recorder](proof_read_deps.omg) keeps the completed
edges and reserves at most one new edge per callee or instruction in the
active body, whichever count is smaller. Reused callers contribute their
prior edges during the final join. Recursive progress and waiting checks
see the complete graph.

[SSA construction](dataflow/ssa.omg) records the incoming effect of each
checked predecessor in the same edge range as the CFG. A join with an
unchecked predecessor has no usable range. [Projection checks](proofs/bounds/structural/projection_bounds.omg)
follow each required range once and require the observed field to survive
every incoming path. Only earlier completed joins may supply evidence.

[Value origins](proofs/bounds/ordering/value_origins.omg) use the store
instruction recorded on each local during [Stage 05 finalization](../../02_lower/05_prepared-typed-trees-to-lowered-program/README.md).
The checker verifies the target local, type and source before following
a unique store. For programs built or edited without finalization, it
scans the owning machine and rejects ambiguous or malformed definitions.

[Dominance](engine/dominance.omg) stores the three bitsets for each
completed block as ranges in one growable word buffer. The ranges cover
dominating blocks and the positive and negative branch outcomes that
reach the block. The checker borrows the active row from traversal scratch
while checking instructions. This leaves the workspace available for
loan and value updates. An intersection clears retired words before a
later branch can extend the set. The effect walk queues each earlier
join at most once and checks the order of every edge, even on revisits.

For a branch on a nested Boolean block parameter, the checker follows
the incoming jumps and discards only values that contradict the branch.
Each definition has a traversal frame. A completed frame may supply its
leaves again, while a cycle or an incomplete predecessor prevents
narrowing. Immutable locals take the union over every surviving leaf.
The traversal uses one row per machine block and reuses the allocation.

[Loan checks](borrows/borrow_checks.omg) track references derived from both
temporaries and immutable local bindings. Large blocks use a dynamic buffer
sized to the instruction range. An escaping reference, an unknown use or
unavailable scratch keeps the loan live.

[Entry guards](invocations/entry_guards.omg) reserve space for the operands
and proposition of each call fact. When the index grows, the [fact DAG](dataflow/fact_dag.omg)
rebuilds lookups without changing proposition IDs, active marks or the trail
used to rewind a branch. [Embed equations](bounds/embed_equations.omg) grow
with the guarantees established in the machine. Allocation failure refuses
the machine.
[Verdict checks](engine/verdict_checks.omg) apply the final refusal precedence.

[Instruction checking](engine/check_instruction.omg) dispatches to these checks.

- [Instruction shapes](engine/instruction_shapes.omg), [layout queries](engine/layout_queries.omg) and [block arguments](engine/block_arguments.omg)
- [Value transfers](borrows/value_transfer.omg) and [borrows](borrows/borrow_checks.omg)
- [Scalar facts](bounds/scalar_facts.omg), [domains](bounds/domain_checks.omg), [indices](bounds/index_bounds.omg), [fields](bounds/field_bounds.omg) and [elements](bounds/element_bounds.omg)
- [Call preconditions](invocations/call_preconditions.omg), [parameter indices](invocations/parameter_indices.omg), [boundary calls](invocations/boundary_checks.omg), [call guarantees](invocations/call_guarantees.omg) and [results](results/result_checks.omg)

## Layout queries

For `size_of::<T>()` and `align_of::<T>()`, the type pool supplies the
default standalone scalar layout. Stage 06 records the requested byte count
as a singleton range. A layout that still needs a target or placement policy
keeps only its general bound. Alignment is at least one, even for an empty type.

## Test registrations

[Selection checking](engine/instruction_shapes.omg) pairs each registration with its own activation. Stage 05 validates operand names, order and page generation while the page is available. Stage 06 checks the resulting selection, boundary identity, receiver and call arguments against the lowered instructions.

## Recursive calls

[Call progress](invocations/call_progress.omg) checks cycles across all lowered machines,
including nested helpers. The [lowerer](../../02_lower/05_prepared-typed-trees-to-lowered-program/read/proofs/ranking_inputs.omg)
supplies the private ranking parameter. The checker recognizes unchanged
immutable unsigned parameters and proved decrements by positive constants.
For slice lengths it also recognizes checked windows on the ranked input.
For `Nat::BoundedDistance`, a transfer must preserve the endpoint. An exact
increase decreases the distance only when a parameter bound or the checked
cursor interval proves that the cursor starts below the endpoint. Once the
distance reaches zero, another increase cannot establish termination.
An established positive start removes at least one element.
Every cyclic call needs a tail position. Every terminating cycle must include
a strict decrease, and every edge on it must have a proved comparison.
Explicit `terminates?` callers may call other machines that opt out.

After all cycle checks succeed, the [verdict](../../../representations/checked-program/checked_program_verdict.omg)
identifies each compared recursive instruction by caller, callee and component.
Repeated calls share one graph edge but retain distinct instruction slots.
An opt-out supplies no ordinary progress evidence.

## Exact arithmetic

[Guard facts](proofs/bounds/arithmetic/guard_facts.omg) collect the comparisons implied by a dominating edge in right-first order. A true conjunction or false disjunction establishes each operand. Instruction checks consume those rows without walking the expression again. A proof covering all alternatives requires a complete traversal, including on search exhaustion.

[Instruction checking](engine/check_instruction.omg) records each missing [exact arithmetic proof](../../../representations/lowered-program/lowered_program_ir.omg) as an operation safety obligation. The [verdict](verdict/verdict_checks/verdict.omg) counts these obligations before admission. The first unproved instruction identifies the diagnostic site unless a structural refusal already explains the failure. This applies even when compilation stops at checking. [Canonical publication](../07_checked-program-to-psi/production/publication/values/scalar_operations.omg) also verifies the proof against its instruction slot before selecting a scalar operation.

The [checked value table](../../../representations/checked-program/checked_program_verdict.omg) records one closed interval for each known single-word integer range. The endpoints fit both i64 and u64. Widening, immutable reads and control-flow joins preserve the mathematical values. [Integer bounds](proofs/bounds/arithmetic/integer_bounds.omg) computes sums, differences and products with the [arithmetic prover](proofs/arithmetic/bounds_and_images.omg) before testing the result against the destination carrier. A strict order can prove a positive difference while leaving the upper bound too large for a signed result.

## Index bounds

Two reads of the same field can differ after a write. Index and call proofs
use [projection history](proofs/bounds/structural/projection_bounds.omg) to
check intervening effects before reusing the earlier value.

For each proved index read, write or window, the [checker](bounds/index_bounds.omg) records the minimum source length at that instruction in [the verdict](../../../representations/checked-program/checked_program_verdict.omg). On the true arm of `bytes.length > 3`, a read of `bytes[3]` carries a lower bound of four. The weaker guard `bytes.length >= 3` permits `bytes[3..]` and records a source bound of three, even when the suffix itself is empty. A later read of the same local can have a different bound. Zero means no positive bound. [Publication](../07_checked-program-to-psi/README.md#index-bounds) can use the bound without repeating control-flow analysis.

A minimum of one says little about `value % bytes.length` when the slice has thousands of elements. When [the index check](bounds/index_bounds.omg) uses exact remainder or subtraction against the same live length, it also records the collection and selector IDs in `guarded_index`. The same column carries a comparison proved on a dominating edge. Each entry belongs to one read.

For a window, `window_origin` records the collection and start after the checker proves both bounds. The `window_end` column records the exclusive endpoint. A zero start means the beginning of the collection and a zero end means its length. A zero collection carries no proof.

## Payload observations

A dominating case test authorizes a scalar payload copy from the same mutable parameter while its [effect history](proofs/bounds/structural/projection_bounds.omg) remains unchanged. The copy keeps the scalar value. A subsequent call or write invalidates the earlier test for a fresh projection.

## Fixed array returns

[Return checking (Mark 3)](../../../../../../../__recycling/mark3/source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/check_arith.omg) compares the declared array result with the shape of the [lowered value](../../02_lower/05_prepared-typed-trees-to-lowered-program/README.md#fixed-array-values). When both shapes are resolved, their element types and counts must agree. For example, forwarding a call that returns `[u8; 2]` as `[u16; 1]` fails type equality even though both occupy two bytes.

## Quotient and remainder

[Arithmetic checking](engine/check_instruction.omg) requires a nonzero divisor even for wrapping and saturating operations. A dominating comparison can exclude zero inside a signed interval. Exact signed division and remainder also exclude the minimum value paired with −1. A trapping operation needs a covering trap route when either precondition is unproved.

[Integer bounds](proofs/bounds/arithmetic/integer_bounds.omg) splits the dividend at zero and computes each image on magnitudes. The least dividend and greatest divisor give the smallest quotient. The opposite endpoints give the largest quotient. If those quotients agree, the same pairs bound the remainder. Otherwise the remainder magnitude can be zero and is bounded by both the dividend magnitude and the divisor magnitude minus one. The quotient takes the combined sign and the remainder follows the dividend.

## Projected call invalidation

[Call checking (Mark 3)](../../../../../../../__recycling/mark3/source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/check_calls.omg) can use a [lowered write footprint](../../02_lower/05_prepared-typed-trees-to-lowered-program/README.md) for a matching whole reborrow of the original parameter. The borrow and parent must have exact, unaliased roots. The checker retains only the scalar slots that lowering proved disjoint from all possible writes. Other fields lose their facts.

Unclassified calls and projections keep whole-root invalidation. The ordinary loan, case, invariant and parameter-write checks still apply.

## Unsigned result promises

[Return checking](results/result_checks.omg) requires the returned value's entire known interval to fit inside the [declared result interval](../../02_lower/05_prepared-typed-trees-to-lowered-program/README.md#unsigned-result-promises) at every reachable normal exit. An unknown interval or an outstanding guarantee fails the proof. On normal continuation from a call the declared interval belongs to the call value. The module verdict also requires the selected callee to pass its own exit checks.

## Scalar entry conditions

[Entry checks](invocations/entry_guards.omg) compare a call's arguments with the
[lowered condition](../../02_lower/05_prepared-typed-trees-to-lowered-program/README.md#scalar-entry-conditions).
A true conjunction establishes each comparison. For a wrapping product
plus an addend the check preserves operand order, carrier and policy.
A field read and a slice length must still describe the guarded storage.
The callee can use that ordering for unsigned subtraction.

A disjunction admits a call when one bound holds or when both arguments
project the matching invariant of one immutable record. Inside the callee,
excluding one arm establishes the other. [Constructor checks](borrows/field_restoration.omg)
also establish case-specific equalities before a matching payload can
supply equality evidence.

## Guarded subtraction

The [dominance pass](dataflow/ssa.omg) intersects the comparison edges taken on all incoming paths. [Branch bounds](proofs/bounds/arithmetic/branch_bounds.omg) uses those edges to order two immutable integer locals even when their intervals overlap. A guard such as `x > y` gives `x - y` a lower bound of one. After the two arms rejoin, neither edge supplies a fact.

## Integer policy checks

Use `runtime_types_compatible` when a declared type meets an SSA value. A qualified integer accepts its exact carrier or the identical qualification. Call arguments also retain the shared reference lending rule.
