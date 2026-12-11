# Logical work and response bounds

[Psi product](../terminal-psi/product.md) |
[Spatial resources](storage.md) | [Observation semantics](../terminal-psi/observations.md)

## Work is an accounting domain

A versioned schedule assigns a deterministic logical cost to every closed
Terminal operation and terminator. Work is not native instructions, cycles,
energy, or elapsed time, and schedule identity is independent of program
semantics. Extending the vocabulary requires an explicit cost classification;
changing the schedule never alters program meaning. Schedule 1 charges one unit
per executed Psi operation or taken control-flow edge.

A granted limit is a `work_budget`; consumed and available amounts are
`work_used` and `work_remaining`. `WorkSchedule` and `WorkScheduleIdentity`
name versioned charges, `WorkMeter` enforces the budget, `WorkUsage` and
per-site attribution record consumption, and `WorkSettlement` preserves logical
charges across lowering. A proved maximum is a work bound, separate from a
granted budget.

Local, invocation, and session budgets keep separate scopes: replenishing a
local budget cannot raise an enclosing invocation or session budget. Exhaustion
diagnostics report work used, work remaining, the unpaid next charge, and
schedule identity; remaining units need not be zero when a charge fails. A
work-budget pause means resumable evaluation only—never a source suspension or
program result.

An evaluator or bounded compiler/bootstrap service may supply a budget,
charging before each semantic site and reporting deterministic total,
per-operation, and per-edge usage. Evaluated code cannot inspect remaining
budget, branch on budget policy, or catch exhaustion as a machine result;
exhaustion is an incomplete consumer outcome outside program semantics.

Native code contains no implicit work counter, budget, sponsor route,
dispatcher, charge/transfer/resume stub, or budget-induced suspension.
Suspension facts come only from real runtime operations. Having or lacking a
static bound leaves native control flow unchanged. An authored bounded
algorithm is a separate contract from this invisible service budget.

Build usage is deterministic for the concrete invocation, target description,
evaluator/Psi semantics, and schedule—never host load or wall-clock time. Long
terminating builds stay valid. Progress reporting, warnings, cache accounting,
and optional root-selected ceilings consume the meter without making its policy
language semantics.

## Proof discovery and evidence checking

[Index compatibility](../proofs/contracts.md#proved-index-compatibility)
separates proof discovery from semantic identity and local proof-step checking.
Root [Build proof-work policy](../build/configuration.md#proof-work-policy)
sets the automatic expansion allowance (default 64 resulting terms per product
expansion), which is a search-strategy ceiling—not a canonical normalization
limit or the Terminal work schedule.

Sponsor proof discovery as compiler work, keeping its exact scope, effective
policy, algorithm/accounting version, usage, and outcome. Proof-engine work
never silently spends runtime work units: charge a named versioned compiler
account with its own resource bounds and receipts before admitting work.
Raising the expansion allowance never waives another work or storage limit.
Missing proof or exhausted resources never establish a negative proposition.

A proved compatibility judgment survives exact generic substitution. A
host-authorized consumer of the trusted producer's exact artifact reuses it
without redoing discovery, and a smaller receiving budget cannot invalidate
reuse. Neither a work receipt nor a success flag establishes producer trust.
Local cached work follows
[usage-record accounting](../language/evaluation.md#result-caching-and-published-evidence).

## Loading and interpreter checks

External loading and preparation run under a host-granted aggregate work
budget, separate from source proof-discovery limits and executed-program work.
Charge parsing, canonicalization, structural validation, and execution
preparation—including descriptor and entailment analysis—before doing the work.
Per-query limits help without replacing the aggregate budget. Report exhaustion
as a resource refusal, distinct from malformed input, unsupported semantics, or
a false predicate.

Interpreter dispatch enforces concrete safety and closed actual-value checks
within accounted work limits. Static declaration analysis belongs to
preparation; repeated execution does no proof search and scans no whole
declaration tables, while traversing runtime data pays its normal work. The
operation schedule alone cannot bound all implementation or host-service cost
because one unit may process an entire byte carrier. A host derives
conservative bulk-data-work bounds by combining the execution budget with
validated data bounds: artifact carrier capacities (such as a `BoundedOwned`
result's capacity) and admitted input extents (such as borrowed views across
the host boundary). Preparation or invocation admission may reject extents
exceeding host policy. Elapsed time and total storage keep separate accounting.

Installed adapters enforce host-work quotas and outstanding-resource limits; a
guest work meter cannot preempt a synchronous host call or reclaim storage a
provider still holds. See [embedding](../build/embedding.md#loading-and-preparation).

## Composition and charged work

Maximum logical work is the highest total charge along any admitted path:

| Composition | Logical work |
| --- | --- |
| Sequential operations or calls | Sum of their charges. |
| Mutually exclusive paths | Maximum, not sum. |
| Call ending in a crash | Reached callee outcome only; no unreachable caller tail. |
| Caller segment continuing after a call | Callee normal-return bound plus the reached caller continuation. |

Work is consumed, never reclaimed—unlike simultaneous stack usage, where
sequential call frames compose by maximum once the first frame returns.

Executable cleanup counts toward its edge's work: sum actions on one edge and
take the maximum across mutually exclusive paths. Because loops run backedge
cleanup every iteration, bounded-cycle proof evidence records count it inside repeated
work rather than once across edges. An iteration bound with entry,
per-iteration, and exit ceilings composes as
`entry + bound * maximum_iteration_work + exit`; ranking without a quantitative
iteration bound does not establish this ceiling. Cleanup stack demand uses
ordinary peak composition, and cleanup effects and guarantees stay part of the
enclosing machine contract.

Every retained executable operation is charged: each arithmetic operation,
cast, widen, shift, call, and value leaf. `ReturnUnit` charges one
normal-return edge and invents no value-producing operation. Verifier work adds
no executable work: equations, interval/preimage/hull calculations, correlation
and cancellation proofs, carrier intersections, and checked substitution are
proof work, not hidden program operations. Proving a retained operation
redundant never removes its charge. Optimizations must preserve the
logical-accounting contract of the analyzed semantic subject; physical
shortcuts cannot silently substitute a new accounting subject.

## Restricted proof evidence records

A maximum-logical-work proof evidence states that entry `entry`, under preconditions
`preconditions`, uses at most `bound` units under schedule `schedule`. It binds exact Terminal
identity, entry, relevant preconditions, schedule, and scalar ceiling; segment
proof evidence records also bind start and endpoint. Private maximizing-path evidence may
aid diagnosis, but has no semantic identity and never seeds target WCET
analysis.

The restricted fragment requires bounded iteration and call multiplicity, an
acyclic or explicitly measured call structure, and finite contracts on every
reached blocking or foreign-completion edge. Static premises may discharge at
installation; invocation-dependent premises stay ordinary call obligations.
Unsupported or unrepresentable numeric ceilings reject the proof evidence request.
Well-founded descent alone is not a quantitative work bound.

Derivation reconstructs outcome-sensitive paths and the complete reachable
segment partition. Whole-entry, segment-local, and analysis-only safe-point
evidence have separate roles: a segment or catalog cannot be smuggled into
whole-root composition, including beneath an opaque-provider or entry summary.
Safe-point catalogs seal only after whole-roster replay; borrowed rows never
authorize execution or composition alone.

Installed correspondence binds the Terminal subject, architecture, frozen
bytes/code context, function offset, entry stub, artifact, and selected entry,
preventing reuse by another occurrence or entry. Keep the complete canonical
provider summary graph and all admitted opaque-provider receipts under the same
schedule. Compact fingerprints are report/cache coordinates; replay compares
retained demand and evidence directly. Recomputable Psi theorems never
fabricate provider receipts.

A bound attached to installed code is report evidence only—granting no
execution, root, publication, bulk-charge, or runtime-meter authority. Proving
native bytes refine Terminal is a separate subject and trust closure.

## Cycles and unavailable bounds

Each cyclic component is one verifier-derived semantic subject. Absence-of-bound
reports name its exact `CycleComponentId` and a direct cause—unranked,
unbounded rank, or the exact edge whose wait or foreign contract blocks
closure—never whichever block traversal revisited first. A separately admitted
unranked cycle can be legal without a finite-work guarantee.

Selected-point reports distinguish:

- `Bounded(bound, evidence)`: the restricted checker proved the bound.
- `Unknown(reason)`: the checker could not prove the requested bound.
- `NoFiniteGuarantee(subject, cause)`: an exact reachable edge or component
  publishes no finite bound.

None of these verdicts creates an execution outcome or runtime meter. A
fixed-work request still rejects when no numeric proof evidence can be built.

## Response and physical time

Logical computation and waiting are separate. A lock or I/O wait may have
bounded local computation yet no finite response guarantee. Hard-control
profiles requiring bounded response reject unknown and no-finite-guarantee root
results. Force-terminating a blocked holder proves no response bound.

Clocks and counters measure one observed run. Converting logical or target-work
bounds to elapsed time needs a separate derived or admitted worst-case timing
model. Logical work and target WCET optimize different cost functions and may
have different maximizing paths, so target analysis must re-search paths and
account for helper calls, expansions, and lowering-introduced structure. It may
reuse enabling facts from Psi evidence, never a presumed maximizing path.

Strict real-time profiles need analyzable evidence for every dependency:
Terminal semantics, a verifiable native WCET proof evidence, or an admitted
target-specific summary where policy allows it. Terminal is the preferred
distribution form, not the only mathematical evidence source. Logical-work
ceilings are not API/ABI identity unless an API promises a deadline or fixed
ceiling.
