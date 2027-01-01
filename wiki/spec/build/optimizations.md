# Optimization selection and validation

Optimization transforms a realization while keeping its semantic contract. This
page defines selection, transformation admission, and reporting; it does not
imply support for every rule, phase, or program shape.
[Psi](../terminal-psi/product.md) owns the portable boundary.

Optimizations may rely on producer-established facts only for trusted inputs
under [Psi admission](../terminal-psi/product.md#publication-and-separate-consumption).
Neither a proof evidence record nor canonical encoding grants that trust. Interpreter
containment never authorizes optimizing untrusted guest claims into omitted
checks or lowering them to native code.

## Secret-dependent operations

The [data-oblivious execution contract](../language/secret_data.md#execution-guarantee)
binds every optimization configuration, including disabled passes. Lower
secret comparison and selection as value operations. Never rely on optional
if-conversion to remove secret control flow. Check the selected operations
against target-owned data-independent timing rules for the affected operands.
Preserve these obligations through legalization, allocation and final emission.
Ordinary admission must reject an unsupported realization even without
[independent validators](command_line.md#independent-stage-validators).

## Timing state verification

Track [timing protection](../language/secret_data.md#processor-timing-state)
through the final instruction sequence and all control edges, including
prologues, epilogues, generated copies, spill code, call bridges and resume
paths. Check each instruction's sensitive operands, feature availability,
active state and required synchronization. Verify matching restoration on
every relevant exit. A check over selected instructions alone is insufficient
if later lowering, rewriting, layout or linking can change those facts.
Recheck affected operations or verify preservation through each later
transformation before publishing the artifact.

The compiler may share an interval across inlined or separately called
machines when it proves coverage at every entry, preservation throughout,
and restoration on exit. Respect explicit state observations and
[verbatim bodies](../language/assembly.md#verbatim-assembly). Neither
disabling optimization nor omitting optional validators relaxes these checks.

## Exact selection

`BuildPlan.optimizations` starts with the owner-approved set of proven-sound,
target-independent optimization passes enabled by default (see the
[exact-rule inventory](../../../source-rust/subsystems/compiler/foundation/optimization-selections/rules.md)).
Builds adjust that canonical, duplicate-free set by exact canonical name:

- `Optimizations::disable(@mutable builder.optimizations, Optimization::...)`
  turns off an individual pass (idempotent when already disabled).
- `Optimizations::disable_all(@mutable builder.optimizations)` turns off every
  optimization pass (for debug profiles or bisecting), after which individual
  passes may still be re-enabled with `Optimizations::enable(...)`.
- `Optimizations::enable(@mutable builder.optimizations, Optimization::...)`
  enables or re-enables an exact pass (idempotent when already enabled).

The root Build owns optimization selection. It can expose a project-specific
choice through [profiles or Build arguments](command_line.md#build-profiles).
The compiler CLI accepts no optimization switches. Human reports are requested
separately via `Optimizations::emit_report(...)`. Diagnostics and manifests name
exact rules. There are no implicit target, environment, or optimization-level
overrides.

Every optimization belongs to exactly one phase, and the compiler splits the
complete selection into closed phase-local sets with Psi always first. Which
native phases exist is a compiler decision documented in the native compiler,
not language semantics. Each stage reads only its projection; downstream
coordinators never rescan the global selection to build another schedule.
Projections keep the complete build-selection identity so evidence from
different builds cannot silently mix. Psi pass IDs never import target-specific
Omega optimization names.

Each stage keeps one ordered catalog binding source name, rule and validator
IDs, policy, required analyses, invalidations, work budgets, and applicability.
Target independence is explicit. Target-specific rules check applicability
before dispatch—reporting rule, required architecture, and actual architecture
on failure—and independent validation checks applicability again. Custody
coordinators use the selected catalog entry rather than a duplicate lookup
table.

Unknown names, unsupported targets, and unsupported compositions reject instead
of dropping rules or guessing compatibility. Catalog presence never promises
universal program-shape or publication support. Mandatory normalization,
legalization, allocation, and realization run regardless of optional rewrites.

## Phase and product boundaries

An optimization normally consumes and produces the same representation; a new
representation requires a different semantic vocabulary, invariant set, or
product boundary—not just optimization history.

Each phase takes its input and exact phase selection, runs selected rules in
canonical order within explicit bounds, and returns one typed stage result with
execution evidence. Candidate ordering is deterministic, and fixed-point passes
set explicit convergence and iteration budgets.

Every applied optimization and output representation keeps an independent
validator (for emitted executables, see
[native backend regression tests](machine_state_evidence.md#final-artifact-validation-placement)).
The default compile path does not re-validate what it just produced; test suites
run these validators independently. Explicit
[validator selection](command_line.md#independent-stage-validators) runs
requested applicable validators during compilation and reports actual coverage
without changing optimization selection or required admission checks.

An empty selection executes the phase as the identity: output equals input with
no pass manifests or transformation records, and validators accept it as the
identity. For Psi, that identity is literal—no passes run, the lowered-form
check does not rerun, and the default path stays unchanged
([optimization ordering](../terminal-psi/product.md#optimization-ordering)).
Empty selection is not a separate compiler or publication route. Disabling every
selected rule yields the same acceptance, diagnostics, and output as an empty
selection.

Any root selection that changes the published product keeps its own explicit
identity rather than one inferred from remaining declarations. Shared frontend
work precedes target fan-out under
[target selection](configuration.md).

Terminal publication follows the Psi phase and seals the checked module as
immutable Terminal Psi
([optimization ordering](../terminal-psi/product.md#optimization-ordering)):
structural elaboration, lowered-form check of the unoptimized program, selected
Psi passes in canonical order, the same check on the optimized program, then
publication. The first check decides source validity—no pass can make an invalid
program valid. The published module carries the verdict and evidence of the
check that judged it; passes never transport that evidence. Empty selection
publishes the unoptimized check's module unchanged.

Publication records the exact Psi selection plus input and output semantic IDs
in the
[optimization execution](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#optimization-execution)
record. Decoding checks the recorded output ID against published semantics.
Those IDs are not the lowered-form verdict; proof IDs stay internal validation
provenance. Empty execution may claim only equal input and output IDs. Receiving
interpreters and native lowerers never rerun Psi passes or the lowered-form
check.

Every Psi pass consumes and produces well-formed lowered Psi in the same
representation. The checker knows nothing about which passes ran and has no
pass- or combination-specific branches or adapters. If the second check rejects
a pass's output, that is a compiler bug, not a source error. The check does not
prove behavior preservation; per-pass validators and Psi-versus-native agreement
verify behavior preservation in tests, not on the default compile path.

A producer unable to run a selected pass rejects before publication. The
execution record lists every selected pass even when its input had no eligible
rewrite.

A target-constrained build companion may carry pending post-Terminal selections
excluding earlier phases and bound to the full build selection. That companion
is a proposal the receiver may reject, never authority to transform code. Raw
portable products leave downstream realization choices to the receiver.

## Observations and resources

A [home-layout transformation](../layouts/plans.md#home-layout-realization) may
alter physical storage—such as compact case encodings without a separate tag—
while keeping its semantic contract. Layout commitments, queries, recasts,
aliasing observations, and ABI contracts all constrain the change. Every
consumer must agree on the chosen realization: later passes cannot invalidate an
admitted cast, alter a fixed layout observation, or add source mutation limits
to make an encoding fit.

Every transformation preserves all observations admitted by the program and its
boundary contracts:

- returned values, state transitions, and observable trap kinds and order;
- service/effect, atomic, volatile, placed-memory, and cleanup ordering;
- ABI-visible calls, arguments, results, clobbers, exit/unwind behavior, and
  externally visible storage;
- ownership, borrow, alias, and address-stability rules; and
- provenance and debug roots required by the reporting contract.

[Effects](../language/effects.md), [observations](../terminal-psi/observations.md),
[calls and outcomes](../terminal-psi/calls_and_outcomes.md), and
[ownership](../terminal-psi/ownership.md) define these semantics. Neither an
unused result nor empty reach proves purity—purity is a closed classification
derived from operation semantics. Calls, traps, services, atomics, volatile or
policy-governed accesses, cleanup, and transitions act as barriers unless an
exact rule proves the rewrite preserves their contracts.

Operation identity includes width, signedness, domain/provider, and arithmetic
policy. Exact ops keep their discharged proof/check obligations; wrapping,
saturating, and trapping policies are never interchangeable. Shift-count rules
and fused vs. unfused floating-point ops stay distinct. NaNs, payloads, signed
zero, infinities, and rounding follow the named op. There is no ambient
fast-math switch; any lossy family needs a separately accepted source semantic
contract naming observable differences, exact rule ID, and tests.

Instruction count, code size, register pressure, compile work, and wall time are
costs, not [logical work](../resources/logical_work.md). The Terminal work
schedule is external deterministic accounting: exhaustion is an incomplete
consumer outcome, not a source result, and native runs have no implicit work
meter. Fixed-work certificates bind immutable Terminal subjects. Relocating an
op preserves its work settlement and provenance at the new site; mutable IR
cannot invent loop charges. Evaluating optimized IR requires an explicit
accounting contract before activation.

Final spill-inclusive frame demand binds the exact optimized, allocated, and
realized artifact; equal Terminal semantics never justify reusing physical
demand evidence. [Stack provisioning](../resources/storage.md) must establish
backing before execution—a size comparison alone does not. Physical access
checks and target setup stay mandatory. Private spills may change native
resource demand, never the source `crashes` ceiling. Complete final artifacts
must still satisfy [machine-state realization](machine_state_evidence.md).

## Evidence and control flow

Accepted proofs and ownership/borrow facts may justify check removal, arithmetic
identities, non-aliasing, field/variant irrelevance, cleanup or transition
reachability, and terminating or bounded loop rewrites. Candidates and receipts
record the exact fact IDs they consume, and evidence stays live until its last
dependent transform or diagnostic reader finishes.

Qualification rosters keep exact canonical paths, carriers, and lineage across
rewrites and lowering; root shape or carrier equality cannot mint a field
qualification. Calls and returns keep their exact contracts. At control-flow
joins, outputs keep only qualifications carried along every incoming path with
valid lineage. CSE/GVN separate unequal rosters unless a named rule builds their
common intersection and revalidates every use. Inventing a qualification is
unsound; dropping one may cause rejection, and fail-closed narrowing alone does
not prove an exact-preserving Terminal rewrite. See
[structural access](../terminal-psi/structural_access.md) and
[authority](../resources/authority.md).

Analyses use explicit entry, exit, exceptional, cleanup, and transition edges.
Suspension is an interprocedural state of the exact call, never a synthesized
local successor. Cycles retain verifier-derived topology, loop-carried args,
ownership fixed points, and distinct ranked, bounded, or unranked progress
evidence under [control flow](../terminal-psi/control_flow.md). Analysis
receipts authorize neither execution, rewrites, work certificates, nor
publication. Rewrites must preserve or independently reconstruct cycle and
ranking evidence required downstream.

## Atomic candidates and independent validation

Analyses are immutable products keyed by validated input revision and declared
dependencies. Rules declare what they read and invalidate; after a commit, every
affected product is either proved preserved or recomputed—stale cached values
are never reused.

Each candidate binds source and selection IDs, exact rule/candidate/region,
required analyses and typed facts, an immutable patch or plan, any predicted
cost, provenance/work mapping, and consumed work—without mutating its input.
Independent validation rechecks preconditions, applies the plan to a fresh copy,
validates the result, and issues an identity-bound receipt; only then may the
manager commit. No matcher or producer may validate itself.

Validation reconstructs representation invariants, exact rule preconditions,
stage accounting/invalidation/provenance, and source-to-lowered contracts at
owning boundaries. Differential tests compare reference and transformed runs
where an oracle exists, but test agreement defines neither semantic equivalence
nor publication authority.

Surviving and synthesized values, instructions, blocks, edges, and bytes keep
roots linking source constructs, preserved ops, applied rules, and justifying
facts for diagnostics and reports. Publication still requires the complete
validation chain binding child IDs and rejecting detached, reordered, truncated,
trailing, stale, or cross-source evidence. Encoding, provenance, and cost
estimates grant no publication authority.

## Decisions and nonauthoritative policy

Machine-readable decision rows bind input, candidate, rule, verdict, consumed
analyses/facts, validator, budget, and usage. Publication rejoins each validated
candidate to its pass, rule contract, input revision, manifest evidence, and
baseline-policy row: applied rows bind one transform commit, skipped rows none.
Coordinated rewriting of manifest facts, predicted costs, and policy records
never replaces independent reconstruction. Human reports project these rows,
never the reverse.

Selection policies rank or pick already-declared validated candidates, separate
from construction and validation. Supplied decisions use a versioned schema
binding source, selections, target, rule catalog, cost model, and canonical
candidate rows; each chooses a listed candidate or skips with a reason, never
authoring a rewrite or semantic contract. Recording reconstructs rows
independently; replay demands exact context and row equality. Missing,
malformed, stale, or mismatched supplied decisions reject or take an explicitly
selected deterministic fallback. Cost estimates only rank candidates—they never
prove eligibility or correctness.

## Promotion

The root Build's evaluated selection drives execution and artifact identity
for the product and its independently compiled suppliers. Report requests
are separate from selection and do not change the published program.

Caches bind source, selections, target facts, catalogs, validators, cost model,
and any workload/profile IDs. Promotion is never automatic: promoting a rule to
recommended or default requires an owner decision backed by semantic/corruption,
differential/reference, determinism/bounded-work, target/OS,
compile-time/output-quality, and evidence from disabling the exact rule in Build. Rules promoted to
default by owner ruling start enabled in `BuildPlan.optimizations` and can be
disabled individually (`Optimizations::disable`) or cleared as a set
(`Optimizations::disable_all`); promotion never creates broad `O0`/`O1`/`O2`/`O3`
optimization levels—diagnostics and manifests always name exact rules.
