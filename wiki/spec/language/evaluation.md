# Semantic evaluation

Semantic evaluation computes constants, proofs, plans, and trait generators in
a hermetic, target-semantic world. Source position requests evaluation; the
concrete call's complete normalized contract decides admission. Omega has no
`comptime`, `#run`, `const machine`, macro language, or `is_build_time()` query.

Mathematical checking is a separate judgment: a well-typed symbolic term may
refer to an admitted axiom without computing a value. The
[foundation](../proofs/foundation.md#mathematical-values-are-not-executable-promises)
owns that boundary; neither empty reach nor a representable result supplies a
missing algorithm.

For any eligible runtime-capable machine, evaluation yields the exact value
target execution produces for the same arguments, conformances/providers, and
target semantics. Evaluation changes when code runs, never what it computes.
Proof-only machines need no runtime representation but obey the same core value
semantics and cannot observe compiler phase.

[Constants](constants.md) name pure values without storage identity.
[Build execution](../build/execution.md) orchestrates dependencies, target
selection, and staging via explicitly granted build-host services. External
build observations enter semantic evaluation only through staged value or
artifact custody, a recorded input and receipt, and compiler materialization—no
ambient-host shortcut into proofs, types, layouts, or constants.

[Build-time tests](../build/testing.md) run verified Psi under a separate runner
contract and are not semantic-evaluation requests: declared traps may fail a
test, and admitted services may exercise mocks. That runner never relaxes
constant/proof admission or exposes host state to it.

## Invocation admission

The [native borrow operations](../resources/native_borrows.md) carry nonempty
reach, so evaluation cannot run them or obtain logical evidence through them.

The compiler specializes the machine's complete contract at its concrete
arguments and facts. Admission requires:

- Ordinary checked termination.
- Empty runtime service reach.
- No possible suspension or blocking.
- No unhandled failure, trap, or abort route for the demanded value.
- No runtime authority acquisition or consumption.
- No escaping runtime mutation.
- Only proof- or build-admissible trust and resource inputs.
- A checked computation or executable realization for every demanded data or
  control dependency (axiomatic results are not executable providers).

Empty reach alone proves no other axis. Trait requirements bound static callback
selections, and consumers check the application's
[specialized published reach](effects.md#static-callback-reach-dependencies),
not the union of all possible selections. Suspension and blocking likewise use
[published operational dependencies](effects.md#static-callback-operational-dependencies)
after substitution. The generic body must already check under its callback
requirements; evaluation cannot rescue carry or invariant-window failures.
Runtime callers share these rules, and evaluation never narrows opaque contracts
on its own. Public trait requirements set the floor; incompatible conformances
reject at declaration.

[Borrowed proof inputs](../proofs/contracts.md#borrowed-proof-inputs) may supply
authorized stable metadata, field reads, and referent reads without becoming
pure storage-free values. A reference-containing type alone never rejects a
proof predicate; actual read dependencies and every admission axis still check.
Shared access alone never justifies an unaccounted external or atomic read, and
empty reach does not prove read stability.

Symbolic reasoning over borrowed runtime state does not admit that state to
hermetic constant evaluation. Runtime pointers, host/compiler aliases, and
borrowed graphs keep their staging, materialization, and escape limits. This
adds neither deep snapshots nor reference/slice canonical generic atoms.

[Package declaration-selection authority](../packages/boundaries.md#admit-before-execution)
checks before evaluation, not only at result use. Selection authority never
defines execution meaning: an unresolved authored operator never falls back to
its token's builtin meaning, even through a helper.

[Interpreted assembly](assembly.md#interpreted-execution) follows the same
rules. A pure catalog operation evaluates when its invocation is admitted, but
having an interpreter handler never turns device state, physical memory,
interrupts, or runtime-only trust into hermetic inputs. Build-time tests may use
admitted model providers under their own runner contract.

Direct token-bearing machines evaluate their checked bodies via the ordinary
evaluator. Compiler-catalog primitives keep catalog execution, canonical float
operations use the target's declared realization, and boundary operators keep
their admitted provider contract. Token spelling alone chooses none of these.

Admission is invocation-sensitive. Trap-capable division evaluates
`divide(10, 2)` once the denominator is proved nonzero; `divide(10, 0)` rejects
before execution, naming the undischarged route and call chain. Hitting a
forbidden terminal route after admission is a checker/assumption consistency
failure with a trace, not a normal result. Handled result sums stay ordinary
values.

The hermetic bridge builds a fresh owned interpreter value graph per argument
and a fresh machine instance, returning only a recursive value snapshot.
Interpreter cells, references, and aliases into compiler, runtime, or other
invocations cannot escape. Local mutation, allocation, temporary borrows, and
recursion are allowed inside evaluation when the full contract holds. The
augmenting build API deliberately returns mutated argument snapshots without
widening this bridge.

[Address exposure](counts_and_addresses.md#address-exposure) cannot smuggle
interpreter identities or host pointers through snapshots. Runtime addresses are
not canonical target-semantic values; recording an entry relocation for later
realization differs from evaluating its numeric address as a constant, type
argument, or proof input.

`size_of::<T>()` and `align_of::<T>()` read the selected validated layout under
ordinary rules. `code_layout::<Machine>()` is late native artifact metadata, not
a value computed from an unfinished product, so its sizes cannot feed that
product's types, constants, or layouts.

Fixed arrays and recursively owned records cross as values. A byte literal in an
exact fixed-array result copies its bytes into the array; width mismatches
reject rather than returning a slice into evaluator storage. Temporary slices
may exist inside evaluation; dynamic owned sequences use the ordinary collection
model when const-evaluable, not a special byte-blob type. Structural equality
and hashing keep their type meaning; constant-pool interning is unobservable.

The compiler derives `ConstEvaluable(T, value)` for a complete pure/copy-eligible
snapshot and `ConstMaterializable(value, layout)` for determined observable
runtime bits; neither is user-satisfiable. The latter is a value-sensitive
judgment in [constant materialization](constants.md#materialization). Canonical
type/index identity adds the rules below.

Proof-only references keep their full assumption closure without runtime demand.
Relevant branches and calls still need executable inputs: an axiomatic Boolean
cannot steer materialization just because both arms are constants. Checked
transformations may drop that dependency without dropping its trust record.
Diagnose unrealized mathematical uses at the evaluation site rather than
suggesting provider selection; executable checking and lowering enforce the same
rule.

## Termination and sponsorship

Only the ordinary `terminates` guarantee applies: closed acyclic bodies prove it
locally, cyclic bodies prove `terminates by ...`, and open or separately
compiled contracts declare `terminates` for consumers. Even terminating calls
can exceed a sponsor's budget.

[Logical work](../resources/logical_work.md) defines the canonical Terminal
schedule and unobservable exhaustion. Resource admission uses either a certified
maximum within the compiler grant or deterministic metering against a sponsor
budget; reproducible published builds keep the certified ceiling or budget and
usage receipt. Peak live cells follow the same rule. Extra payload ceilings need
a named compiler-owned account charged before entry and released exactly; they
promise no generic temporary-memory or RSS bounds.

Only the root sets, raises, or removes ceilings; dependencies report expected
usage but never grant themselves more. Evaluated code cannot inspect remaining
budget, request increases, catch exhaustion, or branch on policy. Raising a
grant changes only whether evaluation finishes, never its result. Exhaustion is
a build-resource error, not divergence or a failed termination proof. Scheduling
and host speed never affect canonical charges or aggregate admission. Progress
may report invocation, sponsor, usage, and largest active call path; wall time
has no accounting or admission force.

## Target-semantic capsule

The evaluator consumes a sealed, compiler-owned, versioned target capsule shared
with target realization. Inputs are language/evaluator semantics, target
primitive meanings, selected conformance/provider plans, normalized
implementations, and materialized arguments—never host filesystem, environment,
clock, randomness, network, pointer width, float behavior, or process state.

`build.omg` picks the capsule, never individual proof facts. Its closed typed
projection vocabulary belongs to the language/toolchain schema, not replaceable
providers or package reflection. Packages derive values, propositions, and
plans; they cannot invent primitive observations or redefine carriers. There is
no source-visible `BuildWorld` or runtime reflection object.

Observations name their subject explicitly: address bound for an address space,
endianness for a data layout, float semantics for a format/mode, or an entry
guarantee for a target profile. Any subject not fixed by target closure rejects.
Values and selectors share one heterogeneous typed mechanism, so endianness need
not be integer-encoded. Source spelling is unsettled; conceptual
`TargetSemantics::address_bound::<address>()` is not an approved API.

Installed memory, devices, page geometry, and live CPU features come from
explicit providers, capabilities, installation, or admitted hardware input. A
profile guarantee states a selected contract, not proof that physical arrival
satisfies it. The [UEFI entry profile](../build/uefi_entry.md) separates its
stack guarantee from invocation admission.

Float operations use runtime `FloatSemantics` (rounding, classification,
conversion, square root, fused vs unfused arithmetic). Portable equality
compares `FloatMeaning`; exact computed NaN payloads need a proof or realization
fixing them. Every selected realization and control state affecting a result
enters its identity.

### Target-dependent applications

An observation works anywhere an ordinary constant does—array lengths,
const-generic arguments, proofs, further evaluation, layout/calling-plan
inputs—but cannot add/remove fields or cases, change multiplicity, or splice
declarations. Any future integer-width constructor needs its own admitted
widths, identity, and lowering.

Unscoped constants and public type applications may be target-polymorphic. A
declaration keeps one source identity; closed applications keep exact
type/const/machine substitutions and target dependencies. Before closure, export
a symbolic recipe rather than a guessed value. Different target applications
never share values or artifact identities just because declaration paths match.

Target-dependent geometry normally uses validated plan size/alignment and placed
storage rather than a target-sized array, though the latter is allowed. Distinct
native field/case sets require separate nominal ABI schemas privately selected
behind one portable requirement; build orchestration cannot splice schemas.

Two normalized dependencies propagate transitively:

| Dependency | Retained input |
| --- | --- |
| Observation application | Projection, subject, projection-semantics version, selected value or interpretation. |
| Selected-realization application | Requirement/slot, exact realization application, target scope, normalized contract/plan/binding identity. |

The second is still needed for a provider containing only literals and no
projection call: its target dependence comes from Build selection, not a
declaration modifier. Derived values, proofs, plans, public signatures, caches,
and artifacts retain both. Folding keeps dependencies and their target-closure
receipt, and verification reconstructs the projection or realization instead of
trusting a folded scalar.

Exact used dependencies define compatibility identity. A whole-capsule plus
realization-closure key is sound but conservatively blocks reuse; fine-grained
replay may drop it only after checking both dependency kinds. Independently
closed artifacts compose only when applications agree. Changing a public
signature's dependencies is a breaking semantic-API revision; private changes
alter target artifact identity and require rebuilding/relinking without changing
the public contract.

Dependency unions keep a compact origin DAG across aliases, constants, generic
applications, projections, and selected plans. Mismatches report both producer
and consumer closures and trace the mismatching type argument to the introducing
observation or realization.

## Canonical static identities

This section governs systems generic/domain indices and published specialization
identity. It does not replace the mathematical core's dependent typing or
definitional conversion, nor restrict proof-only quantification to the canonical
runtime atoms below.

A canonical index needs decidable structural equality and one unique encoding.
Only its value—not its evaluation trace—enters identity. Generic, monomorphized,
structural, indexed-qualification, and constrained-call uses share that closed
atom or const-binder identity. Open symbolic indices stay normalized artifact
data; arbitrary machine evaluation never enters type equality.

Integer indices may carry checked domain qualifications (including arithmetic
policy) without changing physical layout; preserve the exact operation, carrier,
and policy. [Stable canonical identity](../proofs/contracts.md#stable-canonical-index-identity)
uses fixed core-operation rules, while user laws and literal connections prove
compatibility. Neither normalization nor a safe result waives authored
formation obligations.

The shared identity profile fixes canonical typed ordering and encoding without
distributive expansion or a search cutoff, using only resolved types and
operation contracts (never layout or target realization). A closed index with a
concrete implementation gets its canonical value via admitted evaluation under
ordinary resource limits; exhaustion rejects instead of producing a symbolic
fallback.

[Compatibility proofs](../proofs/contracts.md#proved-index-compatibility) may
use bounded algebraic expansion under recorded Build proof-work policy.
Specialization carries already-checked generic derivations under exact
substitutions instead of re-searching. Changing proof policy or search
algorithms never renames an index or selects a different conformance.

Eligible atoms are integers, Booleans, fixed arrays, records, cases, and
[static callable selections](machine_values.md#static-callable-selections), with
declaration order setting aggregate identity. Floats, text, references, slices,
dynamic identities, and boundary-opaque values are ineligible. Quotients and
constrained records require a proved canonical representative and required facts
at use. Until quotient-backed canonical rationals supply that evidence, an
indexed `Rat` must prove positive denominator, cancelled signed coordinates, and
gcd-reduced numerator magnitude and denominator at the use site—stricter than
ordinary evaluation or opaque runtime materialization.

## Result caching and published evidence

Semantic result identity is separate from accounting identity:

```text
ResultKey = normalized implementation closure + arguments
          + selected conformances/providers
          + target observation applications + selected realization applications
          + evaluator semantics version
UsageRecord = ResultKey + usage-schema version + canonical usage counts
PolicyCharge = interpret(UsageRecord, selected cost policy)
```

Changing accounting weights never invalidates an unchanged result; missing
telemetry may trigger remeasurement without invalidation. Reusing a result in
the current build graph still charges its recorded logical cost, so memoization
cannot alter a hard-ceiling verdict. Evaluator memoization never persists across
build invocations under [compiler storage](../build/compiler_storage.md);
published evidence follows the rules below. Linking an already-built dependency
never charges its historical build cost.

Published proof-only contracts keep propositions, subjects, selected
conformances, premises, and semantic dependencies. A host-authorized consumer of
a trusted producer's exact artifact reuses that judgment under
[Psi admission](../terminal-psi/product.md#publication-and-separate-consumption),
including compatibility of differently written indices: the consumer skips proof
search, and a smaller discovery budget cannot invalidate reuse. Loading and
preparation keep separate resource admission. Theorem contracts and witness/law
bundles follow [proof contracts](../proofs/contracts.md); caching never turns
erased evidence into runtime values. The
[proof-search-cache draft](../../drafts/reference/proof_search_cache.md)
explores local search reuse, not an alternate admission route.

## Trait bodies and generators

A trait machine body is its overridable default, with no `default` keyword.
[Semantic reflection](reflection.md) inspects an explicitly selected type under
the lexical author's normal dependency and visibility authority (there is no
implicit implementing type). Generic defaults never inherit a conformance
author's or caller's private access; owners instead pass a checked visitor or
operation via an explicit requirement or conformance. Owned TypeSchema
descriptions and typed per-member calls obey reflection rules and grant no
runtime type-to-generic conversion, source splicing, boundary authority, or
evaluator-admission exemption.

Generated equality covers the current field set; handwritten equality owns its
coverage and is not automatically substitutable (which needs quotient laws).
Record destructuring follows
[data-pattern and irrefutable-binding rules](patterns.md#irrefutable-data-bindings):
account for each component, rename with `as`, or explicitly waive bindings or
remaining components. The initializer runs once, and copy-eligible field reads
keep that subject's snapshots without making non-copy fields implicitly copyable
or movable from borrowed storage. Owned decomposition uses ordinary move/copy
disposition and cleanup; borrowed fields keep their source loan rather than
copying the carrier. This adds no reference patterns or new binding modes;
larger borrowed fields need an authorized explicit borrow or waiver.

Body-shape coverage is not a requirable value proposition, and a trait-level
coverage gate is deferred. Reflection visitation proves member/case coverage
through checked elaboration, not a body-coverage proposition or generator-unroll
keyword.

An evaluation root owns reflection selection contexts and lends them to policy
machines via explicit parameters, then freezes completed selections into a
symbolic snapshot so mutable loans never escape or mutate compiler state out of
band. The [selection result contract](reflection.md#selection-evaluation-and-retained-results)
requires independent resolution, coverage, access, and requirement checks.
Choosing a static declaration creates neither proof nor a runtime callable.
