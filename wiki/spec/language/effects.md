# Service reach and operational ceilings

A machine's service reach, direct synchronous invocations, possible suspension,
worker blocking, and crashes are independent contract axes. Authority is held
in [values](../resources/authority.md); implementation trust is recorded by
[provider admission](../build/provider_selection.md). Neither is an effect row.

## Declarations

Named decision: `question-mark-operational-modality`, settled 2026-11-30.
Every boolean operational axis uses a uniform 3-state modality across all
declarations (private bodies, exports, traits, generics, and foreign bindings):
**omission** is the safe default, **`?`** relaxes it to *might*, and the **bare
keyword** asserts *guaranteed / must*.

| Clause | Meaning |
| --- | --- |
| `reaches A + B` | Bounds service reach by the named boundary services and their boundary parents. |
| `reaches none` | Explicitly bounds service reach by the empty set. |
| `invokes handler` | May synchronously enter that callback or inbound entry before returning. |
| `suspends?` | May park the current activation (`{ no, yes }`). |
| `suspends` | Guaranteed to park the current activation on every normal path (`{ yes }`). |
| `blocks?` | May occupy its worker while waiting (`{ no, yes }`). |
| `blocks` | Guaranteed to occupy its worker while waiting on every normal path (`{ yes }`). |
| `crashes? Cause` with route guards | May leave without a successor or cleanup under a covered guard. |
| `crashes Cause` with route guards | Guaranteed to leave via `Cause` with no normal return. |
| `terminates?` | May fail to terminate (opts out of the uniform termination default). |

Omission uniformly means never suspends, never blocks, never crashes, and
terminates. `crashes none` and bare `terminates` are retired.

Boundary traits supply identities that may be named in `reaches`; declaring or
calling one does not implicitly add its identity. A boundary call contributes
its requirement's explicit reach ceiling, with boundary-parent closure. Every
boundary-trait machine requirement must declare that reach ceiling, using
`reaches none` when it permits no services; omitting `crashes?`, `suspends?`,
`blocks?`, and `terminates?` on a boundary requirement publishes the uniform
safe defaults (never crashes, never suspends, never blocks, terminates). A
memberless service-identity trait has no operation requiring an annotation.
Ordinary traits are not service identities. A wake operation may reach a
scheduler without suspending. Mutation through ordinary borrows adds no service
identity; its access and write frame follow [structural access](../terminal-psi/structural_access.md).

Named decision: `optional-reach-ceilings`, ratified 2026-10-22. A checked body
may omit `reaches`, including when it directly calls a boundary operation. Its
reach is then inferred from every checked call and pinned requirement contract.
This applies equally to private helpers, exported library APIs, named
implementation members, and an installed application entry. `main` has no
annotation exemption because no checked body needs one.

A present clause is an upper bound, not an assertion of exact equality and not
an additive contribution. The complete derived reach must fit its normalized
ceiling. `reaches A + B` permits a body reaching only `A`; `reaches none` rejects
any nonempty derived service row. The keyword with no value is malformed.
Omission requests inference and is distinct from an explicit empty clause. Reach does not count local mutation as a service,
and empty reach promises neither termination nor absence of blocking or crashes.

A derived reach that exceeds its ceiling rejects at the call that contributes
the excess. The diagnostic names that call, the identities its requirement
declares, and the ceiling. A boundary call contributes what its requirement
declares and not the called trait's name, so a ceiling that names the slot
does not cover its operations:

```omega
boundary trait WallClock: ClockOps<NoState> {}     // now: reaches TimeObservation

machine stamp_now(entry: @mutable Entry) reaches WallClock {
    entry.at = WallClock::now(@mutable none);    // Rejected: contributes TimeObservation.
}
```

When the ceiling names the called trait and omits what the call contributes,
the diagnostic says so and lists the identities to name: here,
`reaches TimeObservation`.

All machine clauses have no clause-ending semicolon. A following clause or body
delimits the current clause. A bodyless declaration still has its final
declaration semicolon: `machine call() reaches none suspends? blocks?;` ends one
complete declaration with three clauses. A checked body writes
`reaches none suspends? blocks?` followed directly by `{ ... }`. Termination is
not an exception. Nested callable requirements use the same [header delimiters](state_contracts.md#machine-header-delimiters);
do not insert semicolons between their clauses.

Boundary requirements publish their explicit ceilings. Opaque supplies inherit
the governing requirement's admitted contract, not an inferred native-body
summary; a realizer need not repeat that same clause. Their explicit declaration
provides a stable contract across checked, opaque and foreign providers.
A selected implementation must fit every authored requirement ceiling even when
its own optional clause is absent.
The author of a foreign boundary requirement declares the services the
operation can reach. For example, a Windows binding for
`kernel32.dll!RemoveDirectoryW` declares
`reaches |authority|::FilesystemNamespaceMutation`, with `authority` bound to
`{omega}/language/core/filesystem_authority.omg`. Callers inherit that reach
through the ordinary call rule. If the author writes `reaches none` while the
foreign implementation removes a directory, the contract is false. A caller
can then pass a source reach check even though executing it mutates the
filesystem. The [package audit](../packages/review.md#complete-checked-findings)
exposes the authored promise and its selected foreign binding.

Foreign and assumed supplies retain their separate trust admission and physical
authority classifications. Pure arithmetic may have a selected boundary
implementation without acquiring an arithmetic-service reach.
Reach declarations and propagation grant no capability or provider authority.
Negation and Boolean row-restriction syntax are outside this contract. An empty
ceiling is the ordinary zero-member bound, not a separate purity or authority
mechanism. The compiler must publish a checked reach summary whether or not the
author wrote a clause. An explicit published ceiling may conservatively remain
wider than its checked body; review retains the declared ceiling and derived
reach separately. Manifest admission and `Build::audit_service` policy consume
those checked records independently of whether the author annotated the body.

Mandatory direct-call annotations and additive checked-body rows are
superseded behavior, not an alternate language mode.

### Boundary services with parameters

Named decision: `applied-boundary-service-reach`, ratified 2026-11-14. Each
application of a boundary trait with parameters is its own service identity,
and a reach row names it by that application. Applications follow ordinary
generic argument formation and scope rules, including parameters bound by
enclosing declarations, as `Id` is bound by `Sensor` below. Published generic
contracts retain those symbolic arguments; application substitutes them.

```omega
boundary trait Sensor<const Id: u64> {
    machine read() -> u64 reaches Sensor<Id>;
}

machine read_sensor<const Id: u64>() -> u64 reaches Sensor<Id> {
    Sensor::<Id>::read()
}

machine read_17() -> u64 reaches Sensor<17u64> {
    Sensor::<29u64>::read()    // Rejected: contributes Sensor<29u64>.
}
```

The spelling means that application wherever it appears: on a checked body, a
trait or boundary requirement, or a callable contract. No position reads the
bare name of a trait with parameters as every application; `reaches Sensor`
rejects, and the diagnostic names the application form. A row may union
applications, as in `reaches Sensor<17u64> + Sensor<29u64>`. The normalized
authored ceiling is published even when the body's derived reach is narrower;
the derived row is retained separately. Normalization still deduplicates
applications and adds declared boundary parents.

A boundary call contributes its requirement's declared reach after substitution
and normalization. The owning service application is not additionally
contributed merely because the requirement is invoked; `read` above contributes
`Sensor<Id>` only because its row names it. A provider slot can therefore be
distinct per application while reaching nothing: `Reading<17u64>::total()`
against a requirement declared `reaches none` contributes no service, and its
caller need not name `Reading` in its row. A wider ceiling that does name it is
still well formed. When different slots perform the same kind of
effect, their requirements name a memberless label instead, such as
`boundary trait SensorRead {}` with `reaches SensorRead`, so callers bound the
effect without listing slots.

Boundary-parent closure follows the declared substitution: substitute the
child's arguments into its declared boundary parents, then close transitively.
For `boundary trait Child<const Id: u64>: Parent<0u64>`, reaching `Child<17u64>`
also reaches `Parent<0u64>`, not `Parent<17u64>`; a declaration
`Child<N>: Parent<N>` would give `Parent<17u64>`. Ordinary trait parents
contribute no service identity. An `invokes` row resolves an applied entry the
same way but keeps its own entry semantics and has no parent closure.

### Deferred requirement reach

Named decision: `deferred-callback-reach`, ratified 2026-11-07. Omission on a
bodyless non-boundary requirement defers to the selected implementation's
published reach. The generic carries a row dependency until that selection is
known. The same rule applies to structural machine requirements, nominal
machine requirements, and members called through conformance evidence binders.

| Context | Omitted `reaches` | Authored clause |
| --- | --- | --- |
| Checked body, including public APIs | Infer from checked calls. | Bound the derived reach. |
| Bodyless non-boundary requirement | Open: defer to the selected implementation's published reach. | Bound admitted implementations; `reaches none` requires empty reach. |
| Boundary requirement | Reject the open contract. | Publish a stable ceiling across providers. |
| Runtime callable type | Reject the open contract. | Publish a fixed finite ceiling; `reaches none` states empty reach. |

Every public machine publishes its checked summary, including unresolved static
dependencies on generic interfaces. A requirement relying on service-free
behavior must state `reaches none`; current pure implementations cannot supply
that guarantee to an otherwise open generic body. Omission changes only service
reach. The callable shape and all other contract axes retain their own rules.
No `reaches _` spelling is introduced on originating requirements; the existing
[transparent-refinement form](conformances.md#transparent-refinements) retains
its inherited constraints.

### Open callable contracts

Named decision: `open-callable-contracts`, settled 2026-11-09. It subsumes
`explicit-callable-reach`. A callable contract is the signature and clauses of
a callable type, a trait member or a machine-shaped logical hypothesis. It has one
meaning wherever it is written:

| Omitted clause | Meaning in a callable contract |
| --- | --- |
| `reaches` | Open. No service bound is authored; the selected operation's published reach is retained as a dependency. |
| `crashes` | Open. No crash bound is authored; the selected operation's published guarded crash routes are retained. |
| `suspends`, `blocks` | Does not suspend; does not block. |
| `invokes` | Enters no callback or inbound [entry](#direct-synchronous-invocation). |
| `terminates` | No termination promise. |

A contract that omits `reaches` or `crashes` is open. An open contract admits
only a selection made at compile time, where its dependency is resolved by
substituting the selected operation's published contract. A closed position
needs both clauses written, with `none` for empty:

- a runtime callable type, whether it is a field, parameter, result, local or
  container element;
- a boundary requirement, which publishes one stable interface across
  providers.

A transparent alias may name an open contract. Its declaration checks the
signature and its clauses. Each use checks the expanded contract against its
position. A closed position rejects an open contract and names the missing
clause in its diagnostic. Openness belongs to the contract. No position reinterprets an
omitted clause as empty, so a signature copied from a requirement into a field
type cannot change from "whatever the selection does" to "nothing" without the
author writing `reaches none` or `crashes none`. Checking a statically known
selection against an explicitly closed destination is ordinary
[contract refinement](machines.md#substitution).

```omega
data ClearCounter = machine(counter: @mutable Counter) reaches none;
data CounterValue = machine(counter: @Counter) -> u64 reaches none;

data CounterOps {
    clear: ClearCounter;
    value: CounterValue;
}
```

A checked machine definition is not a callable contract and keeps the rules
below: its body infers reach, while `suspends`, `blocks`, `crashes`, and
`terminates` use the uniform safe default everywhere. Implementation is tracked
by `OPEN-CALLABLE-CONTRACTS`; see the
[design record](../../drafts/designs/open_callable_contracts.md).

### Implementation boundaries and capability identities

An OS-specific provider interface is not itself a mandatory service effect.
For example, Windows and POSIX read requirements can both explicitly reach
the core-owned `FilesystemContentRead` identity; writes reach
`FilesystemContentWrite`. Their family interface names enter the row only if
explicitly named, never merely because provider selection uses those traits.
Ordinary portable helpers propagate the declared capability rows.

For the standard library's [console](../build/platform_services.md#standard-streams),
`Console::write_line` reaches `StandardOutput` and `Console::read_line`
reaches `StandardInput`. A write-only caller can therefore declare a ceiling
that excludes input while calling through the same provider interface.

The [network reach rules](../build/platform_services.md#network-reach) use one
core parent, `Network`. For example, sending a datagram to a caller-selected
destination reaches both `NetworkInitiateContact` and `NetworkSend`. Sending
on an already connected stream reaches `NetworkSend`. Both include `Network`.

A package can define its own boundary-trait identity and explicitly name it
in an operation's row, including the containing trait itself:

```omega
boundary trait MotorControl {
    machine set_speed(speed: u32)
        reaches MotorControl;
}
```

A boundary trait used only as a service identity need not have callable
requirements. Naming it in a row creates neither a provider-selection demand
nor a `Binding` value. Actual boundary calls still need their own selected
implementation and applicable authority. All service identities propagate by
the same rules, regardless of whether
[package audit policy](../packages/review.md#critical-service-audit-policy)
marks them critical. Audit registration changes presentation and acceptance,
not reach, inheritance, authority or attenuation.

Suspension, blocking, crashes, and termination retain their independent rules
with one uniform safe default everywhere: omitted means never suspends, never
blocks, never crashes, and terminates. `?` relaxes an axis to *might*
(`suspends?`, `blocks?`, `crashes? Cause`, `terminates?`), and bare `suspends`,
`blocks`, or `crashes Cause` asserts *guaranteed / must*. A boundary requirement
and a runtime callable type must still write `reaches` under
[open callable contracts](#open-callable-contracts), and take the uniform safe
defaults for any omitted operational axis. Service reach remains inferred on
checked bodies: a body cannot reach beyond the
authority it holds, admission policy and
[build-level behavior exclusions](../build/behavior_exclusions.md#two-independent-checks)
govern service use, and an authored `reaches` ceiling stays available for a
narrower promise. A public generic that admits a suspending, blocking or
crashing callback declares the corresponding ceiling. Its published
[dependency terms](#static-binder-contract-dependencies) separately record
which static selections contribute each possibility.

May-ceilings permit behavior; they do not assert that every run performs it.
[`terminates`](termination.md) has the opposite polarity: a positive progress promise under its
pinned premises, not an effect. It does not by itself prove fairness, eventual
wakeup, a deadline, or starvation freedom. Omitting suspension/blocking proves
only the corresponding negative guarantee, not positive progress.
Recoverable failure and cancellation are result
sums, not `fails` clauses. Resource capacity follows explicit capabilities and
dependent contracts, not a `budget` or quantitative service member.

## Unsafe reach

`Unsafe` is a memberless boundary parent of `RawMemoryRead`, `RawMemoryWrite`,
`BorrowMutabilityUpgrade`, and `ForeignCodeExecution`. Report each specific atom
and its parent through ordinary reach closure. Admission and diagnostics follow
the [native borrow contract](../resources/native_borrows.md#build-admission-and-diagnostics).

## Native images and foreign calls

Core declares `NativeImageLoad` in `{omega}/language/core/native_execution_authority.omg` and
`ForeignCodeExecution` in `{omega}/language/core/unsafe.omg`. `NativeImageLoad` covers an
operation that can load a native executable image into the running process or
execution environment. `ForeignCodeExecution` covers an operation that can
enter an implementation across a foreign boundary. Declare the union of what
the interface permits, including initializers. Both identities propagate
through helpers and appear in the full reach report. Foreign execution also
contributes its parent `Unsafe`. Loading alone does not. Entering independently
supplied native bytes crosses the foreign boundary even if an embedded Omega
compiler emitted them from checked source.

| Operation | Reach from loading or entering code |
| --- | --- |
| Read a component file into a byte buffer | Neither. The filesystem read has its own reach. |
| Place an image without entering foreign code or running a foreign initializer | `NativeImageLoad`. A later entry into independently supplied native code contributes its own reach. |
| Call an already-loaded foreign SDK routine | `ForeignCodeExecution + Unsafe`, plus the routine's other declared services. |
| Load a library through an operation that may run a foreign initializer | `NativeImageLoad + ForeignCodeExecution + Unsafe`, even if a particular image has no initializer. |

Ordinary allocation of non-executable storage has its allocator's own reach.
Executable installation of a native image reports `NativeImageLoad` even when
a target implements it through several lower-level operations. A backing that
enters a foreign SDK also reports that foreign call. Moving or replacing an
already loaded provider adds neither reach by itself. Calling its projected
operation retains the operation's declared reach. Cleanup retains its own effects.
The receiver enforces [executable installation](../build/executable_installation.md)
and the owner needs exclusive access to replace an [owned provider](../build/component_publication.md#owned-runtime-providers).

## Program launch reach

Core declares the memberless boundary trait `ProgramLaunch`. An operation that
can request execution of a program reports this reach, including execution in
a new process, replacement of the current program and a typed request to a
launch service. The provider may implement that request through IPC. Ordinary
message transport retains its own reach. A message alone supplies no contract
about what an independent receiver will do. Loading a library into the current
program and exiting a process retain their respective service identities.
The [Build launcher](../build/program_launch.md) supplies the executable grant.

## Process-exit reach

The canonical core [ProcessExit requirement](process_exit.md) explicitly declares
`reaches ProcessExit`. Calls and providers propagate it through the same
conservative ceilings as other services. The ceiling permits exit; actual
domain-bound capability authority is still required. Console I/O alone grants
neither, and importing core or selecting a provider creates no authority.

The exact exit requirement defines a non-crashing terminal transfer with no
normal result or successor. A helper that may exit retains its normal
continuation when it returns. Reach alone supplies neither a guaranteed exit
nor a guarded guarantee of return. `terminates` independently excludes
divergence under its premises; it does not authorize an endpoint. No completion
keyword or second effect row is introduced.

## Recoverable outcomes and strict use

Recoverable failure is an ordinary result sum, not a second control-flow system
or dedicated error type. Exhaustive transitions handle its cases, and a case
payload and its guarantees are available only on the corresponding arm.
Across calls, ordinary `requires`/`ensures` mediate those facts. Host boundaries
use the same result model and state which resources remain valid on each outcome;
result-by-out-parameter is an ABI detail, not an alternate source result form.

A non-Unit call result cannot be silently discarded. Intentional discard is
`_ = call();`, subject to the result's ordinary ownership and legal-disposition
obligations; the marker cannot erase linear custody. A call with a proved
[absence of normal return](state_contracts.md#published-no-return) produces no
result to discard, so it needs no `_ =` and owes no disposition for one. Failure propagation is an
explicit checked edge returning the caller's outcome. There is no implicit
propagation operator `?` or `fails` clause.

An unproved obligation rejects; prover incompleteness neither constructs an
error result nor authorizes a trap or abort. A checked failure-returning operation
or explicitly selected Trapping operation has its own contract and admission.
There is no implicit `expect`/`unwrap` escape from proof obligations. A failure
case proved unreachable needs no executable handler, under ordinary exhaustive
transition checking.

## Normalization and composition

Resolve each authored service occurrence to its exact boundary-trait identity.
The semantic row is deterministic idempotent set union plus boundary-parent
closure and services contributed by direct invocation:

```text
R + R = R
R + empty = R
parents(R) subset-of normalize(R)
```

If `Filesystem` inherits `Readable`, reaching `Filesystem` also reaches
`Readable`. Duplicate source occurrences retain their provenance but add no
duplicate semantic member. There is no ranking or name-based service discovery.

For a checked body, a callee, and a provider satisfying a pinned requirement:

```text
derived body reach     = normalize(contributions from calls)
derived body reach     subset-of authored ceiling, when a clause is present
published reach        = authored ceiling, when a clause is present
published reach        = derived body reach, otherwise
provider reach         subset-of requirement reach ceiling, when one is declared

body/callee/provider suspend_modality  subset-of corresponding ceiling suspend_modality
body/callee/provider block_modality    subset-of corresponding ceiling block_modality
```

Under the 3-state set lattice (`Never = { no }`, `Must = { yes }`, `May = { no, yes }`),
both `Never` (omitted) and `Must` (bare) satisfy `May` (`?`), while `Never` only
admits `Never` and `Must` only admits `Must`. For a checked body, `May` holds
when any reachable call may suspend/block; `Must` holds when every path from
entry to a normal return traverses at least one guaranteed (`Must`) suspending
or blocking operation.

Reach derivation computes conservative fixed points over recursive checked-call
components. Known private helpers are included transitively. Imported checked
machines supply their published summaries, without requiring access to private
source. Boundary calls and dynamic calls without retained narrower evidence use
their pinned requirement ceilings, not a narrower provider body eventually
selected by Build or at run time. A checked machine-value construction instead retains
the selected implementation's available checked contract as described below.
Static generic calls follow the dependency rule below. Service union and
suspension/blocking booleans remain separate; operational acknowledgements use
the applicable retained call envelope.
Every known checked helper on the path propagates the corresponding obligations.

### Known dynamic selections

Named decision: `known-dynamic-contract-narrowing`, ratified 2026-11-02.

When checking establishes which machine a callable value selects, its calls
use that machine's retained checked operational contract rather than the
callable type's potentially wider bound. A known in-memory reader can contribute
no filesystem reach and no suspension even when the callable contract permits
both. Construction,
forwarding and storage do not by themselves discard that established evidence.
Joins retain all possible demands and only guarantees justified for every possible
selection; an unknown alternative contributes the requirement ceiling.

Narrowing uses an available checked contract, not private-source inspection or
an optimization's prediction. Public and explicitly annotated callable ceilings
remain published bounds; a smaller implementation body does not silently
rewrite one. Substituting a published static-callback dependency is ordinary
contract application, not inspection-based shrinking of that ceiling. A reusable
body accepting an unknown machine value must remain valid
for every fitting selection. It may publish checked dependencies on the input's
envelope, but cannot assume the harmless selection used by one current caller.
A narrower authored requirement or retained checked specialization/dependency
justifies a narrower application, not the observed set of callers.

This follows [runtime callable envelopes](../terminal-psi/dynamic_dispatch.md#source-eligibility-and-operational-envelopes).
It changes neither boundary requirements selected by Build nor their admission,
and it creates no runtime authority. Missing selection evidence falls back to
the governing requirement contract, not to a guessed implementation.

### Selected-product exclusions

[Build-level behavior exclusions](../build/behavior_exclusions.md) add an
independent admission requirement over the complete selected product. Verified
implementation evidence may establish that a composition cannot exhibit behavior
permitted by its published callable ceilings. This does not shrink those ceilings,
alter generic body checking, or make a broad callable satisfy a narrower requirement.
Ordinary calls continue to use the contract and dependency rules above.

A product-level absence claim must retain exact selections, complete entry/call
coverage and independently checked evidence. Opaque or open calls retain their
contract conservatively unless stronger applicable evidence exists. No optional
optimization, provider choice alone, or caller permission can rewrite a public
summary. An actual boundary invocation retains its explicit abstract reach row
even when a silent realization performs no physical I/O. Its requirement identity
remains separately available for provider selection and audit, even with empty reach.

## Static callback reach dependencies

This is the reach row of
[static binder contract dependencies](#static-binder-contract-dependencies).
A static callable invocation contributes the selected operation's reach
dependency automatically. Structural and nominal machine binders use the same
rule. A call such as `S::apply` through `const S: ElementStep<T>` contributes
a projection keyed by that evidence binder, the exact requirement member and
its substitutions. Different members of one conformance retain distinct rows.
Evidence selects an implementation; it does not attach operations to a data type.

Published summaries contain finite unions of service identities, concrete or
[applied](#boundary-services-with-parameters) to generic parameters in scope,
and these static row projections. An omitted requirement clause leaves its projection
open; an authored clause bounds it, including the explicit empty bound. The
selected machine or conformance already determines the row, so applications
supply no additional row argument. No subtraction, lower bounds, Boolean formulas
or arbitrary author-written row expressions are introduced.

A generic body is checked against every permitted selection. An unresolved open
projection cannot fit a finite authored ceiling in that body. A bounded
projection fits when its bound fits. Omitting the enclosing clause publishes the
derived union; an authored ceiling contributes no services to that union.
A closed `for_each<u32, Log>` application whose callback only writes to standard
output fits a caller's `reaches StandardOutput` after substitution. A caller that declares `reaches none` rejects
the same application. The open requirement does not itself grant any service authority.

The compiler derives the dependency structure from the checked call graph. Each
closed application substitutes the selected machines' published contracts into
that structure. It does not inspect a selected opaque body to narrow its promise.
For example, a body calling only `Step` has dependency `reach(Step)`; one also
calling a helper that writes to standard output has `reach(Step) + StandardOutput`. These expressions
describe retained semantic data, not new source syntax. Generic wrappers compose
these dependencies through further ordinary calls and exact substitutions.
Forwarding preserves the originating requirement's open or bounded reach policy.
An opaque selection needs an admitted published row; missing information remains
unresolved and cannot be treated as empty.

Use the ordinary deterministic service normalizer for dependency summaries:
union is associative, commutative, and idempotent, empty is its identity, and
boundary-parent closure applies. Binder identity is structural, not its spelling.
Call reordering or extraction into a private helper with the same net reach must
not change the normalized dependency. Do not prune authored call contributions
using optimizer reachability, proof heuristics, or the current consumer set.

The normalized dependency is part of the exported interface. Retain its open or
finite bound, exact binder/member and requirement identities, substitutions, and
selected contract dependencies for independent checking. A private-helper edit
adding service reach can therefore change an exported interface; this is an
accepted consequence of propagation.
Changed interface identity requires ordinary revalidation, not an automatic
package-version bump or rejection of every caller. A requirement or evaluation
context that cannot admit the new reach rejects; unconstrained callers propagate
it onward. Stale retained summaries cannot authorize the changed application.

The application's specialized row is used by ordinary callers as well as
evaluation admission. A no-reach callback can leave a traversal with empty reach;
a callback that writes to standard output contributes `StandardOutput`. Empty reach alone establishes
none of the other evaluation obligations.

### Static binder contract dependencies

Named decision: `static-binder-contract-dependencies`, ratified 2026-11-07.

A checked generic's published contract is a function of its static callback
binders' published contracts. Check the body once under the requirements'
bounds. For each operational axis, derive a normalized term over exact binder
projections in that axis's algebra together with the body's fixed
contribution. Each application substitutes the selected callbacks' published
contracts into those terms before caller admission. The template must remain
valid for every admitted selection; a favorable selection never rescues an
invalid body. Every term reads only the selection's published contract. A
selected callback's private body, observed behavior, predicted optimizer
target and the current consumer set contribute nothing.

| Axis | Term | Omitted on a checked body | Omitted on a non-boundary requirement | Application receives |
| --- | --- | --- | --- | --- |
| `reaches` | union of fixed services and binder rows | infer | defer to the selection | fixed services plus the selected published rows |
| `suspends`, `blocks` | may-OR and must-AND of fixed contribution and binder modalities | never | never | specialized `Never` / `May` / `Must` modality from fixed contribution and selected published modalities |
| `crashes` | per cause, union of fixed and binder routes, then path-fact disproof (plus must-crash when no normal return exists) | never | never | fixed routes plus selected published routes, disproved routes removed |
| `terminates` | own progress AND binder termination guarantees | terminates | terminates | terminates once every `terminates?` binder dependency is discharged by a terminating selection |
| result relations | proof-only relation per binder, composed along value flow | authored claim or none | the requirement's guarantee bounds it | the selected published relation under the authored claim |
| write frame | union of fixed paths and binder frames applied to their argument places | infer | defer to the selection | fixed paths plus the selected published frame |

One uniform rule governs all four operational axes (`suspends`, `blocks`,
`crashes`, `terminates`): omission always means the safe default (never
suspends, never blocks, never crashes, terminates) across private bodies,
public exports, requirements, generics, and foreign bindings. `?` relaxes an
axis to *might* (`suspends?`, `blocks?`, `crashes? Cause`, `terminates?`), and
bare `suspends`, `blocks`, or `crashes Cause` asserts *guaranteed / must*.
Reach infers on a body and defers on a requirement: a body cannot reach beyond
the authority it holds, and an authored ceiling (`reaches none` or `reaches A`)
remains available for a narrower promise. A
[write frame](dependent_values.md#mutation-frames) infers on a body and defers
on a requirement for the reason reach does, and has no authored form.
Boundary requirements and runtime callable types have no body to infer from and
no static selection to defer to, so they write `reaches` and take the uniform
safe defaults for all other omitted axes; their write frame is the signature's
ceiling.

The axes exchange facts without sharing an algebra. A disproved crash route may
use the facts a preceding callback's requirement establishes; a binder termination premise
is discharged only by a published promise. Each connection is owned by the axis
section it belongs to.

Every term, bound and premise belongs to the enclosing generic machine's
published contract and interface identity. Changing one is an interface change
even when the authored header is unchanged, and dependents revalidate. An
admitted closed application retains its guarantees across that change; a
generic recipe and its published identity may change. Requires retain their
own authored checks. A callback's result guarantee reaches its wrapper only
through an authored claim; see [callback result relations](#callback-result-relations).

The reach and operational sections are rows of this table and retain
their decision names. Crash routes compose in [guarded crashes](#guarded-crashes);
termination premises in
[published guarantees](termination.md#published-guarantees-and-private-witnesses).

### Callback result relations

Named decision: `callback-result-relations`, ratified 2026-11-08. This is the
postcondition row of the table above.

A static callback binder carries a proof-only result relation: the selected
callback's published normal-return guarantee, bounded by the binder's
requirement. A checked normal return of `F(x)` establishes that relation for
the invocation's exact arguments and returned value, and for nothing else. The
relation is evidence on the normal-return path only; it implies no progress,
and a callback that may crash or diverge still supplies it where it does
return. During generic checking the relation is opaque: the body may rely on
the facts the requirement states and on the identity of the values the relation
holds between, never on a property only some selection would publish.

A wrapper publishes a callback's result relation only by authoring the claim.
An `ensures` clause may apply a binder's result relation to exact subjects,
alone or composed with ordinary propositions and mathematical definitions; the
checker discharges the claim from the evidence above or rejects it. Composition
follows value flow, not a union: a result returned unchanged keeps its
relation; two calls chain through the intermediate value; a branch between
callbacks yields a guarded alternative; a discarded result does not transfer
its relation to an unrelated value, though the completed call still establishes
that some related result existed. Ordinary call admission is unchanged:
applying `F` to `F`'s own result needs the second invocation's preconditions
established like any other call. Applying the relation states a proposition;
it does not invoke the callable or compute its result.

Applications substitute the selected callback's published relation. A
specialized wrapper therefore inherits a stronger published guarantee from a
stronger selection, and changing a callback's published contract changes the
specialized wrapper contract under the ordinary dependency rules. Explicit
mathematical relations shared by a requirement and its consumers remain
available for independently designed specifications. The first scope is
immutable arguments and normal returns; mutable arguments follow the existing
storage-version and invalidation rules. No derived relation is exported without
an authored claim.

The projection is spelled `F::ensures(a1, ..., an, r)` on the static binder:
the callback's parameters in declaration order, then the subject standing for
its result. Any in-scope value may fill any position; `result` is the usual
final subject in a forwarder's claim, not a required token. The application is
an ordinary proof-only proposition and composes with other propositions and
named mathematical definitions. The static-selection path `::` keeps the
reference attached to the exact binder and its selected contract; it is not a
field selection, a call, or a first-class value of the unapplied relation, and
it does not introduce a `requires` projection.

```omega
public data Nondecreasing = machine(value: u64) -> u64 ensures result >= value;

public machine forward<const F: Nondecreasing>(x: u64) -> u64
ensures F::ensures(x, result)
{
    F(x)
}
```

The requirement states the least an admitted `F` must guarantee. The wrapper
promises that the selected `F`'s published relation holds between `x` and its
own result, so a selection guaranteeing `result == value + 1` gives this
application that guarantee. A two-call wrapper relates `x` to its result
through the intermediate value using the ordinary
[witness machinery](../proofs/mathematical_bindings.md#witnesses-existence-and-proof-construction);
there is no existential syntax.

### Static callback operational dependencies

Named decision: `static-callback-operational-dependencies`, ratified 2026-11-06.
This is the suspension and blocking row of
[static binder contract dependencies](#static-binder-contract-dependencies).

A checked generic calling a nominal or structural static callback publishes
suspension and blocking dependencies. Service reach follows the static union
rule above; these operational axes retain their separate Boolean bounds. Each
operational axis is a finite Boolean OR of a fixed contribution and exact
callback-binder projections,
bounded by the respective requirement permissions. The compiler derives this
summary from checked calls; there is no authored effect variable or new marker.
Inferred [callable parameter types](generics.md#inferred-callable-parameter-types)
retain the same exact origins and substitutions.

A generic declares `suspends?` and/or `blocks?` whenever its body under the
callback requirements' upper bounds may need them (or bare `suspends`/`blocks`
when every normal path is guaranteed to suspend/block). Those clauses authorize
possibilities; the published dependency summary determines the specialized
`Never` / `May` / `Must` modality for each application. An omitted clause
forbids that behavior for every admitted selection.

Each application substitutes its selected callbacks' available published
contracts into the summary before caller admission. A `Never` callback
contributes `Never` (`{ no }`); a `Must` callback contributes `Must`
(`{ yes }`); a `May` callback contributes `May` (`{ no, yes }`). An independent
potentially suspending call contributes `May` (or `Must` when on every normal
path) regardless of that callback. Blocking follows the same rule
independently. Unknown/opaque selections use their requirement ceilings; a
callback's observed behavior, private body or predicted optimizer target cannot
supply a narrower contract. A fixed published ceiling without an applicable
checked dependency remains conservative.

Check the generic body once against the complete callback requirements: its
authored `suspends`/`suspends?` and `blocks`/`blocks?` markers acknowledge
their upper bounds and its suspending calls occupy the permitted syntactic
positions. Because both `Never` and `Must` are subsets of `May` (`?`), a single
generic body written with `suspends?` serves sync (`Never`), conditional
(`May`), and guaranteed-suspending (`Must`) callbacks without duplication. Do
not re-reject those `?` markers as redundant after specialization narrows the
call to `Never` or `Must`. At a caller with known selections, markers must cover
the specialized envelope under the 3-state lattice. The template
acknowledgement and the instantiated operational envelope are retained
separately through checking and lowering.

Ordinary ownership, access, invariant-window and
outcome checks still apply at the call, including when a selected callback cannot
suspend. A narrower originating callback contract can state that guarantee
directly.

```omega
public data SuspendingTransform = machine(value: u32) -> u32 suspends?;

public machine apply<const F: SuspendingTransform>(value: u32) -> u32
    suspends?
{
    suspends? F(value)
}

public machine local(value: u32) -> u32 {
    value
}

public machine always_yield(value: u32) -> u32 suspends {
    suspends yield_now();
    value
}

public machine example_sync() -> u32 {
    apply::<local>(42)
}

public machine example_async() -> u32 suspends {
    suspends apply::<always_yield>(42)
}
```

This example uses an authored structural callable contract. A nominal slot
additionally requires the selected machine's exact satisfaction edge; inferred
wrapper requirements do not create one.

The body of `apply` acknowledges possible suspension with `suspends?`. Its
summary depends on `F`: `example_sync` substitutes the published non-suspending
`local` (`Never`) and needs no suspension marker; `example_async` substitutes
`always_yield` (`Must`) and may write either `suspends apply::<always_yield>(42)`
or `suspends? apply::<always_yield>(42)`. A selected callback whose published
contract is `suspends?` (`May`) requires `suspends? apply::<Callback>(42)` and
a caller context admitting `suspends?`, even if a particular execution never
parks.

Operational dependency summaries compose through wrapper calls, including
recursive components with an anchored contract, and belong to interface
identity and dependency invalidation. Normalize OR associatively,
commutatively and idempotently; preserve exact requirement identities and
substitutions. Adding a fixed effect or changing a callback contract requires
ordinary revalidation. No current-consumer enumeration or optimizer pruning
changes the published summary. Closed lowering realizes the specialized
envelope, without manufacturing continuation or blocking requirements solely
from the template's wider acknowledgement.

Crash routes and termination premises compose through the same substitution;
see the [per-axis table](#static-binder-contract-dependencies). Preconditions
and resource composition retain their own authored checks. Forwarding a static
callable requirement does not automatically forward a callback's logical
guarantees to its wrapper's callers; a wrapper publishes a callback's
[result relation](#callback-result-relations) only by authoring the claim.

Callable effect rows have no service subtraction, negation, masking, scoped
allowance, or algebraic-effect handlers. Independent product exclusions do not
add those operations. A checked in-memory provider for `Readable` may remove
opaque trust expenditure but cannot erase the abstract service from callers.
Ordinary traits and wrappers cannot hide reach, blocking, or suspension.
Possessing authority cannot bypass a published ceiling, and listing a service
cannot create its required capability.

## Direct synchronous invocation

Named decision: `invokes-entry-ceiling`, ratified 2026-11-10.

`invokes` bounds synchronous entry: before the machine returns, control may
arrive at the named callback or inbound entry, through any number of
intermediate calls. It retains the edges that transitive reach intentionally
forgets. It does not list the services a provider calls to do its work.

```omega
public boundary trait Registrar {
    machine execute<const Callback: Handler::read>() -> u64
        reaches none
        invokes Handler;                  // may run Callback before returning

    machine register<const Callback: Handler::read>()
        reaches none;                     // keeps it; enters nothing
}

public boundary trait Filesystem {
    machine read(file: File, buffer: @mutable [u8], count: u64) -> IoResult
        blocks?
        reaches FilesystemContentRead;    // host calls are the provider's business
}
```

| Edge | Counted by `invokes` |
| --- | --- |
| Call of a callable argument or a statically bound callback | Yes. |
| Call of a stored callable | Yes, on the operation that calls it. |
| Arrival at a binding to an `EnvironmentToProgram` [slot](../build/entry_roots.md#slots), build-bound or runtime-installed | Yes. |
| Call to a `ProgramToProvider` slot, whoever authored its provider | No. It is part of the provider's realization inventory. |
| Storing a callable, or registering a future root | No. Storage is storage; registration creates a root. |
| Scheduled delivery, an interrupt, a new activation | No. It is not synchronous. |

A call to a `ProgramToProvider` slot is not itself an entry. Entry demands
reached through it still propagate: the callee's published `invokes` joins the
caller's, as its reach does. Application code that supplies an ordinary slot is
a service dependency; authorship adds no entry.

A row names a parameter path or a requirement identity. Parameter paths
distinguish separate bindings satisfying the same trait. A requirement
identity names a callback binding that has no parameter path, such as a
previously registered handler. Route and direction decide what a row may name,
not declaration kind.

| Context | Omitted `invokes` | Authored clause |
| --- | --- | --- |
| Checked body, including public APIs | Infer and publish its entries, including forwarding through local helpers. | Bound the derived entries. |
| Bodyless requirement, boundary or not | No synchronous entry. | Bound the entries of every admitted implementation. |
| Runtime callable type | The callable enters nothing further. | Bound the entries the callable may make. |

Omission on a callable type describes the callable, not its holder: a machine
that calls its callable argument has an `invokes` demand on that argument. A
row that no selected provider uses is a broader ceiling, not an error.

A provider's possible calls to `ProgramToProvider` slots are its realization
inventory. A checked body derives it; a native leaf has none. It is retained
with the component's
[outgoing requirements](../build/component_publication.md#selection-and-component-closure)
and is outside the satisfied requirement's interface identity, so a provider
that calls a different host slot changes no portable contract. It remains an
input to artifact dependencies, admission, stack planning and the replacement
envelope.

Composition makes two checks, and neither replaces the other. Every entry
reachable through the selected providers' possible edges fits the calling
requirement's `invokes`. The complete realized graph of possible edges,
inventory included, is acyclic under the rule below. Both rerun when a provider
is replaced. For a native binding the clause, or its omission, is the claim
that [foreign admission](../build/foreign_bindings.md#operational-coherence)
accepts for that exact binding; unknown native behavior is not an empty claim.

Named decision: `applied-provider-cycle-selection`, settled 2026-11-12.
Source checking validates every supplied implementation's body against its
types, ownership, call preconditions, effects and promised guarantees. Generic
implementations satisfy their contracts for every admitted application.
Source checking records the exact call dependencies; a call to a requirement
remains an edge to that requirement, not to every implementation eligible to
satisfy it. This replaces the earlier policy rejecting provider cycles that
only a hypothetical future Build could combine, for generic and nongeneric
providers alike.

Composition resolves each provider-controlled dependency through the actual
selected provider for its exact requirement application and target. The selected
graph retains the complete possible synchronous behavior of the admitted
composition, including helpers, callbacks and native-call envelopes; it is not
a trace of one successful execution. Unavailable or abstract call summaries
remain explicit and conservative, never an empty call set. Requirement and
provider applications retain every relevant static argument: `Stage<1>` and
`Stage<2>` are different slots, not one node keyed only by a declaration name.

For `FirstStage<Phase>` calling `Stage<2>`, the dependency remains
`FirstStage<Phase>::read -> Stage<2>::read` until selected wiring resolves it.
Selecting `FirstStage<1>` for `Stage<1>` and `SecondStage<2>` for `Stage<2>`
yields no provider cycle when the latter returns directly. The eligibility of
`FirstStage<2>` adds no call edge. Selecting that implementation for `Stage<2>`
instead produces a selected self-reentry cycle and rejects under the existing
composition rule, independently of any authored `terminates` promise.

An independently checked library can retain unresolved requirement dependencies
without choosing consumers' providers. Executable composition must resolve its
required supply and check the complete selected closure. Replacement reruns
the affected graph, `invokes`-coverage and existing resource, authority, trust,
stack, lifecycle and admission obligations before accepting the new wiring.
Adding an unused eligible alternative alone does not change another call's
selected target.

Direct calls to exact machines remain concrete edges regardless of Build.
Their recursion follows the ordinary [recursion rules](termination.md#calls-and-productive-loops);
permitted internal tail recursion is not automatically a provider dependency
cycle. An acyclic provider graph alone proves no termination of a provider's
internal algorithm. Every authored or inherited progress promise and retained
provider-dependent premise still needs justification; selection cannot excuse
an invalid body, strengthen an abstract interface, or justify termination
circularly between providers.

No `invokes` clause, present or absent, establishes that an unfinished
invariant is safe to expose. Access, observation and custody checks apply to
every downstream call, entry or not.

An invoked handler retains its exact identity in the synchronous call graph and
contributes its explicit reach and selected concrete operational envelope to the
current invocation; the handler's trait name is not an additional reach member.
Durable registration instead
establishes a future external root; it adds no synchronous edge or handler reach
to registration unless registration also invokes that handler. Root admission
separately checks the concrete envelope. The realized synchronous graph across
component boundaries must be acyclic. A new activation, mailbox, or scheduler
handoff breaks an edge; an extra synchronous wrapper does not. See
[callback registration](../build/private_callbacks.md#registration-and-lifetime).

## Call-site acknowledgements

```omega
ordinary_call();
suspends? may_park();
suspends must_park();
blocks? may_wait();
blocks must_wait();
suspends? blocks? may_do_either();
```

Call-site markers use the same plural spelling and 3-state lattice as machine
headers (`Never = { no }`, `Must = { yes }`, `May = { no, yes }`). Singular
`suspend` and `block` call-site markers are retired.

* **Omitted** (`f()`) requires the callee's specialized envelope to be `Never`.
* **`suspends?` / `blocks?`** (`May`) covers `Never`, `May`, and `Must`
  (conservative acknowledgement: `{ no } ⊆ { no, yes }` and `{ yes } ⊆ { no, yes }`).
* **Bare `suspends` / `blocks`** (`Must`) asserts that the call is guaranteed
  to suspend/block and requires the callee's specialized envelope to be `Must`;
  using bare `suspends` or `blocks` on a `Never` or `May` callee rejects.

In a generic body, use the abstract envelope under its callback requirements;
at a closed application, use the specialized published dependency summary.
Missing or partial acknowledgements reject. Conservative `?` acknowledgements
are permitted without a warning, including after specialization narrows a
callee to `Never` or `Must`. Observing a non-waiting run cannot narrow the
envelope. The two axes are independent: `blocks` / `blocks?` cannot replace a
required `suspends` / `suspends?` or conversely. Combined order is
`suspends[?] blocks[?]`; duplicate or reversed markers reject.

Named decision: `conservative-call-acknowledgements`, ratified 2026-11-06.
Authored markers and the checked envelope remain separate through checking and
lowering. Effects, loans, invariant-window crossings, context admission
and continuation creation follow that envelope, not the presence of extra
markers. Generic bodies still satisfy their callback upper bounds; a synchronous
application cannot excuse an invalid template. Ordinary call-boundary and
invariant obligations remain even when the envelope permits no pause.

Markers acknowledge held borrows, claims, guards, and authority across possible
pauses. They do not force execution to pause, create a task/future, change ABI or
result, change inferred effects, or enter normalized machine identity. Suspension
parks an activation and requires a continuation; blocking retains its stack and
worker. Every possible crossing must preserve its live loans and backing.

Calls and forwarding wrappers also retain their
[synchronization contracts](concurrency.md#retained-protocol-contracts).
Acknowledging blocking or suspension does not discharge the default deadlock
obligation, and an empty service reach establishes no absence of waiting.
An atomic retry protocol may await another participant without either marker;
its synchronization behavior must still be established.

A call written with `suspend`, including a redundant acknowledgement, may occur
only as a complete statement, simple `let` right-hand side, transition subject,
or terminal expression, including a
[terminal machine call in a transition arm](state_contracts.md#terminal-calls-in-transition-arms).
Such an arm acknowledges every required effect, including when its target is a
nested machine. Nesting and later jump/frame-reuse lowering grant no exemption.
A `suspend`-marked call cannot nest inside an argument, operator, aggregate
construction, or condition. A call marked only `block` may nest when its checked
envelope permits no suspension. Keeping a redundant `suspend` reserves a legal
suspension position; it does not promise that live values could survive a later
change to the callee's envelope.

The opt-in [source rewrite](../build/command_line.md#source-rewriting) can remove
unnecessary markers from the checked source context. Formatting or ordinary
compilation does not remove them.

Borrowed arguments and other live loans may cross suspension under ordinary
[loan preservation](../resources/suspension.md#borrows-across-suspension).
Neither a `suspends` ceiling nor an acknowledgement supplies that evidence.
Borrowed/service-related types are not categorically forbidden, and boundary
identity does not exempt them from preservation checks.

Authored generated code and adapters obey these rules. Compiler-synthesized
adapters retain diagnostic/audit acknowledgement metadata without invented
source tokens. A marker cannot bypass an execution context's operational floor:
automatic [cleanup](../../language_guide/chapter_17_drops_and_cleanup.md#select-automatic-cleanup)
and [hermetic semantic evaluation](evaluation.md#invocation-admission) forbid
source suspension and blocking in the checked envelope. A redundant marker alone
does not violate that floor.
Interpreter budget suspension is not a source `suspends` permission.

Starting a task is separate: `TaskRuntime::start<M>` acknowledges only what `start`
may do to the current activation, not what `M` may do in its new activation.
See [Terminal suspension](../terminal-psi/calls_and_outcomes.md#suspension).

## Guarded crashes

By-value parameter names in a declared crash-route guard denote the immutable
[contract inputs](state_contracts.md#contract-inputs-and-working-values), even
when the body reassigns their working bindings. A derived crash-site condition
instead reflects the actual operation and current body facts; coverage must
prove its relationship to the published input-based guard.

Each `crashes?` or `crashes` clause names one cause (`Trap` or `Abort`); its
route guards are alternatives, and an empty route list means `true`.
`crashes? Cause` permits crashing via `Cause` while still allowing normal
return; bare `crashes Cause` asserts that every admitted path crashes via
`Cause` with no normal return (such as `trap()` or `abort()`). Omission
uniformly means no crash routes (`crashes none` is retired). Guards are total
proof expressions. Trapping runtime arithmetic cannot execute inside a guard
to create a route. Fixed machine integers/addresses use proof-integer
embedding; floats use `FloatMeaning`. The body operation creates the crash site
under its compiler-defined denotation.

For each derived site guard `D`, the same-cause published guards `C_i` must satisfy
`D implies OR_i(C_i)`. Across calls, substitute actuals, conjoin current path
facts, and discard disproved routes. Disproving every route removes that cause
at this invocation without changing the published contract. In contrast,
suspension/blocking ceilings are not narrowed by one non-waiting path.

A checked generic calling a static callback composes crash routes per cause
under [static binder contract dependencies](#static-binder-contract-dependencies):
the body's fixed routes together with each binder's routes, mapped through the
call site's actuals. Applications substitute the selected callbacks' published
routes and then apply the disproof above. A requirement that omits `crashes?`
admits only crash-free selections; a requirement stating `crashes? Trap` or
`crashes? Abort` admits selections within that ceiling and contributes the
selected callback's published routes. A wrapper that admits crashing selections
states `crashes? Trap` or `crashes? Abort` (or bare `crashes Cause` when no
normal return exists); the composed term still decides which applications carry
a route.

Only a body inside the same fingerprinted verification unit may supply a local
body summary; otherwise use the published ceiling. Reuse of published judgments
follows [Psi admission](../terminal-psi/product.md#publication-and-separate-consumption).
During interpretation, actual operation checks and installed host permissions
apply independently of a guest's declared ceiling.
A physical check may remain after its semantic route is disproved unless valid
specialization removes it. Crash-frontier lower bounds report definitely live obligations, not
safe survivors or complete external custody. [Crash semantics](../terminal-psi/calls_and_outcomes.md#crash)
owns verification and no-cleanup behavior; restart needs separate containment
and recovery evidence. Process-exit reach and an `Abort` route are independent.

### Recovery and execution domains

A crash clause proves permitted routes, not recovery. Its local frontier is only
a lower bound: caller frames, suspended activations, external storage, devices
and peers may have affected state outside it. An uncontained crash terminates
the complete execution domain; there is no ambient lock-poisoning, survivor or
resumption guarantee.

Continuation needs independent structure: a closed-custody component isolating
all invalidated mutable state, a resource's explicit owner-death/recovery
protocol, or external reset/reconciliation/transactional guarantees. The target
must realize the isolation and restart plan. Restart establishes a fresh
activation, never resumes abandoned computation. Component replacement uses
cooperative drain, coexistence or migration, not hidden asynchronous destruction.

Crashes have explicit no-successor abandonment, not a missing cleanup list.
Recoverable outcomes follow ordinary cleanup-bearing edges. There is no implicit
unwind; any future unwinding or resumable-fault protocol requires explicit graph
edges, cleanup and proof obligations. Graceful shutdown remains ordinary cleanup
followed by its selected exit operation.

The same survivor-contract requirements apply to non-crashing
[process-exit abandonment](process_exit.md#abandonment-and-survivors).
Permission to end a domain cannot waive safety guarantees relied upon by
surviving components. Process exit is a distinct outcome, not an `Abort` route.

## Published identity and installation rows

Deterministic normalizers own published service rows, reach and operational
dependencies, invocation contracts, suspension/blocking ceilings, crash
buckets, and write frames. Proof may discharge legality or enable optimization; it cannot shrink
an authored export, rewrite its guards, or change interface identity.
Specializing a published reach or operational dependency is contract
substitution, not proof-based shrinking of an authored opaque ceiling.
Every [static binder dependency term](#static-binder-contract-dependencies),
including crash routes and termination premises, is part of the enclosing machine's published contract and interface
identity, including normalized subjects, provenance and conditions. A body edit
that changes such a term changes the public contract even when the authored
header is unchanged. Forwarding and specialization preserve or discharge them
by exact substitution. Changed dependencies require ordinary revalidation;
they do not change installation-bound service rows.
Stable syntactic/control-flow normalization is
not heuristic entailment. Exact authored member/keyword spans explain review;
inferred rows and parent closure receive no invented source locations.

An installation-bound requirement uses `reaches <= Bound` for its abstract
service row. Its exact requirement path owns the row. The selected provider's
row must fit the finite bound and replace it throughout the owning installation
closure before admission. This installation rule is distinct from ordinary
[static callback reach dependencies](#static-callback-reach-dependencies).
Ordinary generic exports may carry the open or bounded union dependencies
specified there. Every installed closed application must resolve them to a
finite row before admission; an unresolved variable rejects. No general row
algebra or lower-bound constraints are implied.
The independent `reaches _;` inside a
[transparent refinement](conformances.md#transparent-refinements) constrains its
base requirement under its inherited bound; it does not create another
installation-row declaration form.
[Installed roots](../build/external_roots.md#installation-bound-reach) owns
manifest and lineage requirements; equal rows never establish protocol identity.

Automatic dependency propagation is limited to the axes of the
[per-axis table](#static-binder-contract-dependencies): reach unions,
suspension/blocking OR summaries, crash route unions and termination premises. It introduces neither arbitrary
callback-contract projections nor new source acknowledgement syntax.
No anonymous-machine or lambda surface is accepted.
