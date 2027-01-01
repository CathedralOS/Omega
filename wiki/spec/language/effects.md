# Service reach and operational ceilings

A machine's service reach, direct synchronous invocations, suspension, worker
blocking, and crashes are independent contract axes. Authority lives in
[values](../resources/authority.md), and implementation trust is recorded by
[provider admission](../build/provider_selection.md); neither is an effect row.

## Declarations

Every boolean operational axis uses one 3-state modality across all
declarations (private bodies, exports, traits, generics, and foreign bindings):
**omission** is the safe default, **`?`** relaxes it to *might*, and the **bare
keyword** asserts *guaranteed / must*.

| Clause | Meaning |
| --- | --- |
| `reaches FirstService + SecondService` | Bounds service reach by the named boundary services and their boundary parents. |
| `reaches none` | Explicitly bounds service reach by the empty set. |
| `invokes handler` | May synchronously enter that callback or inbound entry before returning. |
| `suspends?` | May park the current activation (`{ no, yes }`). |
| `suspends` | Guaranteed to park the current activation on every normal path (`{ yes }`). |
| `blocks?` | May occupy its worker while waiting (`{ no, yes }`). |
| `blocks` | Guaranteed to occupy its worker while waiting on every normal path (`{ yes }`). |
| `crashes? Cause` with route guards | May leave without a successor or cleanup under a covered guard. |
| `crashes Cause` with route guards | Guaranteed to leave via `Cause` with no normal return. |
| `terminates?` | May fail to terminate (opts out of the uniform termination default). |

On a machine declaration, omission means never suspends, never blocks, never
crashes, and terminates. There is no `crashes none` or bare `terminates` clause.
A [transparent refinement](conformances.md#transparent-refinements) inherits
omitted axes from the base requirement. Within its member clauses, `suspends
false` and `blocks false` explicitly remove those possibilities.

Boundary traits provide service identities for `reaches`; declaring or calling
one does not implicitly add its own name. Calling a boundary requirement adds
that requirement's explicit reach ceiling plus its boundary parents. Every
boundary-trait machine requirement must write its reach ceiling (`reaches none`
when it permits no services); omitting `crashes?`, `suspends?`, `blocks?`, or
`terminates?` publishes the uniform safe default (never crashes, never suspends,
never blocks, terminates). A memberless service-identity trait has no operation
needing an annotation. Ordinary traits are not service identities. A wake call
may reach a scheduler without suspending, and mutating through ordinary borrows
adds no service identity (its access and write frame follow
[structural access](../terminal-psi/structural_access.md)).

Any checked body—private helpers, exported library APIs, named implementation
members, and application entries—may omit `reaches`, even when calling a
boundary operation directly. The compiler infers its reach from every checked
call and pinned requirement contract. `main` has no special exemption because
no checked body needs an annotation.

An authored `reaches` clause sets an upper bound, not exact equality and not an
additive contribution: the body's complete derived reach must fit the
normalized ceiling. `reaches FirstService + SecondService` allows a body reaching only `FirstService`;
`reaches none` rejects any nonempty derived row; writing the keyword with no
value is malformed. Omitting `reaches` requests inference and differs from
writing an explicit empty ceiling. Reach ignores local mutation, and empty
reach promises neither termination nor freedom from blocking or crashes.

When derived reach exceeds a ceiling, the compiler rejects the call adding the
excess and names that call, the identities its requirement declares, and the
ceiling. Because a boundary call contributes what its requirement declares—not
the called trait's name—a ceiling naming the slot does not cover its operations:

```omega
boundary trait WallClock: ClockOps<NoState> {}     // now: reaches TimeObservation

machine stamp_now(entry: @mutable Entry) reaches WallClock {
    entry.at = WallClock::now(@mutable none);    // Rejected: contributes TimeObservation.
}
```

When a ceiling names the called trait but omits what the call contributes, the
diagnostic points that out and lists the identities to name—here,
`reaches TimeObservation`.

Machine clauses never end with semicolons; the next clause or the body ends the
current one. Bodyless declarations still take one trailing semicolon:
`machine call() reaches none suspends? blocks?;` ends a declaration with three
clauses, while a checked body writes `reaches none suspends? blocks?` directly
before `{ ... }`. Termination follows the same rule. Nested callable
requirements use the same
[header delimiters](state_contracts.md#machine-header-delimiters) with no
semicolons between clauses.

Boundary requirements publish their explicit ceilings, giving one stable
contract across checked, opaque, and foreign providers. Opaque supplies inherit
their requirement's admitted contract rather than an inferred native summary,
so realizers need not repeat the clause; a selected implementation must still
fit every requirement ceiling even when its own clause is omitted. Foreign
boundary authors declare what services the operation can reach—for example, a
Windows binding for `kernel32.dll!RemoveDirectoryW` declares
`reaches |authority|::FilesystemNamespaceMutation` (with `authority` bound to
`{omega}/language/core/authority/filesystem_authority.omg`), and callers inherit that
reach normally. Writing `reaches none` for a foreign routine that removes a
directory is a false contract that lets callers pass source checks while
mutating the filesystem; the
[package audit](../packages/review.md#complete-checked-findings) surfaces both
the authored promise and the selected foreign binding.

Foreign and assumed supplies keep their own trust admission and physical
authority classifications. Pure arithmetic may select a boundary provider
without acquiring an arithmetic service reach. Reach declarations and
propagation grant neither capability nor provider authority. Negation and
Boolean row restrictions are outside this contract, and an empty ceiling is
just a zero-member bound—not a separate purity or authority system. The
compiler always publishes a checked reach summary whether or not the author
wrote a clause; an explicit ceiling may stay wider than its body, and review
records the declared ceiling and derived reach separately. Manifest admission
and `Build::audit_service` read those checked records regardless of whether the
body was annotated.

### Boundary services with parameters

Each application of a parameterized boundary trait is its own service identity,
and a reach row names that application using normal generic argument and scope
rules (like `Id` bound by `Sensor` below). Published generic contracts keep
symbolic arguments and substitute them at application:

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

The applied form has the same meaning everywhere—checked bodies, trait or
boundary requirements, and callable contracts. A bare parameterized trait name
never means "every application": `reaches Sensor` rejects and the diagnostic
points to the applied form. Rows may union applications, such as
`reaches Sensor<17u64> + Sensor<29u64>`. The normalized authored ceiling is
published even when derived reach is narrower (derived reach is stored
separately), and normalization deduplicates applications and adds boundary
parents.

Calling a boundary operation adds its requirement's declared reach after
substitution and normalization, not the owning service application by default:
`read` above contributes `Sensor<Id>` only because its row names it. A slot can
therefore vary per application while reaching nothing—calling
`Reading<17u64>::total()` on a `reaches none` requirement adds no service, so
callers need not name `Reading` (though a wider ceiling naming it is still
valid). When multiple slots perform the same kind of effect, their requirements
name a shared memberless label like `boundary trait SensorRead {}` with
`reaches SensorRead` so callers bound the effect without enumerating slots.

Boundary-parent closure substitutes the child's arguments into its declared
boundary parents and closes transitively. For
`boundary trait Child<const Id: u64>: Parent<0u64>`, reaching `Child<17u64>`
also reaches `Parent<0u64>`, not `Parent<17u64>`; `Child<Id>: Parent<Id>` gives
`Parent<17u64>`. Ordinary trait parents add no service identity. `invokes`
resolves applied entries the same way, keeping entry semantics with no parent
closure.

### Deferred requirement reach

Omitting `reaches` on a bodyless non-boundary requirement defers to the selected
implementation's published reach, leaving a row dependency on the generic until
selection. This applies to structural machine requirements, nominal machine
requirements, and members called through conformance evidence binders.

| Context | Omitted `reaches` | Authored clause |
| --- | --- | --- |
| [Transparent equation](../proofs/mathematical_bindings.md#purity-and-contracts) | Require empty reach. | Only `reaches none` is permitted. |
| Checked braced body, including public APIs | Infer from checked calls. | Bound the derived reach. |
| Bodyless non-boundary requirement | Open: defer to the selected implementation's published reach. | Bound admitted implementations; `reaches none` requires empty reach. |
| Boundary requirement | Reject the open contract. | Publish a stable ceiling across providers. |
| Runtime callable type | Reject the open contract. | Publish a fixed finite ceiling; `reaches none` states empty reach. |

Every public machine publishes its checked summary, including unresolved static
dependencies on generic interfaces. A requirement needing service-free behavior
must write `reaches none`; pure current implementations cannot supply that
guarantee to an open generic body. Omitting `reaches` affects only service
reach—callable shapes and all other axes keep their rules. Originating
requirements add no `reaches _` syntax;
[transparent refinements](conformances.md#transparent-refinements) keep their
inherited constraints.

### Open callable contracts

Callable types, trait members, and machine-shaped logical hypotheses use the
following defaults for omitted clauses (matching the
[operational modality rules](#declarations)):

| Omitted clause | Meaning in a callable contract |
| --- | --- |
| `reaches` | Reach is open. A static selection supplies its published reach. |
| `crashes` | No crash routes. Use `crashes? Cause` to permit a possible crash of that cause. |
| `suspends`, `blocks` | The call can neither suspend nor block. |
| `invokes` | Enters no callback or inbound [entry](#direct-synchronous-invocation). |
| `terminates` | Termination is guaranteed. Use `terminates?` when the provider may fail to terminate. |

Static callback requirements may leave reach open and substitute the selected
operation's published reach at each application. Boundary requirements must
state a reach ceiling every provider meets, and runtime callable types must
state a finite reach ceiling everywhere (fields, parameters, results, locals,
container elements)—write `reaches none` for empty reach.

A transparent alias may name an open contract; the compiler expands it at each
use and rejects a missing `reaches` clause where a closed contract is required.
A statically known selection can fill a closed destination when it passes
[contract refinement](machines.md#substitution).

```omega
data ClearCounter = machine(counter: @mutable Counter) reaches none;
data CounterValue = machine(counter: @Counter) -> u64 reaches none;

data CounterOps {
    clear: ClearCounter;
    value: CounterValue;
}
```

Checked machine bodies infer reach and obey the same operational defaults as
callable contracts.

### Implementation boundaries and capability identities

An OS-specific provider interface is not automatically a service effect. Both
Windows and POSIX read requirements can explicitly reach core's
`FilesystemContentRead` (and writes `FilesystemContentWrite`), so their family
trait names enter a row only when explicitly listed—never just because provider
selection uses them. Portable helpers propagate those declared rows.

For the standard [console](../build/platform_services.md#standard-streams),
`Console::write_line` reaches `StandardOutput` and `Console::read_line` reaches
`StandardInput`, letting write-only callers exclude input even through the same
provider trait.

[Network reach](../build/platform_services.md#network-reach) shares one core
parent, `Network`: sending a datagram to a caller-chosen destination reaches
`NetworkInitiateContact` and `NetworkSend`, while sending on a connected stream
reaches `NetworkSend`; both include `Network`.

Packages can define their own boundary-trait identities and name them in rows,
including the containing trait itself:

```omega
boundary trait MotorControl {
    machine set_speed(speed: u32)
        reaches MotorControl;
}
```

A boundary trait used purely as a service identity needs no callable members;
naming it in a row creates neither a provider-selection demand nor a `Binding`
value. Actual boundary calls still need a selected provider and authority. All
service identities propagate identically whether or not
[package audit policy](../packages/review.md#critical-service-audit-policy)
marks them critical; audit registration affects presentation and acceptance,
never reach, inheritance, authority, or attenuation.

Suspension, blocking, crashes, and termination keep one uniform safe default
everywhere: omitted means never suspends, never blocks, never crashes, and
terminates. `?` relaxes an axis to *might* (`suspends?`, `blocks?`,
`crashes? Cause`, `terminates?`), while bare `suspends`, `blocks`, or
`crashes Cause` asserts *guaranteed / must*. Boundary requirements and runtime
callable types must still write `reaches` under
[open callable contracts](#open-callable-contracts) and take safe defaults for
omitted axes. Checked bodies infer reach: a body cannot exceed the authority it
holds, admission policy and
[build-level behavior exclusions](../build/behavior_exclusions.md#two-independent-checks)
control service use, and an authored `reaches` ceiling remains available for a
tighter promise. A public generic admitting a suspending, blocking, or crashing
callback declares that ceiling, while its published
[dependency terms](#static-binder-contract-dependencies) separately record
which static selections contribute each possibility.

May-ceilings permit behavior without promising it happens.
[`terminates`](termination.md) has the opposite polarity—a positive progress
promise under pinned premises, not an effect—and proves neither fairness,
eventual wakeup, deadlines, nor starvation freedom. Omitting suspension or
blocking proves only that negative guarantee, not progress. Recoverable
failure and cancellation use result sums, not `fails` clauses. Resource
capacity uses explicit capabilities and dependent contracts, not a `budget` or
quantitative service member.

## Declassification

The [secret core module](secret_data.md#explicit-release) defines the memberless
boundary trait `Declassification`. Each admitted `declassify` contributes this
exact reach identity. The compiler records the contribution before erasure
and optimization. Ordinary inference, explicit ceilings, static callback
substitution and transitive publication apply. A `reaches none` caller cannot
release a secret directly or through a helper. Merely processing protected
values contributes no such reach.

Listing this service adds no runtime authority or provider. Checked code
needs the explicit operation to release a scalar. An opaque requirement
that permits release must include the service in its ceiling. A foreign
call also keeps its [ordinary reach](#native-images-and-foreign-calls).

## Unsafe reach

`Unsafe` is a memberless boundary parent of `RawMemoryRead`, `RawMemoryWrite`,
`BorrowMutabilityUpgrade`, and `ForeignCodeExecution`. Normal reach closure
reports each atom along with `Unsafe`. Admission and diagnostics follow the
[native borrow contract](../resources/native_borrows.md#build-admission-and-diagnostics).

## Native images and foreign calls

Core defines `NativeImageLoad` in
`{omega}/language/core/authority/native_execution_authority.omg` and
`ForeignCodeExecution` in `{omega}/language/core/memory/unsafe.omg`. `NativeImageLoad`
covers loading a native executable image into the running process or execution
environment; `ForeignCodeExecution` covers entering an implementation across a
foreign boundary. Declare the union of everything the interface permits,
including initializers. Both propagate through helpers and appear in the reach
report; `ForeignCodeExecution` also pulls in its parent `Unsafe`, while loading
alone does not. Entering independently supplied native bytes crosses the
foreign boundary even if an embedded Omega compiler generated them from checked
source.

| Operation | Reach from loading or entering code |
| --- | --- |
| Read a component file into a byte buffer | Neither. The filesystem read has its own reach. |
| Place an image without entering foreign code or running a foreign initializer | `NativeImageLoad`. A later entry into independently supplied native code contributes its own reach. |
| Call an already-loaded foreign SDK routine | `ForeignCodeExecution + Unsafe`, plus the routine's other declared services. |
| Load a library through an operation that may run a foreign initializer | `NativeImageLoad + ForeignCodeExecution + Unsafe`, even if a particular image has no initializer. |

Allocating non-executable storage carries only its allocator's reach.
Installing a native image reports `NativeImageLoad` even if implemented via
lower-level operations, and backings calling a foreign SDK also report that
foreign call. Moving or replacing an already-loaded provider adds neither reach
on its own; calling its projected operation keeps that operation's reach, and
cleanup keeps its own effects. The receiver enforces
[executable installation](../build/executable_installation.md), and replacing
an [owned provider](../build/component_publication.md#owned-runtime-providers)
requires exclusive access.

## Program launch reach

Core declares the memberless boundary trait `ProgramLaunch`. Any operation that
can request executing a program—spawning a new process, replacing the current
program, or sending a typed launch request—reports `ProgramLaunch`. Providers
may implement that request over IPC; ordinary message transport keeps its own
reach because sending a message makes no contract about an independent
receiver's actions. Loading a library into the current program and exiting a
process keep their own identities. The [Build launcher](../build/program_launch.md)
grants executable launch authority.

## Process-exit reach

Core's [ProcessExit requirement](process_exit.md) declares `reaches ProcessExit`,
which propagates through conservative ceilings like any other service. The
ceiling permits exit, while actual execution still needs domain-bound
capability authority; console I/O, importing core, and selecting a provider
grant neither.

The exit requirement defines a non-crashing terminal transfer with no normal
result or successor. A helper that may exit keeps its normal continuation when
it returns; reach alone promises neither a guaranteed exit nor a guarded
return. `terminates` independently rules out divergence under its premises
without authorizing an endpoint. No completion keyword or second effect row is
added.

## Recoverable outcomes and strict use

Recoverable failure is an ordinary result sum, not a separate control-flow
mechanism or error type. Exhaustive transitions handle its cases, exposing each
payload and its facts only in its own arm, and `requires`/`ensures` pass those
facts across calls. Host boundaries use the same model and state which
resources stay valid per outcome; out-parameter results are an ABI detail, not
a source result form.

Callers cannot silently drop a non-Unit call result. Explicit discard uses
`_ = call();` subject to normal ownership and disposition rules, so `_ =` never
erases linear custody. A call proved to have
[no normal return](state_contracts.md#published-no-return) produces no result
to discard, needs no `_ =`, and owes no disposition. Failure propagation is an
explicit checked edge returning the caller's outcome—there is no `?` operator
or `fails` clause.

Unproved obligations reject: prover incompleteness never fabricates an error
result or authorizes a trap or abort. Checked failure-returning operations and
selected Trapping operations have their own contracts and admission, with no
implicit `expect`/`unwrap` escape from proofs. Failure cases proved unreachable
need no executable arm under exhaustive transition checking.

## Normalization and composition

Every authored service resolves to its exact boundary-trait identity. Semantic
rows form a deterministic, idempotent set union closed under boundary parents
and direct invocations:

```text
Row + Row = Row
Row + empty = Row
parents(Row) subset-of normalize(Row)
```

If `Filesystem` inherits `Readable`, reaching `Filesystem` also reaches
`Readable`. Duplicate source entries keep their provenance without adding
semantic duplicates, and Omega has no ranking or name-based service discovery.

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

Under the 3-state lattice (`Never = { no }`, `Must = { yes }`,
`May = { no, yes }`), both `Never` (omitted) and `Must` (bare) satisfy `May`
(`?`), while `Never` accepts only `Never` and `Must` accepts only `Must`. On a
checked body, `May` holds if any reachable call may suspend/block, and `Must`
holds if every path from entry to normal return hits at least one `Must`
suspending/blocking call.

Reach derivation computes conservative fixed points across recursive
checked-call components, transitively including private helpers. Imported
checked machines supply published summaries without exposing private bodies.
Boundary calls and dynamic calls without narrower evidence use their pinned
requirement ceilings rather than a narrower provider chosen later by Build or
at runtime; checked machine-value construction instead keeps the selected
implementation's checked contract as described below. Static generic calls use
the dependency rule below. Service unions and suspension/blocking modalities
stay independent, operational acknowledgements use the retained call envelope,
and every checked helper along a path propagates its obligations.

### Known dynamic selections

When checking proves which machine a callable value holds, calls through it use
that machine's retained checked operational contract instead of the callable
type's wider bound—so a known in-memory reader adds neither filesystem reach
nor suspension even when the callable type allows both. Construction,
forwarding, and storage preserve that evidence. Joins union possible demands
and intersect guarantees, with unknown branches falling back to the requirement
ceiling.

Narrowing relies solely on an available checked contract—never private-body
inspection or optimizer prediction—and never shrinks a public or annotated
callable ceiling. Substituting a published static-callback dependency is normal
contract application, not ceiling shrinking. A reusable body accepting an
unknown machine value must check for every fitting selection; it may publish
dependencies on the input's envelope, never assume one current caller's
harmless choice. Narrower applications require a narrower authored requirement
or retained checked specialization/dependency, not the current caller set.

This follows
[runtime callable envelopes](../terminal-psi/dynamic_dispatch.md#source-eligibility-and-operational-envelopes),
changes neither Build-selected boundary requirements nor their admission, and
grants no runtime authority. Missing selection evidence falls back to the
requirement contract, never a guessed body.

### Selected-product exclusions

[Build-level behavior exclusions](../build/behavior_exclusions.md) add an
independent admission gate over the complete selected product. Verified
implementation evidence may prove a composition cannot exhibit behavior allowed
by its published callable ceilings, without shrinking those ceilings, altering
generic body checking, or letting a broad callable satisfy a narrower
requirement. Ordinary calls still follow the rules above.

Product-level absence claims require exact selections, full entry/call
coverage, and independently checked evidence; opaque or open calls stay
conservative unless stronger applicable evidence exists. Neither optimizations,
provider choices alone, nor caller permissions can rewrite a public summary.
Every boundary call keeps its abstract reach row even if a silent provider does
no physical I/O, and its requirement identity remains available for provider
selection and audit even with empty reach.

## Static callback reach dependencies

This section specifies the reach row of
[static binder contract dependencies](#static-binder-contract-dependencies).
Calling a structural or nominal static callable automatically contributes a
reach dependency keyed by its binder, exact requirement member, and
substitutions (for example, `Step::apply` through `const Step: ElementStep<Element>`).
Separate members of one conformance keep distinct rows; evidence selects an
implementation rather than attaching code to data.

Published summaries contain finite unions of service identities—concrete or
[applied](#boundary-services-with-parameters) to generic parameters in scope—
plus these static row projections. Omitting the requirement's `reaches` clause
leaves the projection open; authoring one bounds it (including `reaches none`).
Because the selected machine or conformance fixes the row, applications take no
extra row argument, and Omega adds no subtraction, lower bounds, Boolean
formulas, or author-written row expressions.

Generic bodies check against every permitted selection: an open projection
cannot fit a finite authored ceiling in the body, while a bounded projection
fits if its bound fits. Omitting the enclosing clause publishes the derived
union; an authored ceiling adds no services to it. A closed
`for_each<u32, Log>` whose callback writes standard output fits a caller with
`reaches StandardOutput` after substitution and rejects under `reaches none`.
An open requirement never grants service authority.

The compiler derives dependencies from the checked call graph and substitutes
selected published contracts at each closed application without inspecting
opaque bodies. Calling only `Step` yields `reach(Step)`; also calling a
standard-output helper yields `reach(Step) + StandardOutput` (semantic data,
not source syntax). Generic wrappers compose dependencies through ordinary
calls and substitutions, preserving open or bounded policy. Opaque selections
require an admitted published row; missing rows stay unresolved rather than
defaulting to empty.

Dependency summaries use the same deterministic service normalizer
(associative, commutative, idempotent union with empty identity and
boundary-parent closure), keyed by structural binder identity rather than
spelling. Reordering calls or extracting private helpers with the same net
reach must not change the normalized dependency, and optimizer reachability,
proof heuristics, or current consumers must never prune call contributions.

The normalized dependency belongs to the exported interface, preserving open or
finite bounds, binder/member and requirement identities, substitutions, and
contract dependencies for independent checking. Adding service reach in a
private helper can therefore alter an exported interface; dependents revalidate
without forcing an automatic version bump or rejecting every caller—contexts
that cannot admit the new reach reject, unconstrained callers propagate it, and
stale summaries cannot authorize the changed application.

Both ordinary callers and evaluation admission use the specialized row: a
no-reach callback leaves a traversal with empty reach, while a standard-output
callback adds `StandardOutput`. Empty reach alone discharges no other
evaluation obligation.

### Static binder contract dependencies

A checked generic's published contract is a function of its static callback
binders' published contracts. The checker verifies the body once under the
requirements' bounds, derives a normalized dependency term per axis from the
body's fixed contribution and exact binder projections, and substitutes the
selected callbacks' published contracts at each application before caller
admission. The template must check for every admitted selection—a harmless
selection never rescues a broken body. Terms read only published contracts,
never private bodies, observed runs, predicted optimizer targets, or current
consumers.

| Axis | Term | Omitted on a checked body | Omitted on a non-boundary requirement | Application receives |
| --- | --- | --- | --- | --- |
| `reaches` | union of fixed services and binder rows | infer | defer to the selection | fixed services plus the selected published rows |
| `suspends`, `blocks` | may-OR and must-AND of fixed contribution and binder modalities | never | never | specialized `Never` / `May` / `Must` modality from fixed contribution and selected published modalities |
| `crashes` | per cause, union of fixed and binder routes, then path-fact disproof (plus must-crash when no normal return exists) | never | never | fixed routes plus selected published routes, disproved routes removed |
| `terminates` | own progress AND binder termination guarantees | terminates | terminates | terminates once every `terminates?` binder dependency is discharged by a terminating selection |
| result relations | proof-only relation per binder, composed along value flow | authored claim or none | the requirement's guarantee bounds it | the selected published relation under the authored claim |
| write frame | union of fixed paths and binder frames applied to their argument places | infer | defer to the selection | fixed paths plus the selected published frame |

All four operational axes (`suspends`, `blocks`, `crashes`, `terminates`) obey
one rule everywhere: omission means the safe default (never suspends, never
blocks, never crashes, terminates), `?` relaxes to *might* (`suspends?`,
`blocks?`, `crashes? Cause`, `terminates?`), and bare `suspends`, `blocks`, or
`crashes Cause` asserts *guaranteed / must*. Reach infers on bodies and defers
on requirements (a body cannot exceed its held authority, and `reaches none` or
`reaches Service` can state a narrower bound). [Write frames](dependent_values.md#mutation-frames)
infer on bodies and defer on requirements for the same reason, with no authored
form. Boundary requirements and runtime callable types have no body to infer
from and no static selection to defer to, so they write `reaches`, take safe
defaults for other omitted axes, and use the signature's ceiling as their write
frame.

Axes share facts without sharing algebras: crash-route disproof may use facts
from a preceding callback's requirement, and a binder termination premise is
discharged only by a published promise. Each axis section owns its links.

Every term, bound, and premise is part of the generic machine's published
contract and interface identity: changing one changes the interface even if the
header looks identical, triggering dependent revalidation. Closed admitted
applications keep their guarantees across that change, while the generic recipe
and its published identity may change. `requires` clauses keep their authored
checks, and callback result guarantees reach wrapper callers only through
authored [callback result relations](#callback-result-relations).

Reach and operational dependencies are detailed in the surrounding sections;
crash routes compose in [guarded crashes](#guarded-crashes), and termination
premises compose in
[published guarantees](termination.md#published-guarantees-and-private-witnesses).

### Boundary static-callback delegation

Because a `boundary trait` requirement has no
body for the checker to derive dependencies from, it never infers operational
dependencies from a static callback binder. Instead, a generic boundary
requirement may explicitly delegate any of the four relaxed (`?`) operational
axes to one or more in-scope static callback binders:

| Clause | Specialized meaning |
| --- | --- |
| `suspends? from A` / `suspends? from A + B` | May suspend iff any named selected callback may suspend; otherwise never suspends. |
| `blocks? from A` / `blocks? from A + B` | May block iff any named selected callback may block; otherwise never blocks. |
| `terminates? from A` / `terminates? from A + B` | Terminates once every named selected callback terminates; otherwise remains `terminates?`. |
| `crashes? Cause from A` | Contributes `Cause` (unconditionally `true`) iff `A` publishes any `Cause` route; contributes nothing if `A` cannot crash with `Cause`. |
| `crashes? Cause from A(arg1, ...)` | Substitutes `arg1, ...` into `A`'s published `Cause` guards in the boundary's scalar parameter scope, falling back conservatively to `true` if any guard is `true` or cannot be expressed as a declaration-local scalar predicate. |

Independent fixed `crashes? Cause` clauses on the same boundary declaration
union with any delegated `crashes? Cause from ...` clauses for that cause
(leaving, for example, a scheduler's own `crashes? Trap` alongside
`crashes? Abort from Target`). Bare `Must` clauses (`suspends`, `blocks`,
`crashes Cause`), checked bodies, ordinary trait requirements, and runtime
callable types do not accept `from` delegation.

Every provider implementing a delegated `boundary trait` requirement must honor
the specialized bound for every admitted callback selection—it may not
introduce independent suspension, blocking, divergence, or crashes outside the
union of the boundary's fixed clauses and the delegated callback's published
contract, and for mapped `from A(arg1, ...)` it must invoke `A` with arguments
whose crash routes are implied by `A`'s guards on `arg1, ...`. Host adapters
enforce the specialized routes at runtime under
[boundary crash contracts](../terminal-psi/boundary_calls.md#boundary-crash-contracts).
When a checked generic machine forwards its static callback binder into a
delegated boundary call, the forwarded binder dependency composes with the
wrapper's own [static binder contract dependencies](#static-binder-contract-dependencies).

### Callback result relations

Each static callback binder carries a proof-only result relation: the selected
callback's published normal-return guarantee, bounded by the binder's
requirement. A normal return from `Callback(input)` proves that relation for that exact
call's arguments and result, and nothing else—it applies only on normal-return
paths, promises no progress, and still holds on normal returns of callbacks
that might crash or diverge. Inside the generic body, the relation is opaque:
the body may rely on the requirement's facts and value identity, never on a
property published by only some selections.

A wrapper exports a callback's result relation only by authoring the claim in
`ensures`, applied to exact subjects alone or composed with propositions and
mathematical definitions; the checker proves it from call evidence or rejects.
Composition follows value flow, not union: returning a result unchanged keeps
its relation; sequential calls chain through the intermediate value; branching
produces a guarded alternative; discarding a result transfers no relation to
unrelated values (though the call still proves some related result existed).
Call admission is unchanged—passing `Callback`'s result back into `Callback` still proves the
second call's preconditions. Applying the relation states a proposition without
calling the machine.

Applications substitute the selected callback's published relation, so stronger
selections give specialized wrappers stronger guarantees and contract edits
propagate through normal dependencies. Shared mathematical relations remain
available for independently authored specs. Result relations cover immutable
arguments and normal returns (mutable arguments follow normal storage-version
and invalidation rules), and no derived relation is exported unauthored.

Spell the projection `Callback::ensures(first_input, ..., last_input, output)` on the static binder: the
callback's parameters in declaration order followed by the result subject (any
in-scope value fits any slot; `result` is conventional, not mandatory). It is a
normal proof-only proposition composable with other propositions and
mathematical definitions. The `::` path ties it to the binder's selected
contract—it is not field access, a call, or a first-class unapplied relation,
and introduces no `requires` projection.

```omega
public data Nondecreasing = machine(value: u64) -> u64 ensures result >= value;

public machine forward<const Transform: Nondecreasing>(input: u64) -> u64
ensures Transform::ensures(input, result)
{
    Transform(input)
}
```

The requirement sets the minimum any `Transform` must guarantee, and `forward` promises
the selected `Transform`'s published relation between `input` and `result`—so a callback
guaranteeing `result == value + 1` gives `forward` that stronger guarantee. A
two-call wrapper links `input` to its result via the intermediate value using
ordinary [witness machinery](../proofs/mathematical_bindings.md#witnesses-existence-and-proof-construction),
with no existential syntax.

### Static callback operational dependencies

A checked generic calling a nominal or structural static callback publishes
suspension and blocking dependencies separately from reach. Each axis is a
finite Boolean OR of a fixed contribution and exact binder projections bounded
by the requirement permissions, derived from checked calls with no effect
variables or extra markers. Inferred
[callable parameter types](generics.md#inferred-callable-parameter-types) keep
the same exact origins and substitutions.

A generic writes `suspends?` and/or `blocks?` whenever its body may need them
under its callback bounds (or bare `suspends`/`blocks` when every normal path
must suspend/block). Those clauses authorize the possibilities, while the
published dependency summary computes the specialized `Never` / `May` / `Must`
modality per application. Omitting a clause forbids that behavior for every
admitted selection.

Each application substitutes selected published contracts before caller
admission: `Never` (`{ no }`), `Must` (`{ yes }`), or `May` (`{ no, yes }`). An
independent potentially suspending call still contributes `May` (or `Must` if
on every normal path) regardless of the callback; blocking works identically
and independently. Unknown or opaque selections use their requirement ceilings—
observed behavior, private bodies, and predicted optimizer targets never narrow
a contract, and fixed ceilings without an applicable dependency stay
conservative.

Check the generic body once against its full callback requirements so its
authored `suspends`/`suspends?` and `blocks`/`blocks?` markers match those
upper bounds and suspending calls sit in legal syntactic positions. Because
`Never` and `Must` both fit `May` (`?`), one body using `suspends?` serves sync
(`Never`), conditional (`May`), and always-suspending (`Must`) callbacks
without duplication; do not reject `?` markers as redundant after
specialization narrows them. Callers with known selections must cover the
specialized envelope under the 3-state lattice, and checking and lowering store
the template acknowledgement separately from the instantiated envelope.

Normal ownership, access, invariant-window, and outcome checks still run at the
call even when the chosen callback cannot suspend; a narrower callback contract
can state that guarantee directly.

```omega
public data SuspendingTransform = machine(value: u32) -> u32 suspends?;

public machine apply<const Transform: SuspendingTransform>(value: u32) -> u32
    suspends?
{
    suspends? Transform(value)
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

This example uses a structural callable contract; a nominal slot also requires
the selected machine's satisfaction edge (which inferred wrapper requirements
never invent).

`apply` acknowledges possible suspension with `suspends?` and depends on `Transform`:
`example_sync` substitutes non-suspending `local` (`Never`) and needs no
marker, while `example_async` substitutes `always_yield` (`Must`) and may write
`suspends apply::<always_yield>(42)` or `suspends? apply::<always_yield>(42)`.
A callback published as `suspends?` (`May`) requires
`suspends? apply::<Callback>(42)` inside a caller admitting `suspends?`, even
if a particular run never parks.

Operational dependencies compose through wrappers (including anchored recursive
components) and belong to interface identity and invalidation. Normalize OR
associatively, commutatively, and idempotently while keeping exact requirement
identities and substitutions. Adding a fixed effect or changing a callback
contract triggers revalidation; consumer enumeration and optimizer pruning
never change the published summary. Closed lowering realizes the specialized
envelope without inventing continuation or blocking requirements from the
template's wider acknowledgement.

Crash routes and termination premises substitute the same way (see the
[per-axis table](#static-binder-contract-dependencies)); preconditions and
resource composition keep authored checks. Forwarding a static callback never
auto-exports its logical guarantees—publish a
[result relation](#callback-result-relations) explicitly instead.

Callable effect rows have no subtraction, negation, masking, scoped allowance,
or algebraic-effect handlers, and product exclusions add none. A checked
in-memory `Readable` provider removes opaque trust without erasing `Readable`
from callers; ordinary traits and wrappers cannot hide reach, blocking, or
suspension. Holding authority never bypasses a ceiling, and listing a service
never creates its capability.

## Direct synchronous invocation

`invokes` bounds synchronous re-entry: before the machine returns, control may
reach the named callback or inbound entry through any chain of calls. It keeps
the inbound edges transitive reach ignores, without listing services a provider
calls to do its own work.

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

Calling a `ProgramToProvider` slot is not an entry itself, though entry demands
reachable through it still propagate into the caller's `invokes` just as reach
does. Application code supplying an ordinary slot is a service dependency;
authorship creates no entry.

Rows name parameter paths (to distinguish separate bindings of one trait) or
requirement identities (for callback bindings with no parameter path, such as
registered handlers). Route and direction—not declaration kind—decide what a
row may name.

| Context | Omitted `invokes` | Authored clause |
| --- | --- | --- |
| Checked body, including public APIs | Infer and publish its entries, including forwarding through local helpers. | Bound the derived entries. |
| Bodyless requirement, boundary or not | No synchronous entry. | Bound the entries of every admitted implementation. |
| Runtime callable type | The callable enters nothing further. | Bound the entries the callable may make. |

Omission on a callable type describes the callable, not its caller: a machine
invoking its callable argument still carries an `invokes` demand on that
argument. A ceiling entry unused by selected providers is simply conservative,
not an error.

A provider's possible calls to `ProgramToProvider` slots form its realization
inventory (derived for checked bodies, empty for native leaves), stored with
the component's
[outgoing requirements](../build/component_publication.md#selection-and-component-closure).
Because it sits outside the satisfied requirement's interface identity, calling
a different host slot leaves portable contracts unchanged while still feeding
artifact dependencies, admission, stack planning, and replacement envelopes.

Composition runs two independent checks—and reruns both on provider
replacement: every entry reachable through selected providers fits the calling
requirement's `invokes`, and the full realized call graph (including inventory)
is acyclic under the rule below. For native bindings, the clause or its
omission is the claim accepted by
[foreign admission](../build/foreign_bindings.md#operational-coherence);
unknown native behavior is never an empty claim.

Source checking validates each implementation body against its types, ownership,
preconditions, effects, and guarantees (with generic bodies checked for every
admitted application) and records calls to requirements as edges to those
requirements—never to every eligible implementation. Cycle checking applies to
actual selected wirings rather than hypothetical Build combinations, for both
generic and nongeneric providers.

Composition resolves each provider dependency through the provider actually
selected for that exact requirement application and target. The selected graph
models all possible synchronous edges of the composition (including helpers,
callbacks, and native envelopes, not one execution trace), keeping unavailable
or abstract summaries explicit and conservative. Applications retain all static
arguments: `Stage<1>` and `Stage<2>` are separate slots, not one node keyed by
name.

For `FirstStage<Phase>` calling `Stage<2>`, the edge stays
`FirstStage<Phase>::read -> Stage<2>::read` until wiring resolves it. Choosing
`FirstStage<1>` for `Stage<1>` and `SecondStage<2>` for `Stage<2>` creates no
cycle when `SecondStage<2>` returns directly—the mere eligibility of
`FirstStage<2>` adds no edge—whereas selecting `FirstStage<2>` for `Stage<2>`
creates a self-reentry cycle and rejects regardless of any `terminates` claim.

Libraries may leave requirement dependencies unresolved; executable composition
must resolve supply and verify the complete closure. Replacement rechecks the
affected graph, `invokes` coverage, and all resource, authority, trust, stack,
lifecycle, and admission obligations; adding an unused eligible provider never
alters another call's target.

Direct calls to concrete machines stay concrete edges regardless of Build and
obey ordinary [recursion rules](termination.md#calls-and-productive-loops), so
internal tail recursion is not a provider cycle. Conversely, an acyclic
provider graph proves nothing about a provider's internal termination: every
progress promise and provider-dependent premise still requires proof, and
selection never rescues an invalid body, strengthens an interface, or proves
termination circularly across providers.

No `invokes` clause—present or absent—makes exposing an unfinished invariant
safe; access, observation, and custody checks govern every downstream call.

An invoked handler keeps its identity in the synchronous call graph and adds
its explicit reach and operational envelope to the call (without adding its
trait name as a service). Durable registration instead establishes a future
external root and adds no synchronous edge or reach unless registration also
calls the handler; root admission checks the concrete envelope separately. The
realized synchronous graph across component boundaries must be acyclic: a new
activation, mailbox, or scheduler handoff breaks an edge, while another
synchronous wrapper does not. See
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

Call-site markers share the plural spelling and 3-state lattice of machine
headers (`Never = { no }`, `Must = { yes }`, `May = { no, yes }`).

* **Omitted** (`ordinary_call()`) requires the callee's specialized envelope to be `Never`.
* **`suspends?` / `blocks?`** (`May`) covers `Never`, `May`, and `Must`
  (conservative acknowledgement: `{ no } ⊆ { no, yes }` and `{ yes } ⊆ { no, yes }`).
* **Bare `suspends` / `blocks`** (`Must`) asserts that the call is guaranteed
  to suspend/block and requires the callee's specialized envelope to be `Must`;
  using bare `suspends` or `blocks` on a `Never` or `May` callee rejects.

Generic bodies check against the abstract envelope under callback requirements;
closed applications check against the specialized dependency summary. Missing
or partial acknowledgements reject. Conservative `?` markers are allowed
without warning even after specialization narrows the callee to `Never` or
`Must`, while observing a non-waiting run never narrows an envelope. The axes
are independent (`blocks` / `blocks?` never replaces `suspends` / `suspends?`
or vice versa), and combined markers must appear as `suspends[?] blocks[?]`—
duplicate or reversed markers reject.

Checking and lowering keep authored markers separate from the checked envelope:
effects, loans, invariant-window crossings, context admission, and continuation
creation follow the envelope, not extra markers. Generic bodies must still
check under callback upper bounds (a sync application never excuses an invalid
template), and call-boundary and invariant checks still apply when no pause is
possible.

Markers acknowledge held borrows, claims, guards, and authority across possible
pauses; they neither force pausing, create tasks/futures, change ABI or
results, alter inferred effects, nor enter machine identity. Suspension parks
an activation and needs a continuation; blocking holds its stack and worker.
Every possible crossing must preserve live loans and backing.

Calls and wrappers keep their
[synchronization contracts](concurrency.md#retained-protocol-contracts):
acknowledging blocking or suspension does not discharge default deadlock
checks, empty reach does not rule out waiting, and an atomic retry protocol
may wait on another participant without either marker while still owing its
synchronization proof.

A call marked `suspends` or `suspends?` may appear only as a complete
statement, simple `let` right-hand side, or terminal
expression, including a
[terminal machine call in a transition arm](state_contracts.md#terminal-calls-in-transition-arms).
Such arms acknowledge every required effect even when targeting a nested
machine. Nesting and jump/frame-reuse lowering grant no exemption.
Calls with either suspension marker cannot nest inside arguments, operators,
aggregate literals, or conditions. A call marked only `blocks` or `blocks?`
may nest when its checked envelope forbids suspension and the context
allows calls. [Transition dispatch](patterns.md#local-work-and-terminal-dispatch)
never allows intermediate calls, even without either effect. Bind a call's
result before dispatch to inspect it as a subject. Keeping a redundant
`suspends?` reserves a legal suspension slot without promising live values
would survive a future envelope change.

Opt-in [source rewriting](../build/command_line.md#source-rewriting) can strip
unnecessary markers from checked source; formatting and normal compilation
never remove them.

Borrowed arguments and live loans cross suspension under
[loan preservation](../resources/suspension.md#borrows-across-suspension):
neither `suspends` ceilings nor acknowledgements supply that proof, and
borrowed or service types are neither categorically forbidden nor exempted by
boundary identity.

Generated code and adapters follow the same rules (compiler-synthesized
adapters store diagnostic/audit metadata without fake source tokens). Markers
cannot bypass context floors: automatic
[cleanup](../../language_guide/chapter_17_drops_and_cleanup.md#select-automatic-cleanup)
and [hermetic semantic evaluation](evaluation.md#invocation-admission) forbid
suspension and blocking in the checked envelope (redundant markers alone do not
violate that floor). Interpreter budget suspension is not source `suspends`.

Task creation is separate: `TaskRuntime::start<Entry>` acknowledges only what
`start` does to the current activation, not what `Entry` does in its new one. See
[Terminal suspension](../terminal-psi/calls_and_outcomes.md#suspension).

## Guarded crashes

By-value parameter names inside crash-route guards refer to immutable
[contract inputs](state_contracts.md#contract-inputs-and-working-values) even
if the body reassigns them. Derived crash-site conditions reflect the actual
operation and current body facts, and coverage must prove they imply the
published input-based guard.

Each `crashes?` or `crashes` clause names one cause (`Trap` or `Abort`) with
alternative route guards (an empty list means `true`). `crashes? Cause` allows
crashing via `Cause` or returning normally; bare `crashes Cause` guarantees
every admitted path crashes via `Cause` with no normal return (such as `trap()`
or `abort()`). Omission always means no crash routes. Guards are total proof
expressions—trapping runtime math cannot run inside a guard to create a route.
Fixed integers and addresses use proof-integer embedding, floats use
`FloatMeaning`, and the body operation creates the crash site under its
compiler-defined semantics. Optional CPU-extension instructions use ordinary
guarded `Trap` routes on `!|<isa>|::cpu_supports(...)` rather than introducing
separate crash causes ([CPU-feature obligations](assembly.md#cpu-feature-obligations)).

For every derived site guard `SiteGuard`, same-cause published guards `PublishedGuard_index` must prove
`SiteGuard implies OR_index(PublishedGuard_index)`. Across calls, substitute actuals, conjoin current path
facts, and drop disproved routes; disproving all routes eliminates that cause
at the call site without altering the published contract (unlike suspension and
blocking ceilings, which one non-waiting path never narrows).

Checked generics calling static callbacks compose crash routes per cause under
[static binder contract dependencies](#static-binder-contract-dependencies):
fixed body routes unioned with binder routes mapped through call actuals, then
substituted and disproved at each application. A requirement omitting
`crashes?` accepts only crash-free callbacks; `crashes? Trap` or
`crashes? Abort` admits callbacks within that ceiling and contributes their
published routes. Wrappers admitting crashing callbacks declare `crashes? Trap`
or `crashes? Abort` (or bare `crashes Cause` with no normal return), while the
composed term determines which applications carry a route.

Calls always use the callee's declared crash ceiling and route guards — never
narrower routes inferred from a private body
([explicit call contracts](state_contracts.md#explicit-call-contracts)), with
reuse governed by
[Psi admission](../terminal-psi/product.md#publication-and-separate-consumption).
During interpretation, actual operation checks and host permissions still run
regardless of a guest's ceiling, and a physical check may remain after its
route is disproved unless valid specialization removes it. Crash-frontier lower
bounds report definitely live obligations, not safe survivors or external
custody. [Crash semantics](../terminal-psi/calls_and_outcomes.md#crash) owns
verification and no-cleanup rules; restart needs separate containment and
recovery proof. Process-exit reach and `Abort` routes are independent.

### Recovery and execution domains

A crash clause proves permitted routes, not recovery. Its local frontier is
only a lower bound: caller frames, suspended activations, external storage,
devices, and peers may hold affected state. An uncontained crash terminates the
entire execution domain with no ambient lock-poisoning, survivor, or resumption
guarantee.

Continuation requires explicit structure: a closed-custody component isolating
invalidated mutable state, a resource's owner-death/recovery protocol, or
external reset, reconciliation, or transaction guarantees, all realized by the
target. Restart starts a fresh activation and never resumes abandoned code;
component replacement uses cooperative drain, coexistence, or migration rather
than hidden asynchronous destruction.

Crashes abandon explicitly with no successor rather than omitting a cleanup
list, while recoverable outcomes take ordinary cleanup-bearing edges. There is
no implicit unwind; any future unwinding or resumable-fault protocol needs
explicit graph edges, cleanup, and proofs. Graceful shutdown runs ordinary
cleanup followed by its exit operation.

Non-crashing [process-exit abandonment](process_exit.md#abandonment-and-survivors)
obeys the same survivor rules: permission to end a domain cannot waive safety
guarantees relied on by survivors, and process exit is not an `Abort` route.

## Published identity and installation rows

Deterministic normalizers own published service rows, reach and operational
dependencies, invocation contracts, suspension/blocking ceilings, crash
buckets, and write frames. Proofs discharge legality or enable optimization,
never shrink an authored export, rewrite its guards, or alter interface
identity (specializing a published dependency is contract substitution, not
proof-based shrinking of an opaque ceiling). Every
[static binder dependency term](#static-binder-contract-dependencies)—including
crash routes, termination premises, normalized subjects, provenance, and
conditions—enters the machine's published contract and interface identity. Body
edits changing a term alter the public contract even if the header looks
identical, triggering revalidation without changing installation-bound rows.
Stable syntactic/control-flow normalization is not heuristic entailment; review
uses exact authored spans, and inferred rows or parent closure receive no
invented source locations.

An installation-bound requirement writes `reaches <= Bound` owned by its exact
requirement path. The selected provider's row must fit that finite bound and
replace it across the installation closure before admission. This is distinct
from [static callback reach dependencies](#static-callback-reach-dependencies):
generic exports may carry open or bounded union dependencies, and every
installed closed application must resolve them to a finite row before admission
(unresolved variables reject, with no general row algebra or lower bounds).
`reaches _;` in a [transparent refinement](conformances.md#transparent-refinements)
constrains its base under its inherited bound without creating a new
installation-row form.
[Installed roots](../build/external_roots.md#installation-bound-reach) owns
manifest and lineage checks; matching rows never prove protocol identity.

Automatic dependency propagation covers only the axes in the
[per-axis table](#static-binder-contract-dependencies): reach unions,
suspension/blocking OR summaries, crash route unions, and termination premises.
Bodyless boundary declarations never infer these dependencies automatically and
opt in explicitly through
[boundary static-callback delegation](#boundary-static-callback-delegation).
It adds neither arbitrary callback-contract projections, new source
acknowledgement syntax, nor anonymous machines or lambdas.
