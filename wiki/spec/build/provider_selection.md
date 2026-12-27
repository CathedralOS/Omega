# Provider selection

[Target slots](entry_roots.md) declare what can be selected, and
[boundary realization](../terminal-psi/boundary_calls.md) defines execution and
coverage evidence. Selection picks a declared candidate—it neither constructs
provider rows nor grants runtime permission. Each chosen implementation must
satisfy the caller-facing requirement directly or through a checked adapter.

Receiving [permission policy](permissions.md) independently checks service and
schema permissions against exercised physical mechanisms at receiver admission,
never as a mandatory gate on ordinary artifact production.

## Declaration and choice

The selected target package supplies named default provider implementations. The
build, test harness, or component manager owning a slot may override defaults
with any admitted provider. Conformances and Build-owned native bindings declare
candidate intent; the compiler derives `ProviderPlan`; configuration selects it.
Requirements never pick their own providers, boundary operators have no provider
clause, and there is no parallel primitive-provider registry.

Test harnesses pick ordinary providers for separate
[test roots](testing.md#test-runner-filesystem-slot). When private backing is
selected, the runner supplies a fresh instance per invocation. Providers can use
only resources delegated to that root: a child given a virtual filesystem sees
only its delegated view even if it asks for a host provider. Test discovery
still collects checked satisfiers as independent invocations.

A token-bearing boundary operation is a machine requirement in a boundary trait
whose token is an ordinary explicit parameter—not a declaration owner or special
operation kind. Non-boundary token-bearing machines have checked bodies and stay
outside Build provider selection. Compiler-catalog primitives are automatic, and
canonical float arithmetic is
[realized by the target](../language/numeric_values.md#target-realization-and-control-state)
rather than selected here; provider selection covers boundary services like
time, clocks, filesystems, and devices. Selection itself adds no service reach.
Boundary requirements state their rows explicitly, including `reaches none` for
service-free arithmetic; non-boundary numeric requirements promising
service-free implementations also write `reaches none`, while omission follows
[deferred requirement reach](../language/effects.md#deferred-requirement-reach).
Checked providers must fit the declared row, while imported or assumed
implementations keep their trust and physical-authority findings independently.

Provider selection supplies no source-level token binder or conformance
evidence. Checked source must already pick a token-bearing trait requirement via
an explicit proof-static implementation binder—or pick its canonical direct
family—before provider planning. A provider row realizes that exact boundary
requirement; it cannot activate the token, override primitive/direct operators,
resolve missing or ambiguous source evidence, or make identical source pick
another operation on a different target.

`Build::select_provider::<Slot, Provider>(builder)` is ordinary typed
vocabulary. `Slot` resolves to one boundary trait or package-qualified same-path
boundary-operator family. `Provider` resolves to one fully evaluated static
record matching the required provider schema, built from a named implementation
or admitted compile-time code—a `const` record value works directly without a
wrapper or second Build op, whereas data types and runtime descriptors do not.
Slots and selected declarations keep compiler-derived package ownership and
supply dependencies. Plans and checked adapters rejoin exact slot, realizing
machine, provider value, schema, and requirement owners; leaf names, strings,
normalized signatures, ordinals, declaration order, and compact fingerprints
never select overloads.

The assembled record must satisfy the slot's complete schema, operation
contracts, and evidence constraints. Selected operation IDs, private
dependencies, native supply, target realization, and admission requirements
survive evaluation and forwarding. Equal provider values never erase underlying
proof or supply dependencies, and constructing a record grants no selection or
runtime authority. See
[operation records](../language/conformances.md#implementations-are-operation-records).

The first value argument is the current activation's original mutable `Build`
value, passed explicitly like other static Build ops. Helpers forward it;
neither the `Build::` namespace nor a fabricated same-shaped value grants
selection authority, and the interpreter checks activation identity rather than
just type. Receiver-style `builder.select_provider::<Slot, Provider>()` is not
valid.

Explicit root trust grants use `Build::accept_boundary::<Subject>(builder)`,
naming an exact selected provider or accepted machine under admission policy
without selecting a provider or inventing an implementation. The explicit Build
argument must belong to the current activation, ordinary `accept_boundary`
declarations grant no authority, receiver-style acceptance is not valid, and
there is no implicit Build argument.

To supply a provider at build time, name the slot, static provider value, and an
optional composition mode after `builder`:

```omega
Build::select_provider::<Console, CapturedConsole>(builder);
Build::select_provider::<Console, CapturedConsole>(builder, CompositionMode::Independent);
```

Registered test groups select their own providers via
`Build::select_provider::<Slot, Provider>(builder, target, group)`, where
`group` came from the same Build activation. The choice applies only to that
group's test product on that target, leaving sibling groups and the application
unchanged. Resource grants are checked separately under
[test group configuration](testing.md#group-configuration-and-authority).

Runtime-variable descriptors are ordinary capability values, not provider
selectors. Compile-time target-catalog references key Build rows without acting
as runtime routing descriptors or revealing the realized target. Physical
handles and runtime descriptors stay inside implementations. Distinct
configurations must differ in schema or relevant contents rather than just
constructor names or unused arguments. Facades may compose checked
target-specific leaves. Calling a realization machine directly delegates;
spelling its operator inside the provider redispatches and can recurse.

### Independent library exports and owned providers

A supplier's Build declares which closed satisfaction its library exports:

```omega
// quiet/build.omg
Build::export_provider::<Console, QuietConsole>(builder);
```

The first static argument names the closed requirement; the second supplies a
provider satisfying its full schema under ordinary selection rules, rooting that
satisfaction in the library output. Internal selections satisfy its dependencies
without exporting them, and consumers decide whether their slots are
replaceable.

To allow independently compiled source-free inspectors to browse field-level
`TypeSchema` graphs for an export's parameter and result types, Build opts in
explicitly per exported requirement:

```omega
// battery/build.omg
Build::export_provider::<BatteryControl, BatteryModel>(builder);
Build::retain_export_schemas::<BatteryControl>(builder);
```

Schema retention is off by default so programs that never serve an external
inspector pay no artifact size or retention cost. Enabling it retains only
structurally visible `TypeSchema` graphs for that export's signature; private,
opaque, erased, and target-dependent types remain explicitly reported as
unavailable under [read-only export inspection](embedding.md#read-only-export-inspection).

Hosts can load the library as an
[owned provider](component_publication.md#owned-runtime-providers) without a
Build row for that variable, still governed by Build and receiver policies for
loading services, authority, and accepted components. Hosts may independently
back static calls:

```omega
// editor/build.omg
Build::select_provider::<Console, TerminalConsole>(builder);
```

Bare `Console::write_line` uses that selection (or the target default). Passing
`Console` to `Provider<Console>` identifies the export contract to match, and
loading or replacing an owned value affects neither static calls nor other owned
values. Explicit Independent composition and Build provider readiness keep their
installation contracts.

### Build-owned target selection

Per-OS implementations are ordinary named implementations, and Build records
which one backs each exact requirement application per target. The target key
belongs on the Build row—not the source declaration, name, or body—with no
implicit same-path target-body families, target-sensitive overloads, or extra
body-selection pass.

For example, one portable `AudioPlayback` requirement can map to
`WindowsAudioPlayback` for `windows_x86_64` and `windows_arm64`,
`LinuxAudioPlayback` for Linux profiles, and `MacosAudioPlayback` for
`macos_arm64` and `macos_x86_64`. Applications call the same requirement. Shared
code and binding-value producers are ordinary machines—naming a Windows import
needs no Windows prefix—while raw per-OS requirements and Build-owned native
bindings sit beneath the selected provider closure.

Psi checks every supplied implementation independently of target selection.
Omega validates each selected closure against its row's target (ABI, imports,
layout, ISA, contracts, authority). Unselected implementations need not have
realizable foreign locators on the active target, though their source is still
checked. Missing, duplicate, incompatible, or unadmitted supply rejects instead
of guessing by name or source order.

Independent source checking records requirement calls against that exact
requirement application rather than connecting all eligible providers as
targets. Generic and nongeneric bodies check against their contracts, unused
implementations never alter another product's wiring, and concrete direct calls
obey ordinary recursion rules.

Composition resolves provider-controlled edges through the selected provider per
application and target, then checks the full possible synchronous graph under
[invocation rules](../language/effects.md#direct-synchronous-invocation).
Helpers, callbacks, runtime alternatives, and native envelopes keep all behavior
their contracts allow—unknown behavior is never an empty edge set, and observed
runs never establish graph coverage. Libraries may leave requirements symbolic
until consumer selection; executable composition must resolve all demanded
supply without inferring unproved termination or progress from a favorable
selection.

Layout evaluation follows
[layout demand](../layouts/plans.md#layout-demand-and-validation) rather than
running over every supplied body. Every declared target row demands layouts for
its selected closure—including helpers and callbacks—even when that target is
not emitted. Unreached bodies stay source-checked without speculative target
geometry; selecting them later validates their layouts before consumption or
realization.

### Generic selected requirements

Boundary requirements may bind named implementation evidence like ordinary
generic machines under
[generic machine requirements](../language/generics.md#generic-machine-requirements).
Build selects the target's implementation, while static callers supply generic
arguments and exact evidence maps. Selected generic members must satisfy the
public contract for every admitted application; Build neither enumerates tuples
nor picks caller evidence as a side effect of target selection.

Specialization records exact caller selections and provider ID, while
runtime-capable value binders keep ordinary argument semantics. This adds no
runtime machine lookup, generic vtable, runtime generic engine, or generic
foreign ABI. Realized calls may still use the boundary's import, indirect entry,
or transport—avoiding local trait dispatch promises no direct native call.

[Foreign binding](foreign_bindings.md) IDs are normalized evaluated values, and
requirements own their
[calling-policy application](calling_plans.md#identity-and-selection). Owning
packages record `Build::bind_native::<Requirement>(builder, target, locator)`
for irreducible native supply, where the requirement is a designated product
reference, target is a validated catalog reference, and locator is compile-time
data with inferred byte lengths. Package native rows travel with the selected
provider closure, so application Builds need not repeat dependency symbols or
name private raw slots. Native rows supply exact boundary backing, not
whole-trait conformance evidence, and full schema coverage stays mandatory. A
native row keyed to the selected target is that target's authored supply for its
slot: checked implementations in scope (including those selected for other
targets) stay checked without competing against it. Same-target rows from
different suppliers conflict and reject, while an explicit selection outranks
both. Build-host readiness stays separate from product rows.

Compiler intrinsics resolve from exact declaration, signature, and target, with
their full producer closure entering final admission. Changing a foreign
locator, evaluated plan, or sealed catalog entry changes artifact identity and
requires fresh admission—Build records intent, never mutable trusted plans.
Stable native-provider identity retains exact requirement, target, supplying
package, locator, calling policy, and authored provenance.

Overrides outrank target defaults and keep authored selection identity and
order. Missing, private, ambiguous, foreign, and duplicate candidates reject.
Selected operation identity is independent of reach rows—equal service sets
never correlate providers—and selection never mutates derived plans.

A selected provider's boundary calls create static transitive dependencies.
Provider planning closes those rows per target, recording requirement,
implementation, target, reach, authority, trust, replacement, and lifecycle IDs;
this closure—not portable data shapes—carries raw-family dependencies. Missing,
ambiguous, cyclic, cross-target, or unadmitted dependencies reject, and
selection never mints source routing values. Code needing another static role
names a distinct requirement application; runtime multiplicity uses ordinary
protocol data.

Keep concrete generic arguments in closure keys instead of collapsing `Stage<1>`
and `Stage<2>` to one trait or provider. Eligibility adds no edge until selected
or called. Selected dependency cycles reject even without `terminates`, while an
acyclic graph does not prove a provider's internals terminate. Provider
replacement rechecks the affected composed graph plus `invokes`, resource,
stack, authority, trust, lifecycle, and admission obligations before use—never
inheriting safety from the replaced provider.

After selection, [behavior exclusions](behavior_exclusions.md) may demand
stronger absence guarantees across the composed product than individual callable
contracts state. A no-op body can supply evidence for that check without
rewriting requirements or hiding service calls; remaining forbidden behavior or
missing evidence rejects the product. Dynamic replacement must uphold exclusions
through its installation envelope—picking one benign provider now never
certifies future bindings.

## Build provider readiness

Callers supply Build libraries before entry, and both the exact boundary
requirement application and selected implementation must resolve when the
compiler checks the Build (they may come from different packages). The compiler
checks ownership, visibility, and full satisfaction, rejecting missing,
incompatible, or unauthorized supply.

Build provider backing requires an explicit implementation even when only one
visible provider fits. Waiting for an already selected provider `Implementation` backing `Requirement`
uses `Build::await_provider::<Requirement, Implementation>(builder)`, with both operands resolved
before entry; waiting never adds names or alters the resumed program. Product
provider selections and host capabilities keep separate checks
([Build admission](execution.md#admission-before-execution)).

A Build program has no syntax to select a provider for a requirement declared in
its own `build.omg`—since that file owns the requirement, every implementation,
and every caller, an ordinary helper or branch suffices.

Once installed, calls hit the exact static `Requirement::operation(arguments)` slot, and
waiting for supplied backing resumes the same admitted code without replay.
Product `Build::select_provider` rows configure the product's separate context.

## Toolchain-selected checked implementations

Selection authority is separate from how an implementation runs. A
toolchain-owned slot may pick ordinary checked provider machines from reviewed
packages, carrying explicit satisfaction edges and full declaration,
conformance, schema, target, and body provenance. Restricting who may select
candidates never restricts implementations to syscalls, imports, or intrinsics.

A target-specific constant is an ordinary machine body:

```omega
machine nanosecond_units() -> u64 {
    1_000_000_000
}
```

Its provider satisfies the requirement and is selected for the target. Returning
the literal uses ordinary checked-body lowering; folding the call away is an
optional optimization, not a binding prerequisite. Runtime-derived values still
need real implementations—process-stable clock frequencies are not necessarily
compile-time constants.

Never add a constant-result provider kind, parallel constant table, intrinsic
sentinel, or requirement-name folding exemption. Keep the selected
implementation through plan derivation, review, and lowering; toolchain
provenance never waives conformance or coverage checks. The compiler must never
invent a body or drop a selection row to work around an unsupported checked-body
selection. Slot ownership and authority rules stay unchanged.

## Derivation and retained evidence

Candidate derivation follows explicit satisfaction edges to compute the complete
nominal conformance closure: coverage, overload signatures, effects,
dependencies, calling/layout applications, and normalized ID. Composite adapters
are ordinary checked machines, not plan-shaped call lists. Build code selects
declared candidates or computes leaf bindings—it cannot append plan rows, and
structural coincidence never satisfies a trait.

Derivation, structural validation, semantic admission under boundary-grant
authority, and slot selection under slot-owner capability are four separate
steps; building a binding or picking a candidate performs none of the others.
Selected plans must cover their full schema and match the target.

Store selected plans as one immutable canonical fact set with exact plan IDs and
a deterministic set ID, rejecting missing, duplicate, ambiguous, or colliding
selections. Downstream stages consume that carrier instead of rediscovering
declarations. Checked-adapter dispatch rewrites only the selected overload row
and keeps its nominal machine and entry-state ID (readable names check for
drift, never select). External-binding projections keep calling/binding IDs and
order without granting admission, selection, ABI, or execution authority.

Inherited receiver views stay beneath their selected whole conformance, keeping
the exact package-owned trait application (including phantom arguments) and full
original requirement roster—not a second plan or a union of loose rows. A whole
descendant choice settles automatic ancestor selection only when the full
demanded application agrees, never overriding an authored choice, and shared
realizer code never merges selecting owners. Two owners compete for an inherited
receiver when its declaration and every calling plan promise (convention
placements and effective machine-state contract) agree; owner-bound application
commitments name both owner and policy, so different policies publishing one
promise still compete. Erased runtime-carrier IDs never prove agreement across
region-bearing applications.

Service schemas record linear routed-parameter claims structurally: exact
parameter/result subject, carrier-aware semantic domain, authority-flow verb
(such as `accepts`), predicate discharge, and grant provenance. These rows enter
plan IDs, reports, and root selection, while only a matching concrete entry
receipt establishes a claim at runtime—type displays and schema promises do not.

## Operator families and indexed requirements

An authored operator override selects its full package-qualified family
atomically: every canonical overload coordinate must be covered or the whole
selection rejects, naming the missing member. Family membership is a semantic
set, deduplicated and ordered canonically so source order never changes it.
Adding or removing a public coordinate breaks existing overrides, with no hidden
per-coordinate override syntax.

Overload coordinates and static applications are separate axes. Final artifacts
require exact closed applications, checked specialization, layout, calling
plans, target admission, and role-specific realization. Provider-authored
generic assertions never prove coverage, and even a future universal theorem
would not replace these concrete obligations.

Universal generic coverage fails closed without a checked generic operator
customer. Any future eligible row must be compiler-issued from a checked Omega
body on the pristine pre-monomorphization graph under its full symbolic
telescope—binding requirement/realization telescopes, binder categories/domains/
bounds, exact mapping, requirement coordinate, realization template, symbolic
routing/dispatch, and transitive admissions. The requirement domain must imply
the realization domain: bijective binder reordering is allowed, while collapsing
independent binders or tightening an unrestricted input to `[copy]` is not.

Quantification ranges over source applications meeting the telescope and
`requires` clauses (excluding target layout limits). Target-dependent routing or
admissions may qualify a row, but symbolic coverage proves only routing and
dispatch—not calling policy, byte layout, register classes, or stack placement.
Bodyless, external, opaque, intrinsic, and separately supplied realizations stay
exact-only; future foreign universal contracts need checks at the foreign trust
boundary rather than a checked-body label or single concrete case.

Indexed requirements like `ResidentContentTransfer<Placement, Value>` are one schema bound
once, not an ambient slot per monomorph. Providers may supply generic
implementations or exact supported families, while final composition reconstructs
every reachable closed demand and checks its realization, with installation
recording admitted applications and issuance events. Separate indexed slots
require genuinely independent selection; otherwise indices refine one provider's
obligations. No ambient search or producer-authored total establishes the full
set.

[Opaque representations](opaque_representations.md) use separate typed selection,
and [independent components](component_publication.md#selection-and-component-closure)
keep their own closure and installation rules.

## Executable trust and containment

Picking opaque in-process code adds a known executable dependency even when
source reach stays unchanged; isolated realizations contribute their endpoint
and admitted execution requirements. Checked wrappers never erase implementation
evidence, execution scope, or containment needs—those propagate to consuming
artifacts.

Executable manifests separate known entries from completeness and mark static
versus Omega-mediated runtime origin. Uncontained opaque in-process code makes
caller-address-space completeness false and names the provider, since it may
introduce un-admitted executable bytes. Profiles evaluate exact ID, baseline
policy, evidence, scope completeness, and memory/termination/fault/resource
containment, either permitting with markers or rejecting before installation
(Build API spellings for profiles are outside this page).

Paths and unresolved loader names are not executable IDs. Ordinary package
policy rejects opaque code lacking pinned content, signer, or profile-owned
platform identity. Admitting a known binary still expands trusted code—identity
prevents substitution and enables revocation without proving behavior.

Each known entry records provider, plan, and executable/artifact ID, evidence
and admission provenance, static/runtime origin, execution scope, and
independently evidenced containment guarantees. Trust classifies per fact, with
composite guarantees reporting their weakest input and exact provider premise.
Admitted hardware facts are not opaque executables in the caller's address
space.

Containment names actual guarantees, not mechanisms: memory isolation outside
shared authority, forcible termination, fault containment, and bounded resource
use are independent (processes bound resources only with explicit quotas).
Platform baselines are policy allowlists, not alternate semantics. Static
foreign selection contributes abstract reach; runtime loaders also reach
`DynamicLibraryLoading`.

Runtime executable ledgers are append-only within one execution domain.
Omega-mediated admission records pinned executable, provider-plan,
implementation-evidence, and receipt IDs, rejecting receipt replay. Union marks
runtime origin idempotently. Without separate executable-closure evidence, it
adds a known entry and attributed incompleteness; with that evidence it may
preserve static scope completeness without erasing unrelated causes. Enforcing a
dynamic-loading envelope requires containment controlling executable admission,
since uncontained binaries can bypass Omega's ledger.

Isolated providers contribute one parent endpoint plus their own separately
evaluated child manifest, binding that manifest and admission receipt to the
parent endpoint under a nonzero isolated scope (scope drift, duplicate child
scopes, and mixed-scope entries reject). Endpoint containment stays on the
parent while child entries and completeness stay under the child scope.

Crash causes, routes, and abandonment-frontier lower bounds support deployment
checks, not safe continuation. Restart requires verified closed custody or
crash-safe shared resources with reset/transaction protocols recorded alongside
isolation/restart evidence; otherwise an uncontained crash terminates its
execution domain. Co-location, handlers, and physical isolation are installation
facts, not alternate meanings of source `crashes`.
