# Target slots and program entry

[Target selection](configuration.md) fixes one profile per child activation.
Its closed typed slots define what an installable artifact must bind; source
does not discover an entry by name.
[External-root admission](external_roots.md) governs installed liveness and
resource evidence after that selection.

## Slots

| Slot field | Contract |
| --- | --- |
| Identity and schema | Exact target-owned declaration and normalized schema. |
| Direction | `EnvironmentToProgram` external root or `ProgramToProvider` outbound service. |
| Binding shape | `ExactRequirement(requirement)`, `CompleteConformance(trait)`, or `EntryMachine(entry_shape)`. |
| Lifecycle | `BuildBound` or `RuntimeInstalled`. |
| Occurrences | Cardinality and required, optional, and reserved indices. |
| Installation authority | Authority needed to publish the bound occurrences. |

Direction, lifecycle, cardinality, and indexing are independent axes. Program
entry, reset/interrupt vectors, callbacks, and providers share the binding model
without becoming one undifferentiated kind. Binding shape comes from the slot,
not the trait's current requirement count. An exact-requirement consumer may
use that requirement's contract, not conformance identity or unrelated trait laws.

Every required build-bound slot must have exactly one selection. A target
profile may declare mutually exclusive entry-root slots for distinct
lifecycles—for example, `uefi_x86_64::ProgramEntry` for a returning UEFI
application behind the target adapter and `uefi_x86_64::PhysicalEntry` for a
freestanding UEFI image or OS loader—in which case an executable application
must bind exactly one of them via `Build::bind`. Binding `PhysicalEntry`
installs the loader directly as the external root under the target's physical
arrival contract, so its transitive runtime `reaches` and `terminates?` obey
ordinary Build/deployment admission rather than a closed adapter-trait ceiling
([UEFI entry and firmware handoff](uefi_entry.md#physical-arrival-and-semantic-roots)).
Only rows owned by the selected profile enter the durable child projection. Inactive rows must
resolve their profile and slot ownership, but do not require checking or emission
support for that profile. Target-specific entry and calling-plan validation
belongs to the selected child; [implementation availability](configuration.md#target-recognition-and-implementation-availability)
is distinct from recognizing a binding. Unknown profiles or slots, a row
misattributing its slot to another profile, duplicate active bindings, or a
missing required slot reject with the relevant identity. Package/library products bind no roots. A `BuildProduct::SharedLibrary` binds
Build-declared foreign exports instead of `ProgramEntry`, and each exported
function or static callback slot enters external-root admission under
[foreign shared-library exports](foreign_bindings.md#foreign-shared-library-exports).
An explicitly artifact-only application also binds no executable roots;
it must instead satisfy [required artifact completion](scoped_execution.md#staged-products-and-failure).
Runtime-installed slots may remain open until installation validates the
same shape, portable demands, target supply, authority, and lifecycle.

Under `entry-slot-schema-resolved-by-bare-name`, selecting a target profile
selects the exact package and declaration defining its entry contract.
Build selects the application machine for that slot. The compiler checks it
against the designated schema and calling policy. Selecting another dependency,
including one with an identical declaration, cannot replace the profile's
contract. Reject a missing designated contract or a mismatched entry machine.
The toolchain supplies target profiles. Packages can define [calling policies](calling_plans.md#authorship-and-evaluation)
using the supported primitives without registering another target.

## Source selection is not invocation

For an application named `entry_example`, Build selects
`windows_x86_64::ProgramEntry` with machine argument `start`, and
may separately select `TestConsole` for the exact Console requirement. Neither
selection invokes application code. The Build operations themselves follow the
ordinary static-machine argument rules; they have no receiver-syntax exemption.

The root-binding form is `Build::bind(builder, Target::Slot, Product::entry)`.
The first argument explicitly supplies the current activation's mutable Build
value; ordinary helpers may forward that value. The remaining operands select
the slot and entry rather than invoking either. There is no `roots` receiver
facet or implicit Build argument.

The entry selection identifies an exact static machine. Build selects that
declaration, not a data instance or an allocation request. An explicitly
installed entry contract determines its invocation arguments and the arrival
bridge must establish each one from actual backing. A mutable parameter alone
does not ask the bridge to construct its referent. The provider selection names a provider implementation;
its ordinary satisfiers determine the derived plan. Irreducible native backing
uses the separate `Build::bind_native::<Requirement>(builder, target, locator)` operation
under [foreign bindings](foreign_bindings.md#build-owned-native-binding), not a
source `via` clause or a per-symbol forwarding declaration. Both forms record
product intent rather than invoking selected code or granting authority.

Only these designated toolchain operands resolve in the product context. They
do not require a host import of the selected implementation, and host `use`
exposure cannot redirect them. Ordinary same-named operations receive no exception.
[Product-reference selection](scoped_execution.md#selecting-product-declarations-without-executing-them)
defines lexical visibility, restricted helper delegation, exact source/target
identity, and rejection of generated-source or unfinished-layout cycles.

The target receives an exact slot binding from the Build, including when core
binds the named file's `main` under [build-first entry selection](command_line.md#build-first-entry-selection).
A data-owned machine, uniquely visible export or entry field has no implicit
target-slot authority. Templates may write ordinary bindings. A test
harness name override carries no slot, signature, calling-plan, or storage
authority.

[Build-time test roots](testing.md#entry-contracts-and-ordinary-calls) reuse the
ordinary storage and explicit installed-argument rules below. Their runner roots are separate
from application target slots; registration does not install them in the
application or make their checked bodies trusted boundary declarations.
A native test harness instead binds an ordinary executable entry normally.

## Entry shape and arrival bridge

The compiler checks the selected source machine against the installed entry
contract's declared parameters and result. The platform adapter or embedding
caller supplies each argument under that contract. Use ordinary Omega values,
borrows, ownership and domain qualifications at this crossing. A platform can
expose a checked byte slice for serialized inputs or preserve separate shell
arguments. An application that needs typed options can parse those bytes. An
Omega host can instead call an agreed typed entry with the actual values.

Each target uses the same `Build::bind` operation. Targets may bind one
parameterless machine or bind separate startup machines that call common
application code. The selected [calling policy](calling_plans.md#authorship-and-evaluation)
describes how control and physical values arrive. The installed contract
identifies the backing and authority supplied on that invocation. A target
adapter that presents sized arguments must establish each length. Reading
terminators, splitting a command line or copying text belongs in explicit
adapter or library code when the application needs that representation.

When an installed entry lends a foreign table, its contract must establish the
backing, access and lifetime of any pointees it exposes. An indexed projection
uses the original view and an in-range index. Its returned borrow retains that
view's provenance and cannot outlive it. A count can prove an index fits. It
cannot authorize a caller-supplied address or reconstruct an installed view.
[Foreign storage and lifetime](foreign_storage.md#inert-addresses-and-marshaling)

A shared slice permits reads. An exclusive mutable byte slice permits writes
within the caller's authorized loan. For a live protected struct, the caller
must establish the domain qualification, permitted operations, backing and
lifetime for this occurrence. A cast or byte projection cannot grant access
to a restricted field. A filename or an encoded handle number cannot establish
file authority. Missing backing or an unestablished precondition prevents entry.
A permitted issuer receiving a byte-for-byte copy of a firmware table still
needs evidence that the platform delegated operations on that particular table.
[Access plans](../resources/access.md#access-rule-subjects) · [Mutable recasts](../layouts/recasts.md#shared-and-mutable-views) · [UEFI handoff](uefi_entry.md#firmware-api-authority-and-storage-grants)

For a function table supplied at entry, the admitted ABI contract can also
establish which callable a field supplies on this invocation. The receiver
may use that correspondence while the borrow is valid.
[Function-table bindings](foreign_bindings.md#function-table-bindings)

An entry shape names distinct physical and semantic arrival requirements, the
boundary schema and physical contract package that own its generated arrival
bridge and physical result map, visible parameters and semantic result. Named
decision: `ordinary-entry-storage`, ratified 2026-10-22. An entry has no special
storage or automatic context-construction mode. `NoneOrProvisionedZii` and
signature-scanned mutable-context provisioning are retired, not an optional
compatibility path. The installed contract identifies exact argument
occurrences separately from physical arrival arguments; no receiver flag,
machine name or data attachment participates. For example, a hosted Windows
`ProgramEntry` joins the `WindowsProcessEntry::enter` process arrival under the
`WindowsX86_64CallingPolicy` calling policy to the `ProgramStorageEntry::enter`
semantic continuation through the `WindowsX86_64Application` boundary schema's
generated bridge. The `u32` that the loader reads as the process exit code
is the result of the physical arrival, `WindowsProcessEntry::enter() -> u32`,
which the generated bridge returns; the bound source machine continues through
`ProgramStorageEntry::enter`, which has no result, so `ProgramEntry` binds a
machine that returns nothing and the exit status comes from `ProcessExit`. No
physical arrival parameters are exposed to source unless its explicit
installed contract declares and establishes them.

The platform calling plan validates the generated physical shell; the target's
entry shape validates the selected source signature. Resolve the slot first,
then validate source shape, then the applicable physical/semantic and storage
calling plans. Keep those facts joined through component-progress/provider
projection and their backend/storage consumers.

The environment supplies physical values under its requirement. The exact
target adapter validates them, installs scoped providers, establishes semantic
arrival, and supplies only schema-declared source arguments. Its result map
defines both pre-handoff rejection and normal-return physical outcomes.
The compiler does not invent meanings for platform handles. The combined bridge
derives crash, reach, write, work, stack/state, introduction, provisioning, and
provenance contracts and composes them with the application closure.

Application state has the same storage choices as other state:

- Ordinary stack locals use ordinary construction, lifetime and cleanup, with
	their complete activation demand checked by WCSU against actual stack supply.
	ZII is an initialization rule, not a special entry allocation mechanism.
- Ordinary static data uses its existing placement, lifetime and access rules.
	Static backing does not make mutable state ambient or freely shareable; an
	exclusive owner may lend it explicitly.
- An explicitly installed entry call may receive values or borrows, as with UEFI
	handoff. This is provisioning rather than a third storage class: the contract
	must establish backing, occurrence identity, qualifications and authority
	before invocation. Build selection does not execute the call or manufacture
	runtime capabilities.

Heap-backed state remains ordinary allocation/library use, not another entry
mechanism. A parameter not provided by the installed contract rejects; its
type or mutable-reference shape supplies no default object. Non-ZII state needs
ordinary explicit construction. Erased values obey the normal
[binding rules](../proofs/contracts.md#explicit-erased-bindings), not an
entry-only field-synthesis path. Boundary services remain exact provider slots
demanded by calls, never provisioned fields on an application record.

Storage used for application state or the active stack cannot also be forwarded
whole; retain the partition and pass only the exact disjoint residual. Generated
bridge code remains subject to portable demand checking. A freestanding schema
may explicitly expose image and initial-storage roots; hosted source sees
neither by default. Removing automatic context allocation does not remove the
target ABI startup bridge or weaken its custody obligations.

Ordinary owners perform cleanup on normal return; explicitly installed arguments
retain the caller/bridge's declared handback obligations. A crash retains its
crash frontier; a canonical [process exit](../language/process_exit.md) instead
retains the distinct external terminal outcome and abandonment contract.
Returning from the entry does not establish that other activations were settled:
the root/runtime contract must settle or legally transfer outstanding task and
resource custody before physical completion. The result map cannot conceal
abandonment behind the same exit syscall. Other roots, tasks, and
handlers obtain access only through explicit ordinary capability transfer,
borrowing, or synchronized sharing.
Hosted writable-image placement and freestanding storage partitioning must
preserve the same occurrence, root lineage, backing, and initial exclusive borrow.
Knowing an argument's size never creates a new physical root.

Each demanded static provider slot retains the exact source call occurrence,
closed requirement application, schema, target, and selected plan digest.
Missing, incompatible, ambiguous or unauthorized build-bound supply rejects
compilation. An [owned provider](component_publication.md#owned-runtime-providers)
can be constructed later in ordinary application storage. For selected Fused
slots, Terminal replay independently joins the call demand and plan before
erasing dispatch. Independent slots retain internal era identity without adding
a source context field.

Calling the same machine ordinarily supplies every argument explicitly and gains
no provisioning authority. Provider demands follow its checked call closure,
not a constructor attached to a data type. Automatic entry-context code is
not supported source semantics.

## Authority, identity, and resources

Selection is distinct from runtime permission and from an optional machine
annotation. For installation or an explicitly requested deployment-compatibility
check, the root's application/deployment manifest or installed contract supplies
the authoritative complete permission ceiling, and admission proves:

```text
transitive runtime demand ⊆ manifest/installation permission ceiling ⊆ target supply
```

Omitting a checked machine's `reaches` requests inference; it neither supplies
nor removes manifest permission. A declared service ceiling grants no runtime
authority. Omission from the manifest's complete set denies permission; absence
of a provider selection alone does not. Rejection preserves provenance to the dependency/declaration/
selection introducing excess demand, including when only artifact evidence is
available.

Physical contracts bind exact target-contract source bytes with domain-separated
SHA-256 and retain the target role. Compact source/report fingerprints are not
identity. Source custody, designated package and schema, contract identities,
and calling plans remain separate checks. The UEFI x64 profile designates the
UEFI target package's application contract. The standalone route checks the
byte-exact bundled contract. The package-aware route checks the designated
package instance and its exact contract source. Both replay the calling plans.

[Installed content](../resources/content_custody.md#installed-introduction-schemas)
reuses these slots: only statically enumerable installed environment-to-program
parameter occurrences may introduce domain-authorized fresh roots. Ordinary
calls require existing lineage. Installation evidence is not a second source
authorization mechanism.

[WCSU](../resources/storage.md#stack-demand-and-backing) is checked against target
StackPlan supply. Ordinary build files do not choose stack size; a target-supply
override is deployment policy. Insufficient fixed supply reports the responsible
call path and requires a program change, not a nonexistent build knob.
