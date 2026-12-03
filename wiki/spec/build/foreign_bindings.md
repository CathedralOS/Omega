# Foreign boundary bindings

Application code calls abstract boundary-trait requirements. Packages supply
ordinary checked implementations or Build-owned native bindings; a foreign library,
syscall number, or firmware table is not an ordinary imported Omega module.
[Provider selection](provider_selection.md) chooses the derived candidate.
These contracts do not imply implementation support for every native route.

## Build-owned native binding

The owner-ratified `build-owned-native-bindings` decision (2026-10-27) binds an
exact product requirement directly to a typed native locator in the owning
package's Build:

```omega
Build::bind_native::<WindowsAudioPlaybackIo::c_play_sound>(
	builder,
	windows_x86_64,
	ForeignBinding::DllImport {
		import: DllImport::PeByName {
			library: "winmm.dll",
			export: "PlaySoundW",
		},
	}
);
```

The source-level `via` clause and the
bodyless per-symbol realization machine that only forwards to a locator are
retired. A separate machine returning `ForeignBinding` is optional ordinary
value computation, never mandatory import boilerplate. Checked adaptation still
uses ordinary named implementations and real machine bodies.

`builder` is the current activation's original mutable Build value. `target` is
an ordinary exact validated target-profile reference, not a declaration keyword
or an observation of the selected realization target. One Build evaluation
records explicit target-keyed binding intent. Executable entries use
[`Build::bind(builder, slot, entry)`](entry_roots.md).

The requirement operand is an exact designated product-selection reference,
including package/declaration ownership and its static application. Build may
retain it until product discovery and checking resolve it; this does not import,
execute, or make unresolved product source generally nameable during Build.
Missing, inaccessible, mismatched, or ambiguous references reject. Product rows
never install a service into the running Build activation; Build-host readiness
remains the separate [explicit provider route](provider_selection.md#build-provider-readiness).

Bindings are package-local. A service package records the raw native bindings
needed by its checked provider closure; an application selects the portable
provider without repeating the dependency's DLL symbols or naming private raw
requirements. Defaults and explicit overrides retain the ordinary ownership,
visibility, and precedence rules. Conflicting rows at the same precedence reject
rather than adopting the last declaration or silently replacing installed supply.

Build authors intent, not trusted evidence or executable ProviderPlan rows. The
compiler derives the native candidate from the binding and takes the calling
plan from the [requirement](calling_plans.md#default-calling-convention).
It checks the target and locator against that plan and requires admission of
the foreign behavioral promise under the complete requirement contract. Neither locator construction nor selection
proves behavior or grants execution authority. Representation or protocol
adaptation requires a checked adapter, not an asserted locator conversion.

Ordinary library packages follow [their resolved package owners](declarations.md#ordinary-library-packages)
regardless of distribution. Only declarations genuinely requiring compiler
realization retain exact sealed custody under the catalog and its source/owner
correspondence rules; ordinary `system` wrappers do not become compiler-owned by
living beside such a declaration. Separate any necessary primitive or entry
bridge explicitly while preserving checked bindings and behavioral contracts.
Neither a bundled path nor a copied name, signature or source file establishes
that custody, and extracting the boundary is not permission to stop verifying
the compiler distribution or its sealed primitive identities.

## Locator values

`ForeignBinding<ObjectLength, SymbolLength, VersionLength>`
(`source/library/core/external_binding.omg`) is the compile-time
native-locator carrier. It is ordinary closed data, not a runtime provider slot;
a validated locator neither selects a source call nor grants runtime authority.

The locator argument is an ordinary compile-time expression producing a closed
`ForeignBinding<ObjectLength, SymbolLength, VersionLength>` value. Each const
argument is a `u64` byte-array length and part of type identity. Ordinary
constructor/call inference determines lengths from the supplied fixed-byte
values; coordinates unused by the selected case are zero. Authors need not
write byte counts on the constructor or `Build::bind_native`, and need not introduce
a helper with an explicitly counted return type. In the example above the
inferred type is `ForeignBinding<9, 10, 0>`; these are locator byte lengths,
not syscall numbers, argument counts, or calling conventions. Incorrect explicit
lengths still reject.

| Binding case | Payload |
| --- | --- |
| `DllImport` | One `DllImport<ObjectLength, SymbolLength, VersionLength>` locator. |
| `Syscall` | `number: u64`, validated against the selected target's syscall mechanism. |

Those two are the whole sum. Function-table bindings use the separate typed
`FunctionFieldBinding` operand described below, not a `VtableField` case, a
numeric slot, or an encoded field name inside this locator sum.

| DllImport case | Coordinates |
| --- | --- |
| `PeByName` | `library: [u8; ObjectLength]`, `export: [u8; SymbolLength]`. |
| `PeByOrdinal` | `library: [u8; ObjectLength]`, `ordinal: u16`. |
| `ElfVersioned` | `object: [u8; ObjectLength]`, `symbol: [u8; SymbolLength]`, `version: [u8; VersionLength]`. |
| `MachODylibSymbol` | `install_name: [u8; ObjectLength]`, `symbol: [u8; SymbolLength]`. |

The locator case gives raw bytes their physical interpretation. They are not
Omega names, requirement keys, or independently replaceable fields. Quoted
literals in fixed-byte-array positions copy exactly their source bytes; width
mismatch rejects. No evaluator reference or dynamically sized byte primitive
crosses this boundary.

The sum extends only for a genuinely distinct irreducible binding mechanism.
It has no generic `Value` or `Instruction` case and no `host:` mini-language.

The wider legacy source-level vocabulary (`ExternalBinding`) resolved through
`via` — `Syscall`, `CompilerIntrinsic`, `VtableField`, `TableFunction`, and
`VtableSlot` — is a migration input, not a supported alternative source binding
form.
Retiring `via` does not add table or instruction variants to `ForeignBinding`:
validated typed table/field mechanisms and the sealed intrinsic catalog retain
their own obligations and must migrate without a compatibility parser.
Foreign constants and offsets belong to checked target
code and [layout plans](../layouts/plans.md). A table call names a validated
field, not an authored numeric slot ordinal. Privileged instructions use parsed,
contract-emitting `asm`, not a second binding instruction language.

## Function-table bindings

Named decision: `native-table-field-binding`, settled 2026-11-11.

A foreign API may supply its functions through a record of addresses rather
than exported symbols. The package's Build binds an exact boundary requirement
to one field of the table supplied at each call. The binding identifies where
to read the function address; the requirement's calling plan independently
describes which arguments the foreign function receives.

`Build::bind_native::<Requirement>(builder, target, binding)` accepts an ordinary
`FunctionFieldBinding` description with two operands:

| Operand | Meaning |
| --- | --- |
| `table: ParameterInfo` | An exact formal of the bound requirement, selected with `\|reflect\|::parameter(Requirement::formal)`. |
| `field: FieldInfo` | An exact field of the borrowed table application, selected with `\|reflect\|::field(Table::field)`. |

The description borrows its reflected identity text. A Build that names the
locator type can bind its lifetime as `machine build<'selection>(builder:
@mutable BuildPlan)` and declare the local as
`let locator: |native|::FunctionFieldBinding<'selection> = …`.

These are [typed declaration selectors](../language/reflection.md#typed-declaration-selectors),
not strings, ordinals, runtime values, or executable machine selections. In a
Build binding they use the existing designated product-reference mechanism:
resolution retains exact declaration, application and signature/schema identity
without importing or executing product code in the Build activation. The formal
must belong to the bound requirement application. It may occur anywhere in the
signature; its position is never inferred from its type or from a first-parameter
convention. The field must be a live, non-atomic `address` field of the exact table
application borrowed by that formal. For a `LayoutStorage<T, Policy>` table, the
selector names a semantic field of `T`. The selected target and representation
determine its physical offset under [representation applications](../layouts/plans.md#representation-applications).
Wrong owners, applications, revisions, field kinds and inaccessible selectors
reject, including in declared bindings that are not reached by an entry.

The selected formal must permit reading the dispatch field. Its calling-plan
role is explicit: either dispatch-only, with no native argument position, or
passed normally as well as used for dispatch. Every other parameter retains
its ordinary mapping, including declared private callback destinations. All
semantic parameters are accounted for and all native arguments placed exactly
once. The Build row must fit the requirement's commitment; it cannot override
the calling policy or silently remove an argument. See
[table dispatch argument accounting](calling_plans.md#table-dispatch-argument-accounting).

For a Boot Services-style operation, the table is used only to locate the
function; the native callee receives the remaining arguments. A receiver-style
operation may also pass that table, or pass a separate explicitly supplied
receiver. These are argument mappings of one binding mechanism, not separate
foreign binding kinds. No implicit `self` or receiver adjustment follows.

At runtime, evaluate the arguments under ordinary evaluation rules, read the
selected field from the supplied table, and invoke the resulting address under
the validated calling plan. Build does not read firmware memory or freeze a
function address. Different table instances may supply different addresses under
the same admitted contract. Dispatch is an actual read: its access, lifetime and
memory-observation obligations survive even when the formal is dispatch-only;
it cannot be discarded as an unused argument.

Reading an `address` proves neither a callable signature nor permission to invoke
it. The existing admitted boundary and entry/handoff contracts must justify the
table's provenance, field-to-signature correspondence, foreign behavior and
applicable authority/protocol lifetime. Constructing a matching record or a
binding description supplies none of those facts. Firmware-entry adapters may
establish the declared entry environment; table dispatch does not recognize
UEFI type names or give operation names special lifecycle effects.

An admitted physical entry, handoff or foreign export contract may establish
provenance for the table borrowed on that invocation. The platform or foreign
caller supplies a live table with the agreed layout and guarantees that the
selected field implements the named boundary requirement under its calling
plan and behavior contract. Omega may rely on that guarantee when checking
a call through the borrow, including when a helper forwards it. The guarantee
follows the supplied table for the duration of its loan. An independent table
with the same type, layout or address bits needs its own justification. Each
call still requires the operation’s declared reach and resource authority.

Resolve the formal and field once and retain their exact identities and the
normalized argument correspondence before ABI placement. Provider planning,
native realization, package/artifact validation and supported interpreter routes
consume that same correspondence, never a rediscovered dispatch prefix. Retain
enough declaration/signature/layout evidence to validate it without source;
offsets and argument counts alone are insufficient. An unsupported interpreter
binding is refused explicitly, with no fallback to native execution.

This mechanism selects one field on one explicitly supplied table borrow.
Checked code obtains a nested table view before the call. Arbitrary pointer
chasing, argument permutations/conversions, C++ object-model adaptation and
turning a raw address into an ordinary Omega callable are not added here.
Genuine adaptation belongs in checked adapters. `VtableField` and `TableFunction`
migrate to this one mechanism; their legacy parser forms and positional
handling are retired together.

### Migration acceptance

Build-owned native bindings carry this decision through the existing table
fixtures and library callers, preserving existing obligations and repairing
under-specified customer contracts. Native acceptance covers
a non-first table parameter, dispatch-only and also-passed tables, a separate
receiver, and a non-UEFI table with a different layout on supported hosts. Reject
wrong formal/field owners or applications, unreadable tables, non-address fields,
incompatible argument mappings and tampered retained correspondence. Consume an
artifact without source to establish that the retained identities and mapping
suffice; a fresh source compilation alone does not exercise that contract.

Table validity and operation-specific authority are separate obligations. Reject
calls lacking the table provenance or function correspondence required by their
admitted contract, and calls lacking authority over the affected resource even
when the table is genuine. This does not require a new table-validity token or
firmware issuance: program-constructed tables remain valid when their existing
contracts establish the required facts.

The migration includes repairing the UEFI allocation/release boundary in
`source/library/system/uefi_x86_64_handoff.omg`. A table borrow and raw
address/page-count integers alone do not establish allocation ownership or
permission to release it. Use existing [allocation](../resources/allocation.md)
and [foreign-storage custody](foreign_storage.md) contracts to connect an issued
allocation to its allocator, exact range and release rights. The actual foreign
call must require the corresponding release authority, no conflicting live loans
or undisposed contents, and an available service under its protocol contract.
Successful release settles the allocation's return obligation; failure accounts
for the actual disposition, returning custody when the allocation remains live.

Acceptance includes successful release of an owned, releasable allocation and
rejection of fabricated allocation authority, wrong-allocator release, mismatched
address/count, double release, release with outstanding loans or live contents,
and use after service invalidation. Exercise the underlying boundary as well as
the public adapter: neither a direct leaf call nor Build selection may bypass
these obligations. A safe wrapper around an unrestricted raw leaf is insufficient.
Use existing qualification/custody and marshaling mechanisms, not new allocator
intrinsics, UEFI-specific checks, or arbitrary field-extraction recipes in the
binding.

Exercise supported interpreter routes in [native/Psi comparison tests](testing.md#comparing-native-and-psi-tests).
Unsupported bindings must refuse explicitly without native fallback; implementing a new
interpreter foreign-call route is not a prerequisite for retiring the legacy
surface. The migration removes both legacy table forms and their positional
handling from downstream consumers, not just their parser spelling.

## Sealed compiler intrinsics

Compiler intrinsics use the exact realization declaration, signature, selected
target, and sealed catalog entry with accepted package/toolchain custody.
An empty locator, lookalike symbol, or targetless plan supplies no catalog
identity. Physical nonreturning behavior does not establish semantic successful
termination; [boundary realization](../terminal-psi/boundary_calls.md#consumer-owned-settlement)
must preserve the canonical [ProcessExit requirement](../language/process_exit.md)
and its explicit terminal completion and exact arguments. The syscall, provider
name, or physical status encoding cannot supply or change that identity.

Named decision: `sealed-runtime-providers`, settled 2026-11-12. Ordinary task
runtime and interrupt/platform providers use real checked bodies, contracted
target instructions or legitimate admitted native bindings over narrowly
identified compiler primitives. Only exact primitives receive sealed custody;
an ordinary package cannot obtain compiler backing through `via`, an intrinsic
locator, a copied name/signature/source file or a same-shaped provider.

Existing core recognition of task activation requirements is preserved as
needed for plan checking and control transfer. Recognizing the requirement,
building an activation descriptor or accepting a signature is not supplying an
executor, hardware operation, allocation or execution custody. Unsupported
executable demand rejects explicitly, not as a fabricated result or no-op.

Retire false authored compiler-backing claims independently of delivering the
missing providers. Refusal-only tests and compile-only planning tests do not
complete runtime/platform implementation. Migrate each old numeric, worker,
device or runtime site by its actual contract to a checked body, a legitimate
native operation, or an explicit unsupported/rejection control. An invented
foreign symbol is no replacement for an invented intrinsic. Pure compiler
tests may exercise declaration/plan checking without presenting their stub as
a supported executable provider.

Every callable dangerous primitive also obeys
[initial-call authority](../resources/authority.md#initial-call-authority),
including low-level routes beneath a checked wrapper. Ordinary native admission
retains its exact assumptions and permissions. Provider selection requires
conformance with the selected contract.
The [provider delivery plan](../../drafts/designs/runtime_provider_authority.md)
requires both unauthorized-call negatives and working authorized providers.

## Exact requirement lifetime application

A checked implementation writes the complete trait application in `satisfies`,
with lifetimes first: `satisfies Reads<'scope, Item>::read`.
Its lifetime argument count equals the trait telescope, and each argument names
an active binder in the realizer's lifetime telescope. Repeated arguments are
valid. The declaration-order ordinal vector substitutes through the requirement
signature, inherited requirements, contracts, and evidence; it is not inferred
from incidental occurrences in the machine's signature.

A direct native binding has no extra realization declaration or fresh lifetime
telescope. Its designated requirement reference retains the requirement's full
binder schema and exact static application; concrete uses substitute their own
actuals under that contract, never the Build activation's regions. Derivation
retains binder identities and equality partitions in the native candidate,
calling plan, review, and artifact. Removing the forwarding declaration does not
erase or guess lifetime obligations from a native signature.

The exact requirement edge's public identity numbers distinct realizer binders
by first occurrence in trait-parameter order. Thus `[1,1]` becomes `[0,0]`,
`[4,2]` becomes `[0,1]`, and `[4,2,4]` becomes `[0,1,0]`. This equality partition
does not change under private binder renaming, reordering, or unused additions.
It applies regardless of machine visibility. A public machine's direct callable
identity and a whole conformance's public telescope separately retain their
declaration-order meaning; neither is the exact satisfaction edge.

Checked and opaque external rows use the same edge partition. Distinct borrow
contracts remain distinct even if physical signatures and bindings coincide.
This names the foreign promise, not proof that the implementation satisfies it.
The partition cannot reconstruct the actual signature substitution: retain the
full lifetime arguments separately wherever policy/signature checking needs them.

There is no lifetime constant such as `'static`; application arguments
are active binders. Adding constants would require a closed binder-or-constant
identity while keeping every telescope slot explicit. A lifetime fixed directly
inside a requirement, rather than declared as a trait parameter, has no slot to
supply. Runtime erasure is never permission to omit a declared application.

## Validation and identity

Before a value enters a provider plan, variant- and target-specific validation
checks required nonempty coordinates, forbidden terminators/bytes, ordinal
ranges, object-format encoding and versioning rules, target applicability, and
unused-coordinate zeros. The whole locator is normalized atomically. A consumer
cannot reconstruct binding identity by looking up its text.

Retain an auditable native-provider identity derived from the exact requirement
application, target, supplying immutable package, normalized locator, pinned
calling policy, and authored selection/evaluation provenance. Distinct owners or
contracts do not collapse because symbol bytes or signatures coincide. Retain
that identity, producer closure, and evaluation evidence through provider
planning, object relocations, image emission, replacement, and audit; the removed
forwarding machine is not a required identity anchor.
The requirement independently owns its evaluated
[calling-policy application](calling_plans.md#identity-and-selection). The
binding refines that application; it neither carries a separately selectable
copy nor reselects policy from a library or symbol name.

Constructing a binding grants no trust or selection authority. Structural
validation checks its declaration; admission supplies trust classification and
receipt. Build evaluates and records the complete locator atomically; it cannot
patch an admitted candidate's fields or manufacture derived plans. Changing raw
coordinates changes binding identity, forces reachable
final artifacts to relink, and requires fresh admission. Audit reports show the
actual coordinates, not a nominal name that may resolve elsewhere. There is no
parallel endpoint registry or self-authored trust metadata language.

## Operational coherence

The satisfied requirement supplies the public reach, suspension, blocking,
guarded-crash, and synchronous-entry ceilings. A checked realization derives
its behavior; an opaque realization supplies admitted facts and must refine
every ceiling. A Build locator expression does not repeat or weaken those clauses. A wrapper can
refine behavior or reduce trust expenditure but cannot erase abstract service
reach or the opaque premise on which its guarantee depends.

Blocking requires the caller's permitted ceiling and source acknowledgement.
Without selected finite-wait evidence, response analysis reports
`NoFiniteGuarantee(Edge(edge), UnboundedWait)`. The selected executor must satisfy
thread/apartment affinity. Synchronous callbacks obey the direct acyclic
[`invokes` graph](private_callbacks.md#registration-and-lifetime), not a graph
inferred from the provider's binary. A native binding's `invokes` clause, or
its omission, is its admitted claim about synchronous entry; its host calls
need no row. An unconstrained invocation ceiling cannot establish acyclicity. Over-approximation may reject uses; under-approximation of
an opaque provider is an unsound admitted claim.

Execution placement is ordinary provider/executor selection, not a foreign-call
disposition keyword. A dedicated pinned UI executor may perform a blocking
native call. A worker pool can take ownership of queued work and return a
completion claim to the caller. A detached in-process call retains its worker, storage,
and provider era until native return. Safely bounded recovery from a genuine hang
requires process isolation; an in-process worker cannot simply be killed.

Hosted direct calls use host-managed backing under the calling plan and provider
containment contract. Fixed-stack or freestanding calls need admitted foreign
demand or separately provisioned provider storage. A requirement ceiling is not
evidence that opaque code fits. A provider's enforced guarded capacity can supply
containment with abnormal overflow, not proof of successful completion. Admitted
demand and provisioned capacity are distinct: the binding admits that the leaf
uses at most its declared bytes, while a provider may provision more as
headroom, and headroom is never evidence that the code fits. A guard region
alone is defense; containment requires evidence that the boundary cannot be
skipped, such as a stack-probing discipline on the native code, together with a
declared failure contract for reaching it. A false demand premise obliges no
recovery; surviving one is the isolated provider's contract. This is not a
source crash cause for compiler-owned spills or a replacement for admitted
Omega stack backing. Exact contributions follow
[stack accounting](../resources/storage.md#stack-demand-and-backing); callback
preflight, arrival, switching, and underestimation detection follow
[entry stacks](../resources/entry_stacks.md#foreign-callback-entry).

## Floating control state

Native boundaries preserve Omega's canonical semantic floating controls for
`f32` and `f64`. A preserving binding proves the relevant masked MXCSR/FPCR
controls unchanged; otherwise its trampoline saves and restores them. Inbound
callbacks establish canonical controls before checked code and restore foreign
controls on exit. Sticky status flags are not part of the semantic invariant.
Directed rounding does not change ambient control state, and `Trapping` does
not unmask hardware exceptions. A target's flush-to-zero controls cannot remain
enabled when they violate Omega's gradual-underflow semantics.

The conservative outbound policy wraps every returning import or indirect
table call in an aligned save/restore envelope around the complete call sequence:
save before outbound allocation/staging, release outbound stack, restore, then
normalize a scalar result. Direct syscalls have no returning user-space
counterparty and need no such envelope. An admitted preservation proof may
justify omitting it. An inbound policy predicate alone is not evidence that a
callback envelope was emitted.

The envelope's restore writes the floating control unit, so it counts as use of
control state. Every hosted `ProgramEntry` ceiling and the
[permitted transitive machine-state use](calling_plans.md#plan-structure) of an
ordinary boundary `StatePlan` therefore include control state, as the UEFI entry's already does; the
hosted ABIs make these controls callee-preserved, like the callee-saved general
registers the ceilings list.

## Foreign shared-library exports

Named decision: `foreign-shared-library-exports`, ratified 2026-12-01.

A `BuildProduct::SharedLibrary { name }` ([project role](declarations.md#project-role))
builds a foreign-facing shared library (Windows `.dll`, Linux `.so`, or macOS
`.dylib`) whose exported C-ABI functions and immutable data symbols are declared
in `build.omg` rather than through source attributes or environment variables.
Packages keep their existing rule and bind no executable roots
([entry roots](entry_roots.md#slots)); Omega-to-Omega component libraries keep
`Build::export_provider` ([component publication](component_publication.md#selection-and-component-closure)).

Build records each target-keyed foreign export with `Build::export_native`,
mirroring `Build::bind_native`: the Omega side is an exact designated product
reference, and the foreign side is a closed typed locator carrying exact
fixed-byte `[u8; N]` wire names rather than bare strings or mangled-name
matches.

| ForeignExport case | Coordinates |
| --- | --- |
| `PeByName` | `export: [u8; SymbolLength]`, optional `section: [u8; SectionLength]`. |
| `PeByOrdinal` | `ordinal: u16`, optional `export: [u8; SymbolLength]`, optional `section: [u8; SectionLength]`. |
| `ElfVersioned` | `symbol: [u8; SymbolLength]`, `version: [u8; VersionLength]`, optional `section: [u8; SectionLength]`. |
| `MachOSymbol` | `symbol: [u8; SymbolLength]`, optional `section: [u8; SectionLength]`. |

Exported symbol names must be non-empty, NUL-free, and unique within the image
for that target. Reflection does not derive foreign ABI symbol names
automatically: renaming an Omega declaration must not silently change a
published C ABI, and target-specific section placement belongs in `build.omg`
rather than source-level section attributes.

Exported functions bind a boundary requirement that owns the inbound
[calling policy](calling_plans.md#authorship-and-evaluation),
[boundary ABI shape](boundary_shapes.md), and [external-root](external_roots.md)
obligations. Because a foreign host invokes the export without an Omega caller,
the boundary must not unwind an Omega crash into foreign frames (`crashes none`
or an explicit boundary abort policy), must establish canonical floating
control state on entry, and must treat host-supplied pointer arguments under
[foreign-storage custody](foreign_storage.md). An export that guarantees a callable
in a borrowed table specifies in its admitted inbound contract which field
implements which boundary requirement. The foreign caller must supply a table
that satisfies that contract. [Function-table bindings](#function-table-bindings)

Exported immutable data uses an ordinary immutable `CLayout<T>` or
`LayoutStorage<T, Policy>` declaration ([layout plans](../layouts/plans.md#representation-applications)),
not a new `static` keyword. The compiler evaluates the declaration once, emits
its bytes into the target's read-only or relro section by default (`.rdata` on
PE, `.data.rel.ro` on ELF, `__DATA_CONST,__const` on Mach-O) or into the
Build-specified target section, and adds the symbol to the image's native
export table (`IMAGE_EXPORT_DIRECTORY`, ELF `.dynsym`/`.gnu.hash`, or Mach-O
export trie).

When an exported `LayoutStorage` record includes
[`PrivateCallbackSlot`](private_callbacks.md#declared-native-destinations)
demands (for example, a C plugin descriptor struct holding function pointers
such as CLAP's `clap_entry`), Build binds each slot to a checked inbound
callback implementation. Native emission fills those slots at image-emission
time with ordinary base relocations (`IMAGE_REL_BASED_DIR64` on PE,
`R_X86_64_RELATIVE` / `R_AARCH64_RELATIVE` on ELF, chained fixups on Mach-O)
and pins every referenced callback as a process-lifetime external root.

This contract does not add ambient mutable `static` storage
([constants](../language/constants.md#materialization)). Per-instance state in
foreign-loaded libraries travels through the foreign API's explicit context
pointer or explicitly provisioned capabilities, never an unchecked `.data`/`.bss`
global slab.

