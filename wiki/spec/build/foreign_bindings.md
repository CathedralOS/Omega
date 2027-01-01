# Foreign boundary bindings

Application code calls abstract boundary-trait requirements, backed either by
checked implementations or Build-owned native bindings—a foreign library,
syscall number, or firmware table is never an ordinary imported Omega module.
[Provider selection](provider_selection.md) picks the derived candidate. Defining
these contracts does not guarantee every target supplies every native route.

## Build-owned native binding

The owning package's Build binds an exact product requirement directly to a
typed native locator:

```omega
Build::bind_native::<WindowsAudioPlaybackIo::play_sound>(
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

A helper machine returning `ForeignBinding` is optional value computation, never
required boilerplate, while checked adaptation uses named implementations with
real bodies.

`builder` is the current activation's original mutable Build value, and `target`
is an exact validated target-profile reference—neither a declaration keyword nor
an observation of the realization target. One Build evaluation records explicit
target-keyed intent. Executable entries use
[`Build::bind(builder, slot, entry)`](entry_roots.md).

The requirement operand is an exact designated product-selection reference
carrying package/declaration ownership and static application. Build may hold it
until product discovery and checking resolve it without importing, running, or
making unresolved product source generally nameable during Build. Missing,
inaccessible, mismatched, or ambiguous references reject. Product rows never
install services into the running Build activation; Build-host readiness uses
the separate
[explicit provider route](provider_selection.md#build-provider-readiness).

Bindings are package-local: a service package records the raw native bindings
its checked provider closure needs, so applications select the portable provider
without repeating dependency DLL symbols or naming private raw requirements.
Defaults and overrides follow ordinary ownership, visibility, and precedence
rules; same-precedence conflicts reject instead of taking the last row or
silently replacing supply.

Build authors intent, not trusted evidence or executable ProviderPlan rows. The
compiler derives the native candidate, pulls the calling plan from the
[requirement](calling_plans.md#default-calling-convention), checks target and
locator against that plan, and requires admission of the foreign behavioral
promise under the complete contract. Neither building nor selecting a locator
proves behavior or grants execution authority; representation or protocol
changes require a checked adapter, not an asserted conversion.

Ordinary library packages follow
[their resolved package owners](declarations.md#ordinary-library-packages)
regardless of distribution. Only declarations genuinely needing compiler
realization keep sealed catalog custody and source/owner correspondence;
ordinary `system` wrappers do not become compiler-owned by living beside them.
Separate any needed primitive or entry bridge explicitly while preserving
checked bindings and contracts. Neither a bundled path nor a copied name,
signature, or source file grants sealed custody, and extracting the boundary
never waives verification of the compiler distribution or its sealed primitives.

## Locator values

`ForeignBinding<ObjectLength, SymbolLength, VersionLength>`
(`source/library/core/process/external_binding.omg`) carries compile-time native
locators as closed data, not runtime provider slots; a validated locator neither
selects a call nor grants runtime authority.

The locator operand is any compile-time expression producing a closed
`ForeignBinding<ObjectLength, SymbolLength, VersionLength>`. Each const length
is a `u64` byte count and part of type identity. Constructor/call inference
derives lengths from supplied fixed-byte values with unused coordinates zero, so
authors need not write byte counts or helper return types. In the example above,
the inferred type is `ForeignBinding<9, 10, 0>` (locator byte lengths—not
syscall numbers, arities, or calling conventions); wrong explicit lengths still
reject.

| Binding case | Payload |
| --- | --- |
| `DllImport` | One `DllImport<ObjectLength, SymbolLength, VersionLength>` locator. |
| `Syscall` | `number: u64`, validated against the selected target's syscall mechanism. |

Those two cases are the entire sum. Function-table bindings use the separate
`FunctionFieldBinding` operand below rather than a `VtableField` case, numeric
slot, or encoded field name. No `PointerFieldBinding` locator is added: turning
an embedded foreign data-pointer field into a checked `@Value` view uses
[freestanding table views](foreign_storage.md#freestanding-table-views)
(`Backed` plus `|access|::view_backing`) instead of a new binding
kind.

| DllImport case | Coordinates |
| --- | --- |
| `PeByName` | `library: [u8; ObjectLength]`, `export: [u8; SymbolLength]`. |
| `PeByOrdinal` | `library: [u8; ObjectLength]`, `ordinal: u16`. |
| `ElfVersioned` | `object: [u8; ObjectLength]`, `symbol: [u8; SymbolLength]`, `version: [u8; VersionLength]`. |
| `MachODylibSymbol` | `install_name: [u8; ObjectLength]`, `symbol: [u8; SymbolLength]`. |
| `WasmImport` | `module: [u8; ObjectLength]`, `name: [u8; SymbolLength]` (zero `VersionLength`). |

For ELF imports, `version: ""` requests ordinary symbol lookup without a
version requirement. The object and symbol are still required; a named version
remains a distinct, exact request and never falls back to unversioned lookup.

The case defines each byte array's physical meaning; they are not Omega names,
requirement keys, or independently replaceable fields. Quoted literals in
fixed-byte positions copy their exact source bytes (width mismatches reject),
and no evaluator reference or dynamically sized byte type crosses this boundary.

The sum grows only for a genuinely irreducible binding mechanism—it has no
`Value` or `Instruction` case and no `host:` mini-language.

Typed table/field bindings and the sealed intrinsic catalog keep their own
obligations separate from `ForeignBinding`. Foreign constants and offsets live
in checked target code and [layout plans](../layouts/plans.md); table calls name
validated fields rather than numeric slots; privileged instructions use parsed,
contract-emitting `asm`, not a second binding instruction language.

## Function-table bindings

When a foreign API exposes functions through a struct of addresses rather than
exported symbols, Build binds the requirement to one field of the table passed
at each call. The binding says where to load the function address; the
requirement's calling plan independently says which arguments the callee gets.

`Build::bind_native::<Requirement>(builder, target, binding)` accepts a
`FunctionFieldBinding` with two operands:

| Operand | Meaning |
| --- | --- |
| `table: ParameterInfo` | An exact formal of the bound requirement, selected with `\|reflect\|::parameter(Requirement::formal)`. |
| `field: FieldInfo` | An exact field of the borrowed table application, selected with `\|reflect\|::field(Table::field)`. |

The description borrows its reflected identity text; a Build naming the locator
type can bind its lifetime as `machine build<'selection>(builder: @mutable BuildPlan)`
and write `let locator: |native|::FunctionFieldBinding<'selection> = …`.

These are
[typed declaration selectors](../language/reflection.md#typed-declaration-selectors),
not strings, ordinals, runtime values, or executable machine selections. They
use designated product references to preserve declaration, application, and
signature/schema identity without importing or running product code in Build.
The formal must belong to the bound requirement application and may appear at
any position (never inferred from type or first-parameter convention). The field
must be a live, non-atomic `address` field of the borrowed table application;
for `LayoutStorage<Value, Policy>`, it names a semantic field of `Value`, with target
and representation fixing its physical offset under
[representation applications](../layouts/plans.md#representation-applications).
Wrong owners, applications, revisions, field kinds, and inaccessible selectors
reject even in unreached bindings.

The selected formal must permit reading the dispatch field and declare its
calling-plan role explicitly: either dispatch-only (no native argument slot) or
passed normally as well. Every other parameter keeps its normal mapping,
including private callback destinations; every semantic parameter is accounted
for and every native argument placed once. Build rows must match the
requirement's commitment without overriding calling policy or silently dropping
arguments (see
[table dispatch argument accounting](calling_plans.md#table-dispatch-argument-accounting)).

Boot Services-style calls read the function from the table and pass only the
remaining arguments; receiver-style calls may also pass the table or a separate
receiver. Both are argument mappings of one mechanism, not distinct binding
kinds, with no implicit `self` or receiver adjustment.

At runtime, evaluate arguments normally, load the field from the table, and call
that address under the validated calling plan. Build never reads firmware memory
or freezes addresses; different table instances may supply different addresses
under one admitted contract. Dispatch is a real memory read—its access,
lifetime, and observation obligations hold even for dispatch-only formals and
cannot be dead-code eliminated.

Loading an `address` proves neither callable signature nor permission to call
it. Admitted boundary and entry/handoff contracts must justify table provenance,
field-to-signature correspondence, foreign behavior, and protocol lifetime;
building a matching record or binding proves none of them. Firmware adapters may
establish entry environments, while table dispatch recognizes neither UEFI type
names nor special lifecycle rules on operation names.

An admitted physical entry, handoff, or foreign export contract may establish
provenance for a borrowed table: the caller supplies a live table with the
agreed layout and guarantees that the chosen field implements the named boundary
requirement under its calling plan and contract. An admitted
`FunctionFieldBinding` whose own table carries verified provenance likewise
establishes provenance for any child table or `Backed` region it issues along an
acyclic chain (such as COM interface queries or CLAP plugin factories).
Likewise, a checked table view produced by `|access|::view_backing` over a
`Backed` region whose issuing route is itself an admitted external, entry, or
table supplier establishes provenance for `FunctionFieldBinding` under
[freestanding table views](foreign_storage.md#freestanding-table-views). Omega
may rely on that guarantee across the borrow's lifetime—including through
helpers that forward it—while an independent table or unrelated backing with
matching type, layout, or address bits needs its own justification. Every call
still requires its declared reach and resource authority. Table validity and
operation authority are separate: calls missing table provenance or field
correspondence reject, as do calls lacking resource authority on a genuine
table. This requires no separate table-validity token or firmware issuance;
program-built tables remain valid whenever ordinary contracts prove the
required facts.

A table borrow plus raw address or count integers never proves allocation
ownership or release rights. Use [core memory](../resources/memory.md) and
[foreign-storage custody](foreign_storage.md) to bind each allocation to its
allocator, exact range, and release rights. A foreign release call must require
release authority, no conflicting live loans or undisposed contents, and an
available service; success settles the return obligation, while failure accounts
for actual disposition and returns custody if still live. Both raw leaf
requirements and public adapters must enforce these checks so neither direct
calls nor Build selection can bypass them—a safe wrapper over an unrestricted
raw leaf is insufficient.

Resolve formal and field once and store their exact identities and normalized
argument correspondence before ABI placement. Provider planning, native
emission, artifact validation, and supported interpreters consume that single
correspondence rather than rediscovering a dispatch prefix, retaining enough
declaration/signature/layout evidence to validate without source (offsets and
argument counts alone do not suffice). Unsupported interpreter bindings reject
explicitly with no native fallback.

This mechanism loads one field from one explicit table borrow; checked code
projects nested tables beforehand. Arbitrary pointer chasing, argument
reordering/conversion, C++ object-model adaptation, and converting raw addresses
into Omega callables stay out—real adaptation belongs in checked adapters.

## Sealed compiler intrinsics

Compiler intrinsics resolve from exact realization declaration, signature,
target, and sealed catalog entry with accepted package/toolchain custody; empty
locators, lookalike names, and targetless plans carry no catalog identity.
Physical nonreturning code never proves semantic successful termination:
[boundary realization](../terminal-psi/boundary_calls.md#consumer-owned-settlement)
must preserve canonical [ProcessExit](../language/process_exit.md) with explicit
terminal completion and exact arguments—syscalls, provider names, and physical
status codes never change that identity.

Task runtime and interrupt/platform providers use checked bodies, contracted
target instructions, or admitted native bindings over narrowly identified
compiler primitives. Only exact primitives receive sealed custody; ordinary
packages cannot acquire compiler backing through intrinsic locators, copied
names/signatures/files, or same-shaped providers.

Core recognition of task activation requirements stays where needed for plan
checking and control transfer, but recognizing a requirement, building a
descriptor, or checking a signature never supplies an executor, hardware op,
allocation, or execution custody. Unsupported executable demand rejects
explicitly—never as a fake result or no-op—and an invented foreign symbol
never substitutes for a missing primitive or provider.

Every callable dangerous primitive also enforces
[initial-call authority](../resources/authority.md#initial-call-authority),
including low-level routes beneath checked wrappers. Native admission keeps its
assumptions and permissions, and provider selection enforces contract
conformance.

## Exact requirement lifetime application

Checked implementations write the complete trait application in `satisfies`,
lifetimes first: `satisfies Reads<'scope, Item>::read`. The lifetime count
matches the trait telescope, each names an active realizer binder (repeats are
valid), and the declaration-order ordinal vector substitutes through signature,
inherited requirements, contracts, and evidence rather than being inferred from
incidental signature occurrences.

Direct native bindings add no forwarding declaration or fresh lifetime
telescope: their designated requirement reference keeps the full binder schema
and static application, and concrete uses substitute their own actuals under
that contract—never the Build activation's regions. Derivation preserves binder
IDs and equality partitions in the native candidate, calling plan, review, and
artifact without erasing or guessing lifetime rules.

The requirement edge's public identity numbers distinct realizer binders by
first appearance in trait-parameter order: `[1,1]` -> `[0,0]`, `[4,2]` ->
`[0,1]`, `[4,2,4]` -> `[0,1,0]`. This partition is invariant under private
binder renaming, reordering, or unused additions, regardless of machine
visibility. A public machine's direct callable ID and a whole conformance's
public telescope separately keep declaration-order meaning; neither is the
satisfaction edge.

Checked and opaque external rows share this edge partition, so distinct borrow
contracts stay distinct even when physical signatures and bindings match. That
names the foreign promise, not proof of compliance. Because the partition cannot
reconstruct full signature substitution, retain the complete lifetime arguments
wherever policy or signature checking needs them.

Omega has no lifetime constant like `'static`; application arguments are active
binders (adding constants would need a closed binder-or-constant identity with
every telescope slot explicit). Lifetimes fixed inside a requirement rather than
declared as trait parameters have no slot. Runtime erasure never excuses
omitting a declared application.

## Validation and identity

Before entering a provider plan, variant- and target-specific validation checks
nonempty required coordinates, forbidden terminators/bytes, ordinal ranges,
object-format encoding and versioning, target applicability, and zero unused
coordinates, normalizing the entire locator atomically. Consumers never recover
binding identity from raw text.

Retain an auditable native-provider ID derived from exact requirement
application, target, immutable supplying package, normalized locator, pinned
calling policy, and selection/evaluation provenance—distinct owners or contracts
never collapse when symbol bytes or signatures coincide. Carry that ID, producer
closure, and evaluation evidence through planning, relocations, image emission,
replacement, and audit. The requirement independently owns its evaluated
[calling-policy application](calling_plans.md#identity-and-selection); the
binding refines it without copying or reselecting policy from library or symbol
names.

Constructing a binding grants neither trust nor selection authority: structural
validation checks the declaration, while admission grants trust classification
and receipt. Build evaluates and records the locator atomically and cannot patch
admitted fields or manufacture plans. Changing raw coordinates changes binding
ID, forces reachable final artifacts to relink, and requires fresh admission.
Audits display actual coordinates, not nominal names that might resolve
elsewhere. There is no parallel endpoint registry or self-authored trust
metadata language.

## Operational coherence

Passing [secret data](../language/secret_data.md#execution-guarantee) across
an opaque boundary requires an admitted contract for the exact binding
covering classified inputs, results, writes, execution behavior and any
releases. Refuse an unaccounted flow. A public result or public write
derived from secret contents requires explicit release in that contract
and [Declassification reach](../language/effects.md#declassification).
Existing foreign execution reach, trust and authority checks still apply.

Crossing an opaque boundary during a
[protected timing interval](../language/secret_data.md#protection-and-restoration)
requires an admitted preservation guarantee for the exact binding or a
checked exit and fresh establishment around the call. Public arguments alone
give no preservation guarantee. Account for callbacks, nonlocal returns and
suspension. A foreign entry that needs active protection must have it proved
at entry independently of any particular caller's internal call graph.

The satisfied requirement sets public reach, suspension, blocking,
guarded-crash, and synchronous-entry ceilings. Checked realizations derive their
behavior; opaque realizations supply admitted facts refining every ceiling.
Build locator expressions never repeat or weaken those clauses. Wrappers may
refine behavior or reduce trust expenditure, but cannot erase abstract reach or
the opaque premise behind their guarantee.

Blocking needs the caller's permitted ceiling and source acknowledgement;
without finite-wait evidence, response analysis reports
`NoFiniteGuarantee(Edge(edge), UnboundedWait)`. Executors must match
thread/apartment affinity. Synchronous callbacks follow the direct acyclic
[`invokes` graph](private_callbacks.md#registration-and-lifetime), not one
guessed from binaries: a native binding's `invokes` clause (or omission) is its
admitted claim about synchronous entry (host calls need no row). Unconstrained
invocation ceilings never prove acyclicity; over-approximation may reject valid
uses, while under-approximating an opaque provider is unsound.

Placement uses ordinary provider/executor selection, not foreign-call keywords:
pinned UI executors can run blocking native calls, and worker pools can accept
queued work and return a completion claim. Detached in-process calls pin their
worker, storage, and provider era until native return; bounded recovery from a
real hang requires process isolation because in-process workers cannot safely be
killed.

Hosted direct calls use host-managed stack backing under the calling plan and
containment contract, whereas fixed-stack or freestanding calls require admitted
foreign demand or separately provisioned provider storage. A requirement ceiling
never proves opaque code fits; enforced guarded capacity provides containment
with abnormal overflow, not proof of completion. Admitted demand (the leaf's
declared byte bound) is separate from provisioned headroom (which never proves
fit). A guard region alone is defense—containment requires evidence it cannot be
skipped (such as stack probing) plus a declared failure contract. False demand
premises oblige no recovery; surviving one belongs to the isolated provider's
contract, never becoming a source crash cause for compiler spills or replacing
admitted Omega stack backing. Exact accounting follows
[stack accounting](../resources/storage.md#stack-demand-and-backing), and
callback preflight, arrival, switching, and underestimation follow
[entry stacks](../resources/entry_stacks.md#foreign-callback-entry).

## Floating control state

Native boundaries preserve canonical semantic floating controls for `f32` and
`f64`: preserving bindings prove masked MXCSR/FPCR controls unchanged, otherwise
trampolines save and restore them. Inbound callbacks install canonical controls
before checked code and restore foreign controls on exit. Sticky status flags
are excluded, directed rounding leaves ambient controls unchanged, `Trapping`
never unmasks hardware exceptions, and flush-to-zero cannot stay enabled where
it breaks gradual underflow.

The conservative outbound policy wraps every returning import or indirect table
call in an aligned envelope: save before outbound allocation/staging, release
outbound stack, restore, then normalize any scalar result. Direct syscalls have
no returning user-space callee and skip the envelope; an admitted preservation
proof may also omit it. An inbound policy predicate alone never proves a
callback envelope was emitted.

Because the restore writes the floating control unit, it counts as control-state
use. Every hosted `ProgramEntry` ceiling and the
[permitted transitive machine-state use](calling_plans.md#plan-structure) of an
ordinary boundary `StatePlan` therefore include control state—matching UEFI
entry and the hosted ABIs that treat these controls as callee-preserved like
callee-saved general registers.

## Foreign shared-library exports

`BuildProduct::SharedLibrary { name }` ([project role](declarations.md#project-role))
builds a C-ABI shared library or WebAssembly export artifact (`.dll`, `.so`, `.dylib`, or `.wasm`) whose exported
functions and immutable data symbols are declared in `build.omg`, not via source
attributes or environment variables. Packages still bind no executable roots
([entry roots](entry_roots.md#slots)), and Omega-to-Omega components keep
`Build::export_provider`
([component publication](component_publication.md#selection-and-component-closure)).

Build records target-keyed foreign exports with `Build::export_native`,
mirroring `Build::bind_native`: an exact designated product reference on the
Omega side and a closed typed locator carrying exact `[u8; LENGTH]` wire names on the
foreign side (never bare strings or mangled names):

| ForeignExport case | Coordinates |
| --- | --- |
| `PeByName` | `export: [u8; SymbolLength]`, optional `section: [u8; SectionLength]`. |
| `PeByOrdinal` | `ordinal: u16`, optional `export: [u8; SymbolLength]`, optional `section: [u8; SectionLength]`. |
| `ElfVersioned` | `symbol: [u8; SymbolLength]`, `version: [u8; VersionLength]`, optional `section: [u8; SectionLength]`. |
| `MachOSymbol` | `symbol: [u8; SymbolLength]`, optional `section: [u8; SectionLength]`. |
| `WasmExport` | `name: [u8; SymbolLength]` (zero `VersionLength` and `SectionLength`). |

Export names must be nonempty, NUL-free, and unique per image and target.
Reflection never derives foreign ABI names automatically: renaming an Omega item
must never silently alter a published C ABI, and section placement stays in
`build.omg` rather than source attributes.

Exported functions bind a boundary requirement owning inbound
[calling policy](calling_plans.md#authorship-and-evaluation),
[boundary ABI shape](boundary_shapes.md), and
[external-root](external_roots.md) rules. Because foreign hosts call exports
without an Omega caller, exports must never unwind Omega crashes into foreign
frames (`crashes none` or an explicit boundary abort policy), must install
canonical floating controls on entry, and must govern host pointer arguments
under [foreign-storage custody](foreign_storage.md). An export promising a
callable in a borrowed table names in its inbound contract which field
implements which boundary requirement, and the foreign caller must supply a
conforming table ([function-table bindings](#function-table-bindings)).

Exported immutable data uses ordinary immutable `CLayout<Value>` or
`LayoutStorage<Value, Policy>` declarations
([layout plans](../layouts/plans.md#representation-applications)) rather than a
`static` keyword. The compiler evaluates the declaration once, places its bytes
in the target read-only/relro section by default (`.rdata` on PE,
`.data.rel.ro` on ELF, `__DATA_CONST,__const` on Mach-O) or the Build-selected
section, and exports the symbol in the native export table
(`IMAGE_EXPORT_DIRECTORY`, ELF `.dynsym`/`.gnu.hash`, or Mach-O export trie).

When an exported `LayoutStorage` record holds
[`PrivateCallbackSlot`](private_callbacks.md#declared-native-destinations)
demands (such as a C plugin descriptor like CLAP's `clap_entry`), Build binds
each slot to a checked inbound callback, and image emission fills those slots
with base relocations (`IMAGE_REL_BASED_DIR64` on PE, `R_X86_64_RELATIVE` /
`R_AARCH64_RELATIVE` on ELF, chained fixups on Mach-O) while pinning every
callback as a process-lifetime external root.

This adds no ambient mutable `static` storage
([constants](../language/constants.md#materialization)): per-instance state in
foreign-loaded libraries travels via the foreign API's explicit context pointer
or provisioned capabilities, never an unchecked `.data`/`.bss` global slab.

### WebAssembly imports and exports

`DllImport::WasmImport { module, name }` and `ForeignExport::WasmExport { name }` obey strict WebAssembly target validation:

- **Target exclusivity:** `WasmImport` and `WasmExport` are valid only on the five WebAssembly profiles (`wasm32_wasi`, `wasm32_freestanding`, `wasm32_wasi_p2`, `wasm64_wasi`, `wasm64_freestanding`) and reject on ELF, Mach-O, and PE/COFF targets. Conversely, `PeByName`, `PeByOrdinal`, `ElfVersioned`, `MachODylibSymbol`, `MachOSymbol`, and `ForeignBinding::Syscall` reject on WebAssembly targets.
- **Coordinate validation:** Both `module` and `name` must be nonempty, NUL-free, valid UTF-8 byte arrays matching WebAssembly binary name requirements, with zero length on unused coordinates (`VersionLength = 0` for `WasmImport`, and `VersionLength = 0`, `SectionLength = 0` for `WasmExport`).
- **Uniqueness:** Exported `WasmExport` names (together with `memory`, any `ProgramEntry`, `cabi_realloc`, or `Build::export_provider` exports under their canonical `<package>::<requirement_application>::<member>` rule in [component publication](component_publication.md#webassembly-modules-and-components)) must be unique within each emitted `.wasm` module or component.
