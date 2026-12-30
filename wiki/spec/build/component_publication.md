# Native products and component publication

The component identity, authority, entry, custody, and replacement rules here also govern [interpreted components](embedding.md#replacement-and-native-equivalence). Native memory mappings and relocations apply only to native realizations, not to an interpreter. A source module is not automatically a component.

[Psi](../terminal-psi/product.md) is the portable compilation boundary. This contract separates compiling an artifact from publishing an installed component: writing artifact bytes to disk does not create a running installation. The deployment rules below apply to installed components rather than ordinary artifact serialization, and platform container layouts stay separate.

## Selection and component closure

Four concepts stay distinct: a package owns source naming and dependency reach; a requirement owns behavior; a component is an independently deployable realization with its closed graph of code, state, resources, and versions; and a boundary is a trust, ABI, or external-supply crossing. Marking a declaration `public` alone exports neither a component ABI nor a replaceable edge.

Provider selection defaults to Fused—omitting the mode matches `CompositionMode::Fused`. Only the root Build may request `Independent`; provider source, target defaults, and unique automatic selection cannot. Conflicting modes reject, and an operator family cannot mix modes across overloads. `Independent` is a semantic contract, not mere packaging: it requires a closed component graph, symbolic imports and exports, entry/leave and resource demands, and installation and replacement obligations. When those requirements are not met, reject rather than falling back silently to Fused.

Composition mode is compiler-owned build vocabulary; a user-defined value with the same name or shape cannot select it. Provider source declares satisfaction, never its own deployment, selection, replacement authority, or a wider envelope.

Slot identity is the exact closed requirement application. Independently selectable families use ordinary closed static arguments with nominal or declared-domain identity—never strings, ordinals, vtable indices, addresses, or artifact generations. One package may supply multiple independent roots.

For a standalone supplier library, [`Build::export_provider`](provider_selection.md#independent-library-exports-and-owned-providers) marks a satisfied requirement as an export root, deriving its export contract from that satisfaction and its imports from requirement calls leaving the closure. Concrete-identity edges stay inside, pull in their targets when allowed, or reject. Duplicable immutable dependencies may be shared or copied. Mutable state and linear custody have one owner: fuse them above dependent closures or mediate them through a selected service. Foreign-facing C-ABI shared libraries instead use `BuildProduct::SharedLibrary` and [`Build::export_native`](foreign_bindings.md#foreign-shared-library-exports); both share the PE, ELF, Mach-O, and WebAssembly emitters through explicit `FinalImage` export descriptors.

A component closure covers its implementation, helpers, stubs, constants, relocations, unwind and executable metadata, mutable state, continuation/frame pools, external registrations, selected providers and resources, outgoing requirements, versioned-state disposition, and every possible entry. Producer validation proves internal identity and custody do not leak; independent consumer validation matches every import to an exported requirement and its normalized calling, state, representation, and semantic contracts, without needing an omniscient source pass. Outgoing requirements include each provider's [realization inventory](../language/effects.md#direct-synchronous-invocation) of possible provider-slot calls. A portable requirement's `invokes` bounds entries, not that inventory; replacing a provider reruns entry and cycle checks over it.

Initial composition freezes an independent slot's replacement envelope: imports and authority, compatibility/observation profile, target semantics, resource ceilings, execution modalities, admission policy, and continuity rules. A runtime verifier can accept any candidate inside that envelope without rerunning the build. Widening the envelope requires a new owner-controlled composition—provider code and downloaded artifacts can never authorize it.

Calls across a replaceable boundary invoke ordinary requirements, not concrete machines. The same requirement may be statically selected and inlined elsewhere; no hot-swap call syntax is needed.

### Replacement granularity

Publishing a conformance makes exact static evidence or strategy selectable, not replaceable. Selecting executable code, layout, cleanup, or any runtime-bearing row creates a concrete closure edge, so changing that provider forces rebuilding already-built consumers. Erased proof contracts track theorem, proposition, exact-subject, and assumption dependencies without necessarily pinning runtime code, though reusing those judgments requires host trust in the exact producer artifact under [Psi admission](../terminal-psi/product.md#publication-and-separate-consumption); a theorem name or stored conclusion alone grants no trust. Independently updatable behavior crosses a stable requirement through its installed provider slot.

The compiler checks a requested cut via a least fixed point over concrete implementations, selected conformances, layout, cleanup, state, and custody edges. Any fused consumer joins the replacement cohort, along with its fused consumers transitively. The compiler proves the requested cut, reports an enlarged cohort for explicit owner approval, or rejects—never silently labeling a smaller cut independent. The cohort may span the entire program.

[Machine values](../language/machine_values.md) and [some packages](../language/some_packages.md) contribute their code/conformance, concrete layout, and captured-borrow custody edges to this closure. Because their uniform indirect representation has no global target or witness roster, adding a machine or a new `some` witness does not by itself alter every holder's layout. Actual code, contract, or layout changes keep their ordinary closure edges, pulling in Independent components only when those edges demand it.

Artifacts record attributable closure edges: source diagnostics cite the occurrence and span, while a source-free manifest names the consuming artifact, declaration, selected conformance/implementation, and the edge enlarging the cut.

## Verified component descriptions

The component-verification owner exposes a narrow consumer operation such as `verify_component(bytes, expected_subject, profile)`, returning an immutable `VerifiedComponent` with accepted assumptions or a structured failure (names indicate roles, not frozen signatures). Independent caller policy supplies the expected subject and profile; deserialization alone yields only an unverified candidate, and a producer-written completeness flag never establishes verification.

The verified description lists exact public slots and directions, closed requirement and calling contracts, all possible entries, outgoing authority demands, and checked custody and lifetime rules. For each explicitly exported provider slot, it projects the verified operation contracts (exact export/member identity, artifact and signature commitments, ordered parameters and result with canonical type identities, access modes, domain memberships, effects, and explicit `Retained` vs. `Unavailable` type-schema availability per [read-only export inspection](embedding.md#read-only-export-inspection)). It records the verification schema, semantic subject, realization evidence where available, and per-fact assumptions. Private bodies stay unselectable while their authority effects stay accounted for. Build-time [product references](scoped_execution.md#selecting-product-declarations-without-executing-them) are not complete component descriptions, since closure depends on generated source and provider selection rather than early authored declarations.

For a complete communication-authority profile, every reachable outgoing call or message path must map to a declared endpoint demand, a declared external participant/mediator, or an accounted physical mechanism whose contract allows no extra communication. Startup, constructors, callbacks, timers, cleanup, stored authority, and retained provider dependencies all count; hidden sockets and inherited handles cannot be brushed off as implementation details. Unknown coverage returns `IncompleteAuthority`, never an empty outgoing set, and build-generated annotations cannot shrink the verified inventory.

The verifier owns the code-to-inventory claim. Packages can compute instance graphs from those facts, while installers and providers establish actual slots; installation-dependent facts stay unresolved requirements until matched to exact receipts. Native emission checks the component description in memory, binding realization identity to target, image bytes, and export slot, and checking stack obligations for the emitted entry and its transport. Flat publication stages shared images beside the root and revalidates each against its content-addressed locator without emitting or requiring a separate description file.

Verification grants neither callable authority nor installation permission. Wrong subject, incompatible schema, invalid evidence, unaccepted assumptions, incomplete authority, and exhausted verification remain distinct failures.

`VerifiedComponent` is ordinary descriptive data carrying a verifier-established qualification under [authority rules](../resources/authority.md), not a new type category. Its assumptions travel inseparably with any consumption of its claims—copying public fields or a semantic key cannot forge completeness. Resource and profile admission re-check on each installation occurrence, and cryptographic digests detect tampering without discharging semantic premises.

Independent component admission and replacement rely on this verified description; reflection alone never proves the absence of hidden executable authority.

### Consumer acceptance and Build attenuation

The receiver chooses which environmental premises and physical permissions it accepts for an admitted component—no component approves its own demands. In a staged build, ordinary artifact production needs no receiver policy; a loader requesting verification supplies its policy at admission and enforces it at execution. In the [version 4 package workflow](../packages/acceptance.md#review-and-publication), consumer decisions live in the project lock.

Each accepted row keeps readable assumption or permission meaning along with exact component/subject, profile, package occurrence, and target scope where applicable. Digests commit to those canonical records; diagnostic hex strings, casing, or copied keys never establish acceptance. Missing, changed, stale, wrong-scope, or exceeded acceptance rejects under ordinary comparison and verification rules. Accepting an environmental premise never proves it true, turns it into checked reach, or grants installation, execution, callable, or host authority.

When checking a product for a receiver, Build can tighten that receiver's accepted ceiling. Omitting a Build restriction keeps the receiver's ceiling; an explicit empty restriction allows nothing in that category; any restriction wider than receiver acceptance rejects. Selection or restriction never grants new assumptions or permissions, and dependencies cannot approve them for the receiver. Checked reach, authority demands, and accepted assumptions keep separate meanings even when bounded by the same policy.

For every target under admission, verify that the complete selected closure's demands fit the effective Build ceiling and that ceiling fits consumer acceptance—including helpers, callbacks, initialization, constructors, cleanup, retained dependencies, and providers. Unused library code outside the selected product still receives ordinary source checking whenever the library is a [validation subject](validation_subjects.md), rather than in every consumer build. Saying "we will not use it" based on expected runtime behavior never removes a reachable demand; smaller closures must come from checked selection or guarantees. Attenuation neither alters a component's verified inventory nor hides unresolved runtime alternatives—opaque components keep their published demands unless accepted evidence proves a narrower product.

Build operations express product selection or attenuation only, never assumption approval.

## Candidate acceptance and resources

A deployment-agnostic checked capsule for one exact slot holds symbolic imports/exports, resource and lifecycle demands, target dependencies, and supporting evidence. A portable Psi capsule holds canonical Psi and reconstructed obligations. A native-only capsule supplies independently checkable native evidence (including or referencing any intermediate definitions it needs, rather than requiring a missing Psi product). Source and provider identities stay audit/correspondence data, not runtime routing carriers or protocol types.

An envelope may admit:
- verified Psi running on an interpreter proved against pinned semantics;
- checked target-native realization of that Psi (shipped or lowered locally);
- independently checked native obligations without a separate Psi artifact; or
- disclosed opaque-native executable-TCB admission (which has no reconstructible Omega semantic subject and is not simply broader capability reach).

Source correspondence, semantic safety, and executable realization are separate checks; producer identity or reproducibility substitutes for none of them.

[Build-level behavior exclusions](behavior_exclusions.md) are composition-level properties rather than narrowed public callable signatures, binding all entries, dependencies, and realizations under the receiving policy. Broad contracts never prove absence, though stronger verified evidence can. Required exclusions enter the installation and replacement envelope and bind all admitted bindings and future entries: any replacement introducing excluded behavior rejects unless a new owner-authorized composition changes the policy. Candidate code cannot drop exclusions or reuse receipts from a weaker policy.

Semantic compatibility and resource admission stay separate. Candidates publish realized stack, work, and machine-state demand with evidence, and runtime provision must cover the candidate before publication. Fixed resource ceilings enter requirement identity only when the contract promises replacement without reprovisioning; otherwise a larger candidate can be admitted after provisioning more resources within the owner's envelope.

Stack supply belongs to the provider. Precommitted stacks need enough capacity, and growable hosted stacks also need a probing/growth contract; unknown foreign headroom cannot admit a bounded root. Unconstrained renegotiation requires an independently provisionable execution domain, not necessarily a per-component stack. Static builds may rely on selected actual demand, while replaceable boundaries rely on public promises and candidate admission—never a prior provider's private proof.

<a id="bindings-and-era-entry"></a>

## Provider slots and era entry

Each exact closed boundary-trait application is a static provider slot. Source invokes its requirements directly (such as `Console::write(bytes)`). Checked source tracks the exact requirement application and call site, and provider planning records the selected supply for every demanded slot. Every call must enter one admitted realization; missing, ambiguous, wrong-target, incompatible, or unauthorized supply prevents entering code that needs the slot.

A boundary trait is never a data carrier, provider object, capability, or source-visible vtable, and the compiler never injects hidden binding arguments. Multiple static roles use distinct applications (such as `Console<Interactive>` and `Console<Audit>`) or separate wrapper traits, each bound independently by Build. Runtime multiplicity uses explicit domain data—handles, sessions, machine descriptors, or `some` packages—instead of cloning provider slots into generic binding objects.

Internally, the compiler may keep a provider-slot record linking requirement, selected plan, target, occurrence, lifecycle, and evidence—this is compiler metadata, not source data. Fused lowering may erase it into a direct call or inline body. Independent or replaced calls look up the statically named slot's current era, enter that era, and hold it until matching leave. Closing an era stops new entries, and reclamation waits for acknowledged quiescence. A racing entry lands in either the closing era or the new era, never neither; new calls see the published era while active calls and era-custodied sessions stay on theirs.

Satisfying a requirement does not give a provider hidden source-visible state. The installed era pins the provider's full static dependency closure, including nested boundary requirements and providers, as provider-plan structure rather than hidden source values. Exact-once obligations remain explicit linear sessions, registrations, completions, or shutdown handles returned by the protocol.

Provider-slot identity covers the requirement application, `CallPlan`, `StatePlan`, replacement guarantees, and `BindingEntryCeiling`, and the chosen `BindingEntryPlan` must fit that ceiling. Swapping providers need not rename the slot, but changing its ceiling does. Interrupt and bounded-context safety follow from complete entry/leave work, stack, suspension, blocking, reach/authority, and calling/state contracts—not an `isr_safe` flag. RCU, epochs, counters, and hazard pointers are runtime choices.

### Owned runtime providers

An application selecting a supplier at runtime holds a core `Provider<Requirement>` in ordinary storage, where `Requirement` is an exact closed requirement with a runtime-materializable [operation record](../language/machine_values.md#static-callable-selections). It owns callable access to one admitted, installed export and keeps that installation alive while accessible. Every constructed `Provider<Requirement>` is callable; represent absence with a normal sum type or exit on load failure before initializing the variable.

**Construction.** A successful `load_provider::<Requirement>(image, description)` binds that requirement's export to the installed realization backing its operations. Decoding image or description bytes yields only a candidate: admission verifies the description against the image, target, requirement contract, imports, resource demands, and receiver policy. Native placement requires its own authority and must finish [executable installation](executable_installation.md#placement-lifecycle). Projecting the bound export from matching custody is an ordinary checked operation, whereas establishing fresh admission and installation requires an authorized route under [authority rules](../resources/authority.md#establishment-routes). A description for one image cannot authorize calling another even when both export `Requirement`, and private code addresses, copied qualifications, or matching display names cannot construct a provider. Failure returns no provider and accounts for all staged resources. Receiver [native evidence and opaque-code rules](#candidate-acceptance-and-resources) apply here. Once built, `Provider<Requirement>` moves under normal ownership rules.

**Calling.** `Provider::get(@provider)` takes `@Provider<Requirement>` and returns `@Requirement` borrowed from that owner, projecting the operation record bound at construction. Each field keeps its nominal requirement, argument, result, reach, and call contracts with no implicit receiver. Extracted callables keep the loan across locals, helper calls, returns, suspension, and re-entry, so this conflict must reject:

```omega
let operations: @Console = Provider::get(@preview);
let write: Console::write_line = operations.write_line;
preview = next;                 // exclusive write conflicts with the later call
invoke write("still using preview");
```

**Replacement.** Once every dependent loan ends, the owner can move or overwrite `Provider<Requirement>` in a mutable place under ordinary [ownership and cleanup rules](../language/ownership.md). Loading the replacement before overwriting keeps the old provider intact if loading fails. No publisher call, assignment reach atom, or global readiness fact is needed, and a program can hold multiple exports of `Requirement` independently of the Build-selected backing of `Requirement::operation`.

This covers sequential replacement only. Outstanding callbacks, sessions, foreign registrations, or other users of old code or state must hold a borrow or own an accounted claim under the custody rules below; replacing a local value gives no automatic unload, state migration, or concurrent redirection.

### Returned values and custody

Call quiescence does not release returned sessions, descriptors, callbacks, cleanup plans, state claims, or handles that still depend on the producing era. Every such carrier is affine or linear, holds an accounted era pin, and has an unavoidable terminal disposition that releases it. `[copy]` cannot mint pins; checked duplication returns another non-copy carrier and increments the ledger, while ordinary moves transfer the pin. Affine cleanup releases pins on normal terminal edges; linear protocols release them exactly once. Admitted leaks or foreign retention keep an era live or quarantined (process exit needs no in-process reclamation). A copyable permanent gateway is legal only when it resolves through process-lifetime state and pins no era.

Views obey the same rule: every accepted use of a view into a producer's image or state requires checked retention of that backing so unloading cannot invalidate it. Detached or permanently retained backing can satisfy a [caller-chosen result lifetime](../language/lifetimes.md#caller-chosen-result-lifetimes). Backing tied to one era relates the view via a lifetime parameter to an input whose contract pins that era (such as a keepalive handle for the loaded image). Lifetime spelling alone proves no retention, and copying a view never mints an era pin.

Origin and current custody are distinct. Custody follows checked establishment even for transparent provider-local keys: moves, returns, and stores preserve it; consumption discharges it; transfer needs a named receiver's checked acknowledgement or an admitted boundary receipt. A postcondition alone never creates custody.

Root maps at durable roots and suspension points track claim-bearing places using canonical place liveness, without needing to instrument every local move or trace arbitrary objects. Dynamic containers preserve checked moves and terminal dispositions. Exact per-value migration also needs checked root enumeration; otherwise diagnostics may report only the holding container or component while pins keep the era alive until destruction. Retention diagnostics name the old era, claim, custodian, and most precise known holding path. Long-lived custody is sound—policy chooses wait, retention, authored transfer, or rejection.

By-value opaque crossings also require exact declaration, target-closed shape, movement, and physical finalization under [opaque representation composition](opaque_representations.md#evidence-and-composition). No migration theorem can reinterpret a live inline carrier under a new descriptor: rebuild its fused producers and consumers, enlarge the cohort, or reject. Stable indirect descriptors can hide varying provider backing while non-copy handles pin the interpreting era. Local machine descriptors cannot cross an independently reclaimable boundary; use a local proxy calling the service and return detached data or an explicit era-pinning handle.

A paused container can hold code descriptors and borrowed state inside `some` packages. Quiescence never lets a new callable reinterpret old state: drain the packages, keep their interpreting era, or consume their borrows, migrate or recreate state explicitly, and construct new packages. Removing an entry only transfers custody until the value and its loans are disposed of. There is no global roster to rebuild, yet live code, layout, and custody edges still constrain the replacement cut.

## Replacement and coexistence

Capture owns device, clock, scheduler, and other boundary reach. Replayable upgrade code runs on owned old state and captured context, writes an exclusive output, observes no shared or racing atomic state, and calls only deterministic providers—empty reach alone does not prove determinism.

Every old activation, continuation, state object, registration, authority, and device claim needs an explicit disposition: drain, era retention, migration, contracted cancellation/restart, redirection, or acknowledged transfer. Before publication, declare coexistence/drain policy, retention budget, state disposition, point of no return, and failure behavior on both sides, provisioning peak coexistence for retained eras plus the candidate. A runtime `max_live_eras` cap is a private resource limit, not a change to replacement semantics.

Continuity-free replacement routes new calls to the new era first and drains the old era afterward; resettable state needs no pause. Observable continuity is an explicit service promise proved via provider projections and migration theorems under the composition plan—no `HotSwappable` marker supplies it. For example, an editor can stage V2 while a read blocks in V1, publish V2 for new calls, and unload V1 once its calls, sessions, and callbacks drain. When both versions need exclusive ownership of one device, prepare V2, quiesce V1, and transfer custody under the cutover and recovery contract before publishing V2 (or keep device ownership in a long-lived device service across console replacements). Splitting source modules never transfers device claims.

If a cutover freezes entry, the service contract must allow waiting; otherwise the OS coordinates scheduler and caller topology. Pause authority threads linearly through a crash-free window or explicit supervisor recovery. Parked continuations hold resumable code and metadata until drained, cancelled, migrated, or admitted for indefinite retention. Routing cutover and reclamation are separate milestones, and independently reclaimable mappings must never share a page one owner expects to unmap.

For an independently deployed component with shared routing, initial composition defines the stable slot, initial supplier, and replacement envelope; installation supplies instance data and its owner delegates linear update authority for that occurrence. Replacing an owned local provider needs only exclusive access to its place. Candidates never publish themselves: the installer verifies the frozen envelope and returns staged custody, while publication, entry freeze, roots, retirement, and release remain operational Type-side tokens rather than erased theorem conclusions.

| Replacement tier | Existing session behavior |
| --- | --- |
| Drain/coexist | Old-era sessions finish without holder participation. |
| Explicit migration | Holder consumes its old handle and gets a new-era handle with transferred state and custody. |
| Stable object identity | A stable object table redirects the durable handle without holder cooperation. |

An era or local-key handle needs no generation counter for checked-code soundness while its claim keeps the era and slot unreclaimable, though generations can harden foreign or admitted holders. Stable-object preparation keeps calls on the old era; atomic cutover switches to new state while racing calls continue on the old era, wait boundedly, or return a declared retry as permitted. Stable identity gives handle transparency, not migration correctness.

### Shared services and executable trust

Replaceable components carry no duplicated ambient local runtime. Allocation, output, cleanup, and failure services live as explicit values or named process-static custodians outside eras, and registrations or queued callbacks keep the code they may enter. Each process-static service defines its key-collision and coexistence policy: duplicate rejection, versioned keys, or atomic handover. Atomic handover needs a non-replayed receipt binding service, contract, key, registrations, eras, and publication, retirement, and obligation-transfer facts—the framework never guesses policy.

Before publication, check the candidate's selected-provider executable-TCB manifest. The coexisting report unions profile-sealed era manifests with a separate process-static baseline while preserving attribution. One incomplete contributor makes the scope incomplete, and shared containment requires evidence from every contributor. Remove an era only after entry closes, all active entries, pins, and cohort holds hit zero, all dispositions complete, and a fresh release receipt is issued.

### Opaque retention and quarantine

Uncontained opaque component-local code can hide threads, callbacks, pointers, TLS, loader state, or global resources, preventing reliable native unloading. When reliable replacement is required, pick checked code, verified Psi on an admitted route, or enforced containment with a separately replaceable scope.

Foreign-retained callbacks must either target a process-lifetime current-era gateway or carry accepted unregistration plus independent unreachability and quiescence evidence. Direct registration consumes its external-root handle and returns it only after those checks (rejection preserves custody). A gateway makes the Omega target replaceable without making the opaque library reclaimable or its manifest complete.

Reusing an address mapping requires proof that no live authority can reach it—derived from closed entry, root, pin, and custody ledgers and dispositions, never pointer tracing (inert `address` and `Ptr<Value>` cannot recreate authority). Complete quiescence allows normal address reuse; incomplete drain or unknown opaque holders leave an unmapped reserved range until wider-domain retirement. Quarantine catches stale entries without settling locks, claims, or protocol debt, and repeated quarantines report attributed reserved-address loss. [Executable retirement](executable_installation.md#visibility-and-retirement) separates reclaimed W+NX placement from quarantined reservations.

## Deployment ownership

Deployment transactions, durable journals, storage sync, and restart recovery belong to runtime libraries or the OS. Omega defines no journal format, phase protocol, or rollback/roll-forward procedure, and neither compilation nor component installation requires one. Moving journal facts or era-roster reconstruction into a compiler representation does not make them compiler-owned.

Those runtime packages still obey ordinary authority and lifetime rules: reading a stored record never manufactures an installed-code capability or restores a spent one, and every installation or reclamation must satisfy its checked contract for the live occurrence regardless of recovery logs.

Omega owns normalized identities, contract and resource validation, relocatable artifacts, and generic entry/quiescence obligations. Cathedral or another runtime owns selection policy, provisioning, mapping cohorts, scheduler/device quiescence, era/drain limits, migration, rollback/retention, and concrete entry algorithms. No compiler-owned runtime provides them.

## Products and authority

| Product | Contains | Does not establish |
| --- | --- | --- |
| Canonical Terminal artifact | Exact semantics, optional debug data, and required product metadata. | Native target, installed provider, or publication authority. |
| Native artifact | Final object/image plus required realization metadata; internal production retains checked Terminal, provider, and realization links. | A duty to ship Terminal, output path, installed occurrence, progress receipt, or `InstalledCode` custody. |
| Native component candidate | The native artifact plus source-selected provider facts and pending component-progress manifest. | A second lowering route or runnable installation. |
| Installed runnable | Replayed installation plus real installed-code, provider, and progress custody for a live component era. | A fresh installation simply by recompiling. |
| Publication receipt | Exact installation/image/path binding and required file-mode validation. | Authority inferred from a filename or compact report ID. |

A source-free native producer takes canonical Terminal plus explicit realization inputs—never checked, typed, or source trees—and verifies, lowers, emits, and replays exact bytes. Unresolved or duplicate settlements, calls outside the selected requirement closure, target swaps, and object/image drift reject before producing any artifact.

Realization keeps the Terminal authority policy/review and all application and physical-child evidence required by the [boundary contract](../terminal-psi/boundary_calls.md#operator-applications-and-physical-children).

Direct native requests cannot drop pending component progress. A dynamic ELF request with a normalized interpreter selected by [build output configuration](configuration.md#elf-executable-loader-selection) keeps its Terminal/object/selection/evidence/image links inside a separate non-installable product; producing it grants no loader-policy, installation, publication, or execution admission.

Opaque callback companions stay exact by-value custody on both success and failure. Holding or validating them never implies source origin, registration, invocation, address, or lifetime authority; interpreting an admitted callback requires its separate source/realization join.

## Installed provider and progress closure

Installation seals the full set of selected provider plans—including plans not executed in this image—to exact installed occurrences and a domain-separated strong digest. Compact `u64` summaries are report coordinates only, never sufficient for acceptance.

A `ProgressProfile` receipt is valid only when its issuer occurrence realizes an owner-authorized boundary route and the receipt qualifies its exact subject occurrence (issuer and subject may differ).

Component closure checks every pending row and replays the manifest's domain-separated digest against the original manifest and exact evidence; structurally different inputs with matching compact summaries reject.

External-root summaries likewise keep exact validated roots, boundary/resource columns, provider exit assurance, installed occurrences, and the strong closure digest; compact root-policy or execution-summary equality grants no authority.

## Deployment transaction

Deployment takes the candidate along with independently acquired installed code, provider-occurrence bindings, progress attestations, and profile decision—compilation can never substitute for those authorities.

The transaction runs through installation claim, provider closure, progress closure, canonical installation finalization, and publication. Any failure hands back the current deployment carrier and every unconsumed input intact, and a one-shot registry claim never becomes reusable because a later step failed.

Runnable binding joins the Terminal object/image, canonical installation, linear `InstalledCode` claim, and opaque acceptance, verifying the selected provider closure even when no progress rows exist. That closure covers every static transitive provider dependency; replacing any member rechecks the whole closure, and cycles reject before publication. The live era holds registry and runnable custody until successful retirement releases them, and binding or retirement failure preserves custody intact.

## Visible component publication

The output owner consumes a deployment-finalized runnable—never selected plans or compiler trust labels—derives the target destination from the build output and sealed image filename, and delegates consuming publication.

For a flat application, use the final Build product name as the executable stem, with the target's suffix (`.exe` for PE, `.wasm` for Wasm, none for ELF or Mach-O). The name is a single filename component, never a path. Reject names that would address a reserved device. Choose the path before checking companion collisions and binding the installation receipt. An unnamed standalone build retains the target default (`omega-program`, `omega-program.exe`, or `program.wasm`). This does not rename packages, libraries, Psi artifacts, or Alpha tapes.

Publishing a flat executable replays the installation/image binding, stages the exact sealed bytes and executable mode, validates before atomic rename, and replays the visible file before reporting success. Failure returns the runnable and requested path for retry, and receipt replay catches subsequent byte or mode drift.

Flat installation v1 keeps its fixed `0` destination byte under the existing digest domain, needing no destination enum or optional second-copy receipt. Whole [macOS packages](macos_application.md) have their own scope and cannot reuse the flat executable receipt. Flat installation, output-kind, and general report checks remain independently required.

Reports keep the non-clonable published carrier, allowing borrowed inspection, validated path projection, or consuming transfer to the next owner; they must never collapse a failed linear transaction into diagnostics that drop custody.

Container assembly, metadata, signing, and other platform publication steps need their own artifact scope; an executable receipt alone never certifies an application package.

## Report and entry-bridge consistency

Output category is explicit rather than inferred from a path or `wrote_output` flag: native executable output requires publication custody, object-container output carries no executable receipt, and check-only produces neither output nor receipt. A failed native-custody check never downgrades into a valid object fallback, and written-output paths must match the receipt before reporting.

Program-storage bindings and bridges must match exactly: check-only bridges stay pending, native bridges carry final wrapper evidence, and object-only outputs carry no bridge. Final wrapper evidence must match the exact executable inventory, compiler-text derivation, function evidence, and boundary contract used for publication—valid evidence from a different image rejects.

Execution consumers read the report's verified executable path instead of guessing a filename under the build directory. Check-only, object-only, and inconsistent reports yield no executable path. In a bundle, the checked inner executable and package root maintain one verified relationship.

## WebAssembly modules and components

WebAssembly publication emits deterministic `.wasm` artifacts directly from verified closures without ambient runtime imports:

- **Core module publication (`wasm32_wasi`, `wasm32_freestanding`, `wasm64_wasi`, `wasm64_freestanding`):** `omega build` emits a deterministic `.wasm` core module whose imports and exports match only the admitted provider closure, `ProgramEntry` root, `Build::export_provider`, and `Build::export_native` (`ForeignExport::WasmExport`) declarations.
- **Provider export naming on WebAssembly:** Each `Build::export_provider` operation receives the deterministic export name `<package>::<requirement_application>::<member>` (for example, `output_api::Output::value`, or `output_api::Output<u32>::value` for a closed generic application), or `<requirement_application>::<member>` when the requirement has no named owning package. The name depends only on the public owning package name, closed requirement application, and member name—renaming the private provider implementation does not change the export coordinate. Collisions with `memory`, `_start`, `wasi:cli/run@0.2.0#run`, `cabi_realloc`, any `WasmExport`, or another provider export reject at build time. Structured provider operations use the target's checked WebAssembly calling convention (linear-memory parameter/result pointers on core Wasm, or Canonical ABI WIT lifting on `wasm32_wasi_p2`), and matching export names alone grant no authority.
- **Component Model publication (`wasm32_wasi_p2`):** `omega build` emits a Component Model `.wasm` binary together with a deterministic companion `.wit` interface description generated from the verified component description and closed import/export slots. The companion `.wit` describes the checked Omega contracts and never grants extra exports or authority.
- **Canonical ABI allocation (`cabi_realloc`):** Published `wasm32_wasi_p2` components export a verified `cabi_realloc(old_pointer: i32, old_size: i32, alignment: i32, new_size: i32) -> i32` function in the core layer so host or peer Canonical ABI adapters can allocate guest linear-memory buffers under bounded linear-memory custody.
- **Zero ambient imports:** Both core `.wasm` modules and `.wasm` components prohibit ambient imports. Every entry in the emitted import section traces to an explicitly selected provider, bound `DllImport::WasmImport`, or declared WASI slot in the verified component closure.
