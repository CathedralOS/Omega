# Embedding and interpreted components

Embedding runs ordinary Omega programs through an interpreter library that consumes [Psi](../terminal-psi/product.md). It introduces no new source dialect, authority system, module system, or proof relation. Method names below describe API roles, not frozen SDK spellings or language keywords.

## Products and composition

A host depends on the interpreter and shared interface packages, and may also depend on the source compiler. Loading Psi never runs `build.omg`, fetches packages, compiles source, or grants filesystem or installation authority. Source compilation goes through the normal build request, root-selected backing, lock checks, and attenuated authority (including nested build files), and build permissions never carry over into runtime bindings.

Source modules and packages do not automatically become separate runtime artifacts; ordinary dependencies may be fused. An independently replaceable component requires the checked closure and stable slots of [component publication](component_publication.md), and its interpreted form can ship as a separate Psi artifact. Building that component uses its compilation context without guaranteeing whole-program rebuild avoidance or incremental speedup, and fused dependencies can widen the rebuild or replacement cohort.

Artifact acquisition stays separate from execution: bytes may come from memory, disk, network, or any authorized source, and loading neither requires a virtual filesystem nor treats one as an implicit module resolver. Native and Psi components share requirement and lifecycle contracts without necessarily sharing container formats, physical layouts, or provider implementations—native plugins still need their target ABI and container, and a Psi artifact is not a DLL.

## Loading and preparation

The [Psi admission contract](../terminal-psi/product.md#publication-and-separate-consumption) separates inspecting bytes from authorizing execution:

1. Inspection checks canonical form and structural validity under shared loading limits, requiring no execution trust and performing no execution-only descriptor or entailment analysis.
2. Execution requires either trusting the exact artifact and its producer, or admitting saved Psi for contained execution under bounded resources and host bindings enforcing the caller's grants. Preparation resolves required execution metadata and installation bindings before constructing an executable instance.

This splits codec work from preparation—it never allows skipping structural checks—and applies equally to public byte-loading APIs, module-start APIs, and CLI commands. Trusted immutable stage outputs may keep their existing authorization, whereas a decoded object or an artifact-supplied producer name can never forge authorization. Native realization always requires trusted input.

The receiving host sets resource limits for loading external Psi artifacts, including an optional maximum encoded input size. Shared loaders check encoded lengths and counts before allocating and enforce nesting and string limits. One total work budget covers decoding, canonical re-encoding, validation, and preparation (including descriptor analysis and bounded entailment); per-query caps never replace that total budget. Hitting a host limit returns a resource refusal, distinct from malformed input or a semantic failure, and receiving limits never force rediscovering the producer's source proofs.

Preparation attaches declaration-dependent restrictions, descriptor plans, and indexed lookups to the immutable program, reusing results already computed at load time when inputs match. Plans bind to the artifact, operation, type, path, domains, qualifications, and any layout or installation context they depend on; changing context invalidates and rebuilds affected plans.

Repeated dispatch performs neither proof search nor linear scans over declaration tables. A retained plan defines what to check without promising that future runtime values will pass: concrete checks on stored values still run on their defined paths, preserving the interpreter as an independent oracle. Bounds, liveness, permissions, and supported value predicates run under accounted resource limits; unsupported or exhausted checks refuse or fault cleanly without launching broader proof search. Ordinary computation on runtime data is unaffected by the declaration-lookup rule.

One interpreter runs these operation checks on every admitted execution. Producer trust controls admission and permission to optimize or lower, never a fast path that skips concrete safety checks.

## Target environments and execution engines

Windows, macOS, Linux, and Cathedral name target environments. `omega run` interprets Psi for the selected environment, while the Build test runner can also run compiled native executables on hosts that support them. An interpreter can run Linux-targeted code whenever its admitted host environment provides the required Linux contracts and instruction semantics.

Ordinary Omega provider bodies run with identical semantics in both engines, so most libraries need no interpreter-specific implementation—adapters sit only at external mechanisms, not at every machine or package. A portable filesystem binding can use a virtual provider, whereas an exact Linux syscall binding must keep its Linux contract, representation, and foreign identity without silently swapping in a convenient host call. Native/Psi comparison preserves those exact selections instead of mocking them; virtual-service tests separately exercise their declared service contracts rather than unselected OS implementations.

A Build running in the [stock sandbox](scoped_execution.md#build-sandbox-bindings) uses that environment's host bindings for files, output, and other admitted services.

Psi owns interpreted execution and the interface for installing and dispatching host bindings. Target-aware host adapters live outside Psi in Omega-owned host integration, reusing independent ABI, locator, and mechanism libraries rather than compiler drivers or producing stages. The host installs whatever adapters it admits; generic loading and execution need neither those optional adapters nor source recompilation. SDK packaging stays an engineering choice.

Normal entry execution installs every demanded provider slot in the selected closure, including possible dynamic calls. A guest can later load an [owned provider](component_publication.md#owned-runtime-providers) and call through its borrowed operation record, while static imports still require their selected backing. Missing adapter or target support blocks interpretation and names the missing requirement and demand—never falling back to native code, swapping services, or escalating authority. The [test runner](testing.md#execution-plan) may schedule both engines explicitly while keeping their availability and outcomes separate.

The [Build provider-readiness protocol](provider_selection.md#build-provider-readiness) allows an explicit staged lifecycle: reserve an exact static component slot before entry, hold the activation at its checked readiness crossing, install the independently admitted component, and resume that activation. Reservation grants neither supply nor host-adapter permission. Calling a pending slot rejects, running out of work budget never triggers installation, and installation cannot overwrite an existing binding. The component's entire callable closure is admitted before it runs; this is explicit scheduling, never speculation that an unbound branch won't execute.

<a id="standalone-execution-selection"></a>
## Standalone interpretation

`omega run main.omg` lowers the selected Product to Psi and interprets its entry; `omega run program.psi` admits saved Psi for contained interpretation without a producer-trust flag. Both share the same Psi program lifecycle and Product grants: by default the Product sees the caller's working directory read/write at `/`, with live networking and program launch off, and explicit run directory mappings replace that default mount ([standalone directory rules](command_line.md#runtime-directory-mappings)).

`--target` selects the environment whose contracts, provider closure, and host adapters the interpreter must satisfy—it still runs the interpreter. `omega run` enforces the selected target's actual entry contract without adding a synthetic record-lending slot or `--entry-ram` injection flag for hosted `ProgramEntry` ([entry roots](entry_roots.md#entry-shape-and-arrival-bridge)). Producer trust, target selection, and native providers grant no extra filesystem access. If any required provider cannot honor the directory grants, or if provider or target support is missing, admission rejects before any guest effects occur and names the gap. Source preparation follows normal package and Build admission. Use `omega build` to compile a native executable and run it on its target host; Build owns [comparison of registered tests](testing.md#comparing-native-and-psi-tests).

## Imports, exports, and provider slots

Each exact boundary-trait application is a static import/provider slot under [provider-slot realization](component_publication.md#provider-slots-and-era-entry). Guest code calls its requirements directly without carrying opaque routing values. The compile-time foreign locator stays separately named [`ForeignBinding`](foreign_bindings.md): it names a foreign leaf without bypassing provider admission or runtime authority checks.

Host and guest share exact interface declarations, and Build selects exported static entries and installed-call contracts under [entry roots](entry_roots.md). Every argument requires actual backing and established qualifications—machine names and mutable parameters never conjure hidden receivers, allocations, or default contexts, and requirement and implementation signatures match parameter for parameter. An admitted adapter supplies declared arguments rather than inspecting a function's signature to synthesize context. Neither `public` nor `satisfies` alone exports a callable ABI, and embedding treats `main`, `run`, and `Run` as ordinary names.

An instance's import roster lists every slot/occurrence, closed requirement application, and full contract. Multiple static roles use distinct applications or wrapper traits rather than same-typed source fields. Every demanded import must be bound before guest execution (except slots reserved under the Build provider-readiness protocol); missing, duplicate, wrong-instance, incompatible, ambiguous, or unauthorized supply rejects. Supplying a provider never transfers authority—operation arguments and receiver policy carry their own obligations.

The library provides typed import/export adapters and descriptions so embedders do not hand-roll dispatch. Generated adapters may be untrusted: admission rejoins exact declarations, applications, contracts, representations, and selected adapters. Display-name lookup resolves to that exact entry; strings, ordinals, and addresses alone prove neither compatibility nor call authority.

Guest boundary calls dispatch through the installed slot and its host adapter. Compiled adapters can invoke native host functions directly without per-call JIT codegen, while runtime-discovered native signatures require a checked ABI adapter rather than raw function-pointer casts. Host-to-guest calls must also satisfy the full entry contract: well-shaped scalars never establish preconditions, domains, ownership, or grants, which require static proofs, admitted evidence, or checked entry operations rather than auto-generated runtime validators. Native provider behavior stays an explicit trusted premise unless independently checked.

## Address observations

Ordinary [address queries](../language/counts_and_addresses.md#address-exposure) work on interpreted components: an executable machine yields a stable entry identity, and a borrowed storage location yields a runtime location identity. Code and storage encodings stay disjoint even across instances whose address values can meet, and existing interpreter IDs may supply them without adding a second registry. Proof-only entities with no executable body reject instead of returning fake entries or zero, and taking a machine's address keeps an otherwise uncalled body alive.

These values are neither host pointers nor native trampolines: querying them grants no host ABI adapter, indirect-call permission, byte-addressed memory model, or reflective edit capability. Native interop still goes through import/export adapters, and address values alone do not make pointer arithmetic or physical memory access valid. Interpreted assembly follows the [instruction execution contract](../language/assembly.md#interpreted-execution), including explicit mappings where physical geometry is needed. `code_layout::<Machine>()` cannot describe native regions for a purely interpreted body because none exist, while `size_of::<Value>()` and `align_of::<Value>()` report the selected target layout rather than the host interpreter's layout.

## Ownership and lifetime

| Library role | Responsibility |
| --- | --- |
| Program | Immutable admitted Psi, selected public descriptions, and execution metadata; shareable across instances. |
| Runtime | Host/provider context, bindings, guest instances and storage, activations, and outstanding resource custody. |
| Invocation | Control handle for one unfinished call and its continuation, with the access needed to resume it. |

Each instance owns independent guest state and retains its Program. Runtime-scoped instance and entry handles never alias a new instance after storage reuse. Host contexts may own application state or borrow it with an explicit lifetime; neither grants unrestricted access while guest loans exclude it. A long-lived runtime can reclaim a closed instance without tearing down other instances.

Boundary crossings preserve ordinary value rules:

- Scalars check against their exact carriers; records, sums, and arrays use checked representations rather than reinterpreting arbitrary host structs.
- Borrowed views keep their backing, access mode, and loan for their entire lifetime, including across permitted suspensions; owned transfers and compatible borrows need not serialize or copy every value.
- Host resources keep their exact owner, lifetime, and authority—no script-supplied integer can forge them—and guest values held by the host keep required instance or component custody alive.
- Erasure never permits reconstructing proofs, grants, linear resources, or qualifiers from metadata or raw bytes.

## Execution and interference

Starting and resuming share one execution mechanism (synchronous convenience helpers drive the same mechanism) with four distinct outcomes:

| Outcome | Meaning |
| --- | --- |
| Returned | Normal return and contracted disposition; returned values may still hold loans or component pins. |
| Paused | Work budget exhausted with a resumable activation and all obligations intact. |
| Waiting | An admitted asynchronous boundary operation holds an exact pending request and completion obligation. |
| Faulted | Failure with actual effects and custody preserved—neither normal return nor implicit rollback. |

Execution runs on the caller's thread unless the host provides an executor; no background worker, global engine, event loop, JIT, or async runtime is required. The interpreter's work budget cannot preempt a synchronous native call or cap its wall time, and decoding, checking, and storage need their own bounds.

A work-budget pause is an interpreter-safe stop—not source `suspends`, a call return, cancellation, or an invariant-restoring point. Live loans, flow facts, partially moved storage, invariant windows, and component pins remain active, blocking external inspection or mutation of affected values (even a write preserving a type invariant can break an activation's stronger flow facts). Metadata grants no borrow right, and queued edits must acquire valid access and satisfy their contracts when applied, not merely when queued.

Access exclusion tracks actual storage and obligations. A conservative wrapper may borrow the whole runtime exclusively across an unfinished call, but that is not the general model: a long-running guest must be able to invoke authorized component management and allow independently admissible work without returning from its top-level machine. Management runs through scoped authority, and ordinary host callbacks never get unrestricted mutable access to the runtime. Re-entry follows the [callback contract](private_callbacks.md) and respects all retained access and custody rules.

Resuming an invocation cannot swap its arguments or binding identities by passing a different handler. On independent slots, each entry pins its chosen implementation until leave while subsequent entries may pick a newly published one (returned sessions or retained dependencies can extend the pin). Holding an outer invocation never freezes every component's provider for that outer call's entire lifetime.

Pending host operations complete once against their exact request identity; completed effects never replay on resume, and rejection after a possible host effect neither rolls it back nor permits automatic retry. Dropping an invocation handle never cancels its unfinished activation or frees its loans—the runtime keeps all obligations until a valid disposition resolves them.

## Messages and callbacks

Both directions use ordinary contracted calls and values: direct queries/updates, host-to-guest events, bounded command/event queues, or admitted async completions. Queuing an event reports queue acceptance, not that the action executed. Delivery, capacity, backpressure, ordering, and completion are explicit library contracts rather than language-wide event rules. An idle guest runs only when driven by its execution mechanism—no hidden polling or background event thread exists.

## Reflection and debugging

The SDK exposes retained import/export descriptions and requested [semantic metadata](../language/reflection.md#runtime-descriptions-and-access-views). Selected schemas and checked adapters enable dynamic calls, inspectors, serialization, and editors. Dynamic lookup selects only an already retained entry; it cannot instantiate arbitrary generics or gain private access.

### Read-only export inspection

Independently compiled tools (such as generic inspectors loading saved Psi with no source) query explicit exports through a standard, read-only library projection (`{psi}/inspect.omg` for Omega hosts and the equivalent projection on `VerifiedComponent` for native hosts) derived directly from verified Psi rather than a second metadata format or new language syntax:

- **Stage-1 inspection before instantiation:** Verifying saved `.psi` bytes under caller-supplied size and work limits produces a `VerifiedComponent` without running `build.omg`, constructing an instance, executing getters, or granting execution trust.
- **Explicit exports only:** Enumeration lists only explicitly exported closed requirements ([`Build::export_provider`](provider_selection.md#independent-library-exports-and-owned-providers)) and their ordered operations (`inspect_component`, `export_count` / `export_at`, `action_count` / `action_at`, `parameter_count` / `parameter_at`, `result_of`, `effects_of`, `retained_schema`). Private helpers are never listed as selectable actions, while their authority effects remain accounted for in the verified closure.
- **Complete contract projection:** Each exported action reports its exact export/member identity and artifact/signature commitment (rejecting stale bindings after replacement even when display names and machine widths match), ordered parameters and optional result (canonical type identity, borrow/access mode, domain memberships, and schema availability), and effects (`reaches`, `blocks?`, `suspends?`, `crashes?`, `terminates`).
- **Build-selected schema retention and explicit unavailability:** Field-level `|reflect|::TypeSchema` graphs are retained only when the producer's Build opts in via [`Build::retain_export_schemas`](provider_selection.md#independent-library-exports-and-owned-providers), keeping non-scripting builds free of schema overhead. Every parameter or result schema reference carries an explicit `SchemaAvailability` tag—`Retained(schema_index)` (resolving to an immutable `|reflect|::TypeSchema`) or `Unavailable(Private | Opaque | Erased | NotRetained | TargetDependent)`—never silently omitting unavailable details or exposing private fields.
- **Zero authority; libraries own execution and UI metadata:** Export descriptions grant no invocation, read, or mutation permission, and a display name or `CallableInfo` never suffices to call code. Typed dispatch adapters, domain-checked mutators, and UI hints (such as units, labels, or widget ranges) belong to shared interface packages and libraries. A component without a typed adapter remains read-only inspectable through this projection, and any adapter-mediated edit still obeys legal access points (distinct from a work-budget `Paused` stop).

Safe embedding allows no arbitrary writes to live fields, locals, or instructions. Read and mutate live objects through exposed checked operations at legal access points. A detached editable document is unestablished and is not a valid instance of its type; constructors and updaters establish invariants and resource custody before returning established values. Internal Omega mutation still uses ordinary machines and borrows rather than wrapping every setter in a boundary trait.

Optional debugger metadata can show source locations, execution positions, and local/storage snapshots, clearly separating unavailable, erased, uninitialized, and unestablished data. Diagnostic views grant no typed values, callable handles, or resource authority, never run getters just to display values, and provide no write-and-resume escape hatch. Names, schemas, and debug metadata carry explicit retention costs; typed calls need no universal object header or global type registry.

## Closing and failure

Discarding a faulted or stopped guest follows four steps:

1. Block guest resumption and any new guest-originated host calls.
2. Request cancellation of outstanding provider operations under their contracts.
3. Reclaim interpreter-owned storage whose loans and cleanup obligations allow it.
4. Retain provider-held storage and obligations until completion or confirmed cancellation settles them, consuming late completions for settlement and cleanup without resuming the discarded guest.

Requesting cancellation alone releases nothing: an uncooperative provider keeps storage pinned and charged to the responsible host context rather than justifying premature free. Settlement uses normal completion, task, and custody protocols; completed effects stay completed with no rollback or instant reclamation promised, and containment audits cover this whole path.

Closing an instance blocks new entries and accounts for activations, returned handles, callbacks, child work, loans, claims, and required cleanup; rejection or Busy leaves custody intact. Shutdown releases host state only once outstanding obligations settle, and cleanup itself may require calls and execution budget.

Cancellation and restart depend on the actual disposition and containment contract. A faulted contained instance holding only disposable private memory differs from one holding a host lock, transaction, DMA loan, or registered callback: if an embedding cannot safely contain abandonment, reject that mode before granting such resources or require a wider custodian. Leaking memory never discharges external protocol debt, and neither a paused call nor a host destructor makes cancellation safe.

## Replacement and native equivalence

An interpreted component provider obeys the exact same installation, publication, entry, and retirement rules as a native provider, using admitted Psi and interpreter instances in place of native memory mappings—no separate component manager or weaker authority model.

```text
build source/dependency tree -> replacement artifact
artifact source -> authorized updater -> stage/admit
updater -> state disposition and publication
new entries -> new implementation
old activations/objects -> retained implementation until valid retirement
```

For shared routing, the application or its appointed supervisor owns update policy, migration, reset/coexistence, and continuity promises. Loading yields a candidate, and only the designated update authority can publish it; external editors submit candidates through that authority instead of patching interpreter state. A guest can hold update authority and manage subcomponents without returning from its own main invocation. Continuity-free publication can happen before old versions drain, while state continuity requires the chosen coordination or migration contract.

Editing source and recompiling is the normal update path. Direct Psi transformation is another producer whose output requires fresh host trust before execution or native lowering—authorization for old bytes never covers replacements. Preparation binds to the new artifact and context without requiring every unchanged byte to be copied. Neither reflection nor recompilation automatically migrates active continuations into edited code or retroactively discovers safe replacement cuts.

## Authority, evidence, and ownership of implementation

The receiving host admits providers and resources under its own policy, with no ambient filesystem, network, process, or loader capability. Descendants can only narrow supply—never turn virtual backing into real host access. A binding's type alone cannot contain malicious native code, so containment and provider trust stay explicit, and separate instances are not automatically OS sandboxes.

Standard structure, schema, input, authority, and execution checks always apply.

Psi owns source meaning, descriptions, and portable obligations; the interpreter owns execution against those obligations and installing supplied bindings; host/native adapters and component providers own realization and calling/storage correspondence across the Psi/Omega boundary (with target-aware adapters outside Psi as noted above). The CLI is a library client, not the embedding API. Test harnesses reuse this lifecycle with fresh instances and providers, while semantic constant evaluation keeps its separate admission regime. SDK packaging and method spellings stay engineering choices.

## Checked assembly and target environments

Interpreted components run supported checked instruction semantics rather than raw machine code, reusing interpreter operations for ordinary moves, math, and transitions. Block-local scratch registers and flags never leak implicitly across blocks or into surrounding generated code, whereas explicit values, authorized memory, and contracted target state persist across blocks and pauses.

The root selects and the receiving host admits the environment needed by the executable closure. External mechanisms use ordinary scoped bindings and state with no per-block wrapper needed. A modeled device, interrupt mask, or processor is not the host's hardware—live access requires real host authority, and simulation validates behavior under its stated model rather than native timing or real hardware correctness. Keep device mechanisms in environment providers and OS policy in the interpreted application, never in the compiler.

For [checked timing-state operations](../language/assembly.md#checked-timing-state),
execute the register reads, writes and synchronization against the selected
target context. Keep state distinct across activations and apply the
[parking rules](../resources/suspension.md#processor-timing-state) on an
actual worker handoff. A simulated timing bit establishes no timing
guarantee for the host instructions executing the interpreter.

The interpreter verifies instruction coverage and environment compatibility before execution and at component installation, rejecting unknown or unsupported effects without native fallback. Halt and external entry follow the target model rather than work-budget pauses, keeping pending effects across pauses without re-executing them on resume. The [assembly contract](../language/assembly.md#interpreted-execution) also governs ordering, state observations, faults, and realization evidence.
