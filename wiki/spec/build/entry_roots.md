# Target slots and program entry

[Target selection](configuration.md) fixes one profile per child activation. That profile's closed typed slots specify what an installable artifact must bind—the compiler never discovers an entry by name. After selection, [external-root admission](external_roots.md) enforces installed liveness and resource evidence.

## Slots

| Slot field | Contract |
| --- | --- |
| Identity and schema | Exact target-owned declaration and normalized schema. |
| Direction | `EnvironmentToProgram` external root or `ProgramToProvider` outbound service. |
| Binding shape | `ExactRequirement(requirement)`, `CompleteConformance(trait)`, or `EntryMachine(entry_shape)`. |
| Lifecycle | `BuildBound` or `RuntimeInstalled`. |
| Occurrences | Cardinality plus required, optional, and reserved indices. |
| Installation authority | Authority required to publish bound occurrences. |

Direction, lifecycle, cardinality, and indexing vary independently. Program entry, reset and interrupt vectors, callbacks, and providers share one binding model without collapsing into one kind. The slot—not the trait's current requirement count—fixes the binding shape. A consumer of an exact requirement may rely only on that requirement's contract, not conformance identity or unrelated trait laws.

Every required build-bound slot needs exactly one selection. A target profile can define mutually exclusive entry-root slots for different lifecycles—for instance, `uefi_x86_64::ProgramEntry` for a returning UEFI application behind the target adapter versus `uefi_x86_64::PhysicalEntry` for a freestanding UEFI image or OS loader—and an executable application must bind exactly one via `Build::bind`. Binding `PhysicalEntry` installs the loader directly as the external root under the target's physical arrival contract, so its transitive runtime `reaches` and `terminates?` follow normal Build and deployment admission rather than a closed adapter-trait ceiling ([UEFI entry and firmware handoff](uefi_entry.md#physical-arrival-and-semantic-roots)).

Only rows owned by the selected profile enter the durable child projection. Inactive rows must still resolve their profile and slot ownership, though they need no checking or backend support for that profile. Entry and calling-plan validation run on the selected child; [implementation availability](configuration.md#target-recognition-and-implementation-availability) is separate from recognizing a binding. Unknown profiles or slots, misattributed slots, duplicate active bindings, and missing required slots all reject with their offending identity.

Packages and libraries bind no roots. A `BuildProduct::SharedLibrary` binds Build-declared foreign exports instead of `ProgramEntry`, sending each exported function or static callback slot through external-root admission under [foreign shared-library exports](foreign_bindings.md#foreign-shared-library-exports). An artifact-only application also binds no executable roots and must instead satisfy [required artifact completion](scoped_execution.md#staged-products-and-failure). Runtime-installed slots stay open until installation checks the same shape, portable demands, target supply, authority, and lifecycle.

Picking a target profile selects the exact package and declaration defining its entry contract. Build picks the application machine for that slot, and the compiler checks it against that designated schema and calling policy. Adding another dependency—even with a byte-identical declaration—never replaces the profile's contract. Missing designated contracts and mismatched entry machines reject. Toolchains supply target profiles, while any package can define [calling policies](calling_plans.md#authorship-and-evaluation) from supported primitives without registering a new target.

## Source selection is not invocation

For an application `entry_example`, Build can bind `windows_x86_64::ProgramEntry` to `start` and separately bind `TestConsole` to Console. Neither binding runs application code. Build operations obey ordinary static-machine argument rules with no receiver-syntax exemption.

Root binding uses `Build::bind(builder, Target::Slot, Product::entry)`. The first argument borrows the activation's mutable Build value (which helpers may forward); the other two select the slot and entry without invoking either. There is no implicit Build argument.

Entry selection names an exact static machine—not a data instance or allocation request. An installed entry contract defines its arguments, and the arrival bridge must back each one from real storage; a mutable parameter never tells the bridge to synthesize its referent. Provider selection names an implementation whose satisfiers yield the plan. Irreducible native backing uses `Build::bind_native::<Requirement>(builder, target, locator)` under [foreign bindings](foreign_bindings.md#build-owned-native-binding), with no per-symbol forwarding wrapper. Both forms record intent without running product code or granting authority.

Only these designated toolchain operands resolve in the product context. They need no host import of the target implementation, host `use` imports cannot redirect them, and ordinary user machines with the same names get no special treatment. [Product-reference selection](scoped_execution.md#selecting-product-declarations-without-executing-them) specifies lexical visibility, restricted helper delegation, exact source/target identity, and cycle rejection for generated source or unfinished layouts.

The target always receives an explicit slot binding from Build, including when core binds `main` under [build-first entry selection](command_line.md#build-first-entry-selection). Data-owned machines, unique exports, and entry fields carry no implicit slot authority. Templates can emit ordinary bindings, and a test harness name override grants no slot, signature, calling-plan, or storage authority.

[Build-time test roots](testing.md#entry-contracts-and-ordinary-calls) follow the same storage and installed-argument rules below. Their runner roots stay separate from application target slots: registering tests neither installs them into the application nor promotes their bodies to trusted boundaries. A native test harness binds a normal executable entry instead.

## Entry shape and arrival bridge

The compiler checks the bound machine against the installed entry contract's parameters and result, and the platform adapter or embedder supplies each argument under that contract using ordinary values, borrows, ownership, and domain qualifications. Platforms may pass a checked byte slice for serialized input or separate shell arguments, leaving typed parsing to the application, while an Omega host can call an agreed typed entry directly.

Every target uses `Build::bind`. A project can bind one parameterless machine across targets or separate startup machines calling shared code. The [calling policy](calling_plans.md#authorship-and-evaluation) specifies control and physical value arrival, while the installed contract specifies backing and authority for that call. Any adapter presenting sized arguments must prove each length; reading NUL terminators, splitting command lines, or copying text belongs in explicit adapter or library code.

When an installed entry lends a foreign table, its contract must establish the backing, access, and lifetime of every exposed pointee. Indexed projections require the original view and an in-bounds index, returning a borrow tied to that view's provenance and lifetime. A count proves an index fits—it never authorizes a caller-supplied address or reconstructs an installed view ([foreign storage and lifetime](foreign_storage.md#inert-addresses-and-marshaling)).

A shared slice allows reads; an exclusive mutable byte slice allows writes within the caller's loan. For a live protected struct, the caller must establish domain qualification, permitted operations, backing, and lifetime for that occurrence. Casts and byte projections never unlock restricted fields, and filenames or numeric handle IDs never grant file authority. Missing backing or an unproved precondition blocks entry. Even a permitted issuer given a byte-identical copy of a firmware table still needs proof that the platform delegated operations on that specific table ([Access plans](../resources/access.md#access-rule-subjects) · [Mutable recasts](../layouts/recasts.md#shared-and-mutable-views) · [UEFI handoff](uefi_entry.md#firmware-api-authority-and-storage-grants)).

For a function table passed at entry, the admitted ABI contract can also identify which callable each field provides during that borrow ([function-table bindings](foreign_bindings.md#function-table-bindings)).

An entry shape specifies distinct physical and semantic arrival requirements, the boundary schema and physical contract package that own its generated arrival bridge and result map, visible parameters, and semantic result. Entries have no special storage or automatic context-construction mode. The installed contract tracks argument occurrences separately from physical arrival arguments, with no receiver flag, machine name, or data attachment involved. For example, hosted Windows `ProgramEntry` connects the physical arrival `WindowsProcessEntry::enter` (under `WindowsX86_64CallingPolicy`) to the semantic continuation `HostedProgramEntry::enter` via the `WindowsX86_64Application` schema's generated bridge. The physical Windows process entry has a `u32` result, while `HostedProgramEntry::enter` returns nothing. Normal completion maps to status zero after ordinary cleanup. On Windows the bridge calls `ExitProcess(0)` on the loader stack, restoring it first when the body ran on a private stack. This ends the process even if loader or foreign worker threads remain. An explicit `ProcessExit` selects its own status and follows its abandonment contract. Hosted `ProgramEntry` exposes no caller-lent record slot (and standalone `omega run` provides no `--entry-ram` synthetic record-lending flag); entry-lent borrows belong only to real embedder or firmware profiles (such as UEFI), while ordinary hosted programs own local storage in `main` and lend it explicitly. Physical arrival arguments stay hidden from source unless the installed contract explicitly declares and backs them.

The platform calling plan validates the generated physical shell, and the target entry shape validates the source signature. Resolve the slot first, then check source shape, then validate the physical, semantic, and storage calling plans—keeping all of them joined through component-progress/provider projections and backend storage consumers.

The environment passes physical values under its requirement; the target adapter validates them, installs scoped providers, establishes semantic arrival, and forwards only schema-declared arguments. Its result map covers both pre-handoff rejection and normal return without the compiler inventing meanings for platform handles. The combined bridge derives crash, reach, write, work, stack/state, introduction, provisioning, and provenance contracts and composes them with the application closure.

Application state uses the same storage classes as any other Omega code:

- Stack locals use ordinary construction, lifetimes, and cleanup, with total stack usage verified by WCSU against actual supply. ZII is an initialization rule, never an entry allocation mode.
- Static data follows normal placement, lifetime, and access rules; static backing never makes mutable state ambient or freely shared, though an exclusive owner may lend it explicitly.
- Installed entry calls may receive provisioned values or borrows (as in UEFI handoff). This is provisioning rather than a third storage class: the contract must prove backing, occurrence identity, qualifications, and authority before entry, and Build selection neither runs the call nor mints capabilities.

Heap-backed state stays ordinary library allocation. Any parameter omitted from the installed contract rejects—its type or mutable-reference shape never synthesizes a default object. Non-ZII state requires explicit construction, erased values follow normal [binding rules](../proofs/contracts.md#explicit-erased-bindings), and boundary services stay exact provider slots rather than provisioned application fields.

Storage assigned to application state or the active stack cannot also be forwarded whole: track the partition and forward only the disjoint remainder. Generated bridges undergo normal portable demand checking. Freestanding schemas may explicitly expose image and initial-storage roots; hosted source sees neither by default. Ordinary entry storage neither removes the target ABI startup bridge nor relaxes its custody rules.

Ordinary owners run cleanup on normal return, while installed arguments keep the caller/bridge's handback rules. Crashes keep their crash frontier, whereas a canonical [process exit](../language/process_exit.md) keeps its distinct external terminal outcome and abandonment contract. Returning from entry never implies other activations finished: the root/runtime contract must settle or transfer outstanding task and resource custody before physical exit, and the result map cannot hide abandonment behind the same exit syscall. Other roots, tasks, and handlers gain access only through explicit capability transfer, borrowing, or synchronized sharing. Hosted writable-image placement and freestanding storage partitioning must preserve occurrence, root lineage, backing, and initial exclusive borrows; knowing a value's size never creates a physical root.

Every demanded static provider slot records its source call occurrence, closed requirement application, schema, target, and selected plan digest; missing, incompatible, ambiguous, or unauthorized build-bound supply rejects compilation. Applications may also construct an [owned provider](component_publication.md#owned-runtime-providers) later in ordinary storage. For Fused slots, Terminal replay joins call demand and plan before erasing dispatch; Independent slots keep internal era identity without adding source context fields.

Calling an entry machine directly from Omega passes every argument explicitly with no provisioning privilege. Provider demands follow its checked call graph rather than a type-attached constructor. Automatic entry-context generation is not part of Omega.

## Authority, identity, and resources

Selection is separate from both runtime permission and optional machine annotations. For installation or deployment-compatibility checks, the root's application/deployment manifest or installed contract sets the complete permission ceiling, and admission proves:

```text
transitive runtime demand ⊆ manifest/installation permission ceiling ⊆ target supply
```

Omitting `reaches` on a checked machine requests inference without granting or revoking manifest permission, and a declared service ceiling never grants runtime authority. Omission from the manifest denies permission; omitting a provider selection alone does not. Rejections trace provenance back to the dependency, declaration, or selection introducing excess demand—even when only artifact evidence exists.

Physical contracts commit to exact target-contract source bytes via domain-separated BLAKE3 and preserve the target role; compact fingerprints are never identity. Source custody, designated package and schema, contract identities, and calling plans are checked independently. The UEFI x64 profile designates the UEFI target package's application contract: the standalone route verifies the byte-exact bundled contract, the package-aware route verifies the designated package instance and its contract source, and both replay the calling plans.

[Installed content](../resources/measure.md#installed-introduction-schemas) reuses these slots: only statically enumerable `EnvironmentToProgram` parameter occurrences may introduce domain-authorized fresh roots, while ordinary calls require existing lineage. Installation evidence never acts as a second source-authorization mechanism.

The compiler checks [WCSU](../resources/storage.md#stack-demand-and-backing) against target StackPlan supply. Ordinary build files do not set stack size—overriding target supply is deployment policy. Insufficient fixed supply reports the responsible call chain and requires changing the program, not flipping a build knob.

## WebAssembly entry roots and shadow stack

Each WebAssembly target profile owns a distinct `ProgramEntry` slot checked against that target's entry contract:

| Target slot | Published entry | Contract |
| --- | --- | --- |
| `wasm32_wasi::ProgramEntry` | `_start() -> ()` | Parameterless, resultless machine under `HostedProgramEntry::enter`; `ProcessExit` maps to WASI `proc_exit`. |
| `wasm64_wasi::ProgramEntry` | `_start() -> ()` | Same hosted WASI Preview 1 contract on `Address(64)` (`memory64`) linear memory. |
| `wasm32_wasi_p2::ProgramEntry` | `wasi:cli/run@0.2.0` (`run() -> result`) | Component Model CLI entry lowered through `WasmCanonicalAbi`. |
| `wasm32_freestanding::ProgramEntry` | Host-configured executable root | Freestanding module entry with no WASI runtime or ambient imports. |
| `wasm64_freestanding::ProgramEntry` | Host-configured executable root | Freestanding `memory64` module entry with no WASI runtime or ambient imports. |

For `BuildProduct::SharedLibrary` on any WebAssembly target, `build.omg` binds no `ProgramEntry` root and instead declares foreign exports through `Build::export_native` with `ForeignExport::WasmExport { name }` and/or component exports through `Build::export_provider`. Each export passes external-root admission and emits a typed entry in the `.wasm` export section; `Build::export_provider` operations use the canonical `<package>::<requirement_application>::<member>` naming rule ([WebAssembly modules and components](component_publication.md#webassembly-modules-and-components)).

Because WebAssembly's native call stack is opaque and unaddressable, the backend spills address-taken locals, aggregates, and borrowed views onto a downward-growing shadow stack in linear memory tracked by a mutable global `$__stack_pointer` (`i32` on `Address(32)` targets, `i64` on `Address(64)` targets). The compiler verifies shadow-stack WCSU across the closed call graph against the target's linear-memory stack supply and rejects insufficient supply with the offending call chain. Fixed activations (`park`/`step`) lower to explicit linear-memory state-machine frames inside the caller's byte view rather than swapping a hardware stack pointer.
