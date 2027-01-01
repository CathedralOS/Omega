# Build configuration and target selection

[Declarations](declarations.md) define project identity and dependencies, and [execution](execution.md) admits build work. This contract separates activation-scoped authority from durable build selections and per-target results.

## Activation filesystem scope

Each Build activation receives one immutable source root for its package occurrence and one fresh writable staging root for the build occurrence. Sponsored operations use compiler-owned facets rather than runtime filesystem services. Roots, handles, and rooted paths expire when the activation ends and cannot enter runtime data or the durable build result.

[Snapshot and staging semantics](scoped_execution.md#snapshot-and-staging-protocol) require an explicit captured inventory, deterministic logical observations, and append-and-seal files. Extra captured inputs get their own scoped roots; dependencies never inherit an ambient consumer tree or live-host authority. Any live-filesystem access must be explicitly admitted—never represented or cached as snapshot-isolated execution.

A facet binds canonical relative path bytes to a specific root occurrence; an erased qualification over bare bytes cannot substitute for that binding. The build rejects absolute paths, parent traversal outside the root, ambiguous membership, and symlink escapes before touching the host. Path-returning operations, including canonicalization, keep the same root or reject. `read_link` returns inert target bytes that require fresh checked resolution before traversal; code may inspect an outside symlink target without traversing it.

Writing a file in staging does not include it in compilation. Inclusion requires explicit handoff after successful evaluation and evidence custody; failure discards the staging root. Evidence paths like `/source/assets/font.bin` and `/output/font.bin` are serialization labels, not authority-granting prefixes. Identity records the root role, occurrence, and relative path bytes—never a host path or working directory.

## Durable result

A normalized Build records target, dependency, root, provider, test-group, behavior-exclusion, optimization, proof-work, and output selections consumed by later stages. It never serializes source or staging roots, handles, or admitted host-service authority. Image and application facts stay build-owned; signing-affecting versus publication-only metadata follows [application publication](macos_application.md).

Builds start with the [default selection of exact optimization rules](optimizations.md#exact-selection). Only the root's authoritative `build.omg` may adjust this set. Dependencies and embedding defaults cannot override it. Selection is independent of target, debug data, diagnostics, assertions, and packaging. Omega has no debug/release or O1/O2/O3 levels. [Optimization phases](optimizations.md#phase-and-product-boundaries) define phase names and fail-closed execution.

The selected target profile determines hosted or freestanding environment, default providers, and fault and resource supply—independent of mutable Build flags. The compiler lowers each requirement's [calling convention](calling_plans.md#default-calling-convention) for that target, defaulting to Omega's convention when none is declared or inherited. Project role, roots, dependencies, outputs, image intent, and provider selections stay build facts; target-qualified bindings pick facts without redefining target policy. The compiler checks [hardware authority](permissions.md#where-the-operation-can-run) separately per selected output, so a firmware binding never grants machine ownership to a hosted output in the same build.

## Proof-work policy

This policy governs automatic distributive product expansion in record-index compatibility proofs under [stable index identity and compatibility](../proofs/contracts.md#licensed-normalization) and in standalone mathematical laws.

The root `build.omg` may set `builder.proof.index_expansion_terms` to a positive `u64` (default `64`):

```omega
builder.proof.index_expansion_terms = 128;
```

The [required automatic discharge](../proofs/contracts.md#required-automatic-discharge) sits outside this budget—it has no configurable allowance and cannot be reduced.

This field is ordinary Build data, not a generic argument, source annotation, or keyword. It caps the resulting summands per attempted automatic product expansion—for both record-index compatibility proofs and standalone mathematical laws—not normalization steps, integer magnitude, or total proof cost; other sponsor work and storage limits stay separate. Zero rejects rather than meaning unlimited. Exhaustion in either case reports [code 38 (`proof_index_expansion_terms`)](compiler_request.md#outcomes) as `Incomplete` with the effective allowance, the required summand count, and the internal row of the unproved obligation.

Only the root may set or raise the effective allowance. Dependencies can publish expected discovery costs and mathematical claims, but cannot increase the root's grant. Normalize and record the effective value even when defaulted. Product discovery uses the admitted policy, while preflight and Build-stage checking use their already granted policy and never rely on a later setting to admit themselves. Record the effective policy on each sponsored discovery request under [staged execution](execution.md#admission-before-execution).

Policy provenance records the root/scope, limit, search algorithm and accounting version, attempted measure, consumption, and outcome. Keep the usage receipt or certified resource bound under [proof-work accounting](../resources/logical_work.md#proof-discovery-and-evidence-checking). Host speed, scheduling, and wall time never alter semantic outcomes. Running out of budget leaves an unproved obligation and emits a resource diagnostic—it never grants an equality, inequality, implementation selection, or runtime fallback.

Raising the allowance—with identical source, operations, assumptions, and sufficient other resources—must keep every smaller-allowance proof passing. Use an extensible search schedule (or equivalent preservation of prior derivations), not a budget-sensitive heuristic that drops earlier successes. More search can prove more compatibility, but never renames types, merges declarations, alters canonical matching, or changes specialization keys. Proof records and output bytes may still differ.

Published compatibility judgments keep their exact subjects and dependencies. Under [Psi admission](../terminal-psi/product.md#publication-and-separate-consumption), a host-authorized consumer reuses judgments from a trusted producer's exact artifact without rediscovering them, even under a smaller discovery allowance. Loading and preparation enforce their own resource caps and report resource refusal rather than failed theorem discovery. Local cached search uses ordinary usage-receipt accounting.

## ELF executable loader selection

Loader selection is ordinary build-owned output configuration rather than separate language syntax or a deployment framework. For a dynamically linked Linux ELF executable, `build.omg` can pick the exact interpreter path per output and target via `builder.elf_interpreter.<target>` (one byte-string row per canonical ELF target, `linux_arm64` or `linux_x86_64`, where empty keeps the declared default). An explicit path overrides the target or toolchain default; architecture alone never implies glibc, musl, or a specific loader path.

Retain the effective path and target in normalized output configuration and artifact/review inputs, including defaulted paths. The backend checks that the path is nonempty, absolute, and NUL-free, then writes it to `PT_INTERP`. Never probe the build host, require the path to exist on the build host, or silently copy the host's loader when cross-compiling. If a dynamic executable needs an interpreter and neither an explicit setting nor a declared default supplies one, reject with a missing-output-configuration diagnostic.

Statically linked executables need no interpreter and emit no `PT_INTERP`; Linux targets do not inherently require dynamic linking. Setting a loader path neither requests dynamic linking nor guarantees foreign import compatibility—the chosen runtime and imported libraries must still match the target environment.

The interpreter path states only what the executable asks the runtime environment to load. It never authenticates the file at that path or grants installation or execution authority, which remain governed by [receiver admission](permissions.md#artifact-production-versus-receiver-admission).

## ELF load segment alignment

A Linux ELF executable must load under every page size its target kernels support, not just the build host's page size. `linux_arm64` kernels use 4 KiB, 16 KiB, or 64 KiB pages, and the x86-64 psABI allows up to 64 KiB pages. Every `PT_LOAD` segment in a static or dynamic executable must therefore set `p_align` to 64 KiB, start at a file offset and virtual address that are multiples of 64 KiB, and never share a 64 KiB page with another load segment—otherwise the kernel rejects or overwrites the mapping.

<a id="target-cpu-feature-policies"></a>

## Target CPU feature policies

Target CPU extension availability is configured per target row in `build.omg` using each architecture's closed `Feature` enum from `{omega}/language/core/hardware/<isa>.omg` (for example `|x86_64|::Feature` on x86-64 targets and `|aarch64|::Feature` on AArch64 targets; see [CPU-feature obligations](../language/assembly.md#cpu-feature-obligations)). Passing a feature from the wrong architecture is a compile-time type error.

Each ISA extension on a target row takes one of three policies:

| Policy | Meaning | Default |
| --- | --- | --- |
| `Runtime` | Permitted to compile behind a runtime `transition` on `|<isa>|::cpu_supports(...)` (or an explicit `crashes? Trap` route); not assumed present unconditionally. | Default for all non-baseline extensions |
| `Guaranteed` | Assumed present on every machine running this realization: `|<isa>|::cpu_supports(feature)` folds to `true`, discharging `requires` and disproving `!cpu_supports(...)` crash routes with no runtime probe, stripping dead fallback arms, and allowing unconditional backend codegen. | Default for baseline extensions (`Sse2` on x86-64, `Neon` on AArch64); presets `Baseline` and `AvxFma3` remain supported |
| `Disabled` | Assumed absent or forbidden for this realization (for example kernels, UEFI early boot, or avoiding AVX-512 codegen): `|<isa>|::cpu_supports(feature)` folds to `false` so probed `transition` arms are dead-code-stripped with zero codegen for that extension, and any unprobed instruction requiring it is rejected at realization. | Opt-in only |

Implied features follow the ISA catalog automatically: marking an extension `Guaranteed` guarantees every prerequisite it implies, and marking a prerequisite `Disabled` rejects any contradictory `Guaranteed` setting on a dependent extension in the same target row. Target CPU feature policies stay build-owned per target row and never probe the build host.

For [processor timing state](../language/secret_data.md#admission-and-establishment),
`Guaranteed` covers availability only. On AArch64, DIT access (`Dit`) and
the speculation barrier (`Sb`) have separate feature requirements. Neither
implies an active DIT interval. A `Runtime` policy needs a checked supported
path before relying on either feature. A `Disabled` feature cannot supply
protection. OS-managed state needed by a timing model requires the exact
platform admission even when the instruction set is guaranteed.

The x86-64 catalog treats `Sse4_2` as implying `Popcnt`. A target can also guarantee `Popcnt` alone. `Lzcnt` requires its own guarantee or runtime probe, independent of `Bmi1` and `Avx2`. Each of `Avx512Vbmi`, `Avx512Vbmi2`, and `Avx512Bitalg` implies `Avx512bw` and its prerequisites.

The `macos_arm64` baseline guarantees `Neon`, `DotProd`, `Pmull`, `Sha3`, `Lse`, `Fp16`, `Rdm`, `Crc32`, `Aes`, and `Sha2`. `Sve`, `I8mm`, and `Cssc` remain optional.

The x86 deployment preset `X86DeploymentFeatures::Avx512F` guarantees AVX-512 Foundation and permits 512-bit FP32 arithmetic. The `Avx512Vnni` preset also guarantees AVX-512 VL and AVX-512 VNNI, permitting EVEX byte dot products at both 256 and 512 bits. The `AvxVnni` preset guarantees the separate AVX VNNI extension for VEX byte dot products.

## WebAssembly targets

Omega defines five concrete WebAssembly target profiles, each requiring its exact canonical name:

| Target profile | Address width | Environment | Emitted artifact |
| --- | --- | --- | --- |
| `wasm32_wasi` | `Address(32)` (4-byte pointers, align 4) | WASI Preview 1 (`wasi_snapshot_preview1`) | `.wasm` core module |
| `wasm32_freestanding` | `Address(32)` (4-byte pointers, align 4) | Freestanding (zero ambient imports) | `.wasm` core module |
| `wasm32_wasi_p2` | `Address(32)` (4-byte pointers, align 4) | WASI Preview 2 / Component Model | `.wasm` component + companion `.wit` |
| `wasm64_wasi` | `Address(64)` (8-byte pointers, align 8, `memory64`) | WASI Preview 1 (`wasi_snapshot_preview1`) | `.wasm` core module |
| `wasm64_freestanding` | `Address(64)` (8-byte pointers, align 8, `memory64`) | Freestanding (zero ambient imports) | `.wasm` core module |

The compiler rejects bare `"wasm32"` or `"wasm64"` because address width alone leaves the entry contract, ABI policy, and host-service surface unspecified. All five profiles use little-endian byte order and 64 KiB linear-memory pages.

## Test groups

[Requirement-based tests](testing.md) register product machine requirements via `builder.tests.group::<Requirement>()`. Each enabled group collects package-local concrete satisfiers and runs them on Psi before publication succeeds. Groups configure providers without adding authority: root grants can only narrow, and selecting a real provider cannot escape virtual backing. Both group and global `disabled` flags default to false. Registering no groups means running no automatic tests—never an implicit core/system dependency or hidden group. Group selection belongs to evaluated build configuration and never alters target-independent dependency requests or the final join.

## Behavior exclusions

The root can require the selected product to exclude specific crash causes, abstract boundary services, or physical authority classes. Exclusions are empty by default, combine monotonically by union, and act as evaluated product-admission rules independent of provider permissions and callable contracts—not dependency requests.

[Behavior exclusions](behavior_exclusions.md) specifies the full execution scope, evidence, failures, and installation rules. A verified composition can satisfy a stricter exclusion than its public declarations promise without altering those declarations or letting them satisfy narrower requirements. Ordinary source checking still enforces every contract, and exclusions imply no debug/release mode, assertion primitive, or new crash cause.

## Exact target requests

Omitting target selection defaults to the host target profile (resolved to the concrete host target before semantic evaluation). An explicit selection takes one profile or a nonempty set, deduplicated into canonical order; it narrows realization only, never checking. The compiler rejects `all`, `*`, empty explicit sets, and inference from source or dependencies. Abstract/local catalog modes and inactive bindings never imply deployment intent and realize only when explicitly requested. Authored target-policy or activation declarations are not valid source syntax and never define a support matrix.

A CLI Host shorthand resolves to concrete targets before semantic evaluation; Host is not part of artifact identity. A Build never observes a single selected target: target-dependent settings live in target-keyed rows, and dependency requests cannot branch on target. Target schemas and observation vocabularies are closed and toolchain-owned; concrete profiles come from validated target packages in the toolchain closure rather than authored reinterpretation or a fixed compiler enum. Always use exact canonical spellings, not aliases like `windows_x64` for `windows_x86_64`, or bare `"wasm32"` / `"wasm64"` for the five concrete WebAssembly profiles (`wasm32_wasi`, `wasm32_freestanding`, `wasm32_wasi_p2`, `wasm64_wasi`, `wasm64_freestanding`).

Admissibility follows product role and output mode: an executable application needs its selected ProgramEntry, whereas an artifact-only application needs completed artifacts and rejects executable root or provider selections. A component closes its declared slots, and a library or target-neutral artifact never acquires a native entry just to pass checking. Artifact-only mode still binds an explicit target rather than implying target-neutral identity. Target semantics, ABI/layout, resources, and reach must all validate—mechanical closure rather than a substitute for human testing, with every target assumption checked as a fact.

### Target recognition and implementation availability

Recognizing a target profile and its slot identities does not require implementing its checking or backend. Inactive bindings to a recognized profile need no backend for that profile, though unknown profile names still reject rather than turning inactive. Selecting a profile requires an implementation of the requested operation; if unavailable, the compiler reports a target/product not-implemented diagnostic instead of succeeding or emitting a fallback artifact.

For example, a native compiler recognizes inactive `alpha_bootstrap` bindings when compiling the Omega-written compiler for a native target, yet may report Alpha compilation as not implemented when explicitly selected—bootstrapping needs no Alpha backend in the host compiler. Profile and slot identities remain target-package facts; never build a parallel bootstrap selector or infer backend support from the presence of inactive declarations.

## Multi-target compilation

One compilation serves all supplied targets, running Psi once per address width (`Address(32)` vs `Address(64)`): source loading, parsing, resolution, typing, checking, proofs, and Terminal Psi emission never observe which target within that width is being realized. When every selected target shares one pointer width, Psi runs once for the entire `Product`; when a `Product` spans both 32-bit and 64-bit targets, Psi checks each address-width partition separately. The compiler still resolves, types, checks, and publishes every supplied named implementation under its declaration identity, even when not selected for realization, so a Windows build never hides a source error in a macOS implementation. Targets are Build and toolchain data, not source modifiers.

Because target-neutral source semantics partition cleanly by address width, a single multi-target compilation can select both 32-bit (`Address(32)`) WebAssembly targets and 64-bit (`Address(64)` WebAssembly or native) targets simultaneously. Target-dependent pointer sizes, fat-descriptor layouts, address-representation checks, and ABI rules run independently per selected Build row without leaking one target's pointer width into portable semantics or another target's realization.

Universal source checking does not force layout generation for unused targets. [Demand-driven layout formation](../layouts/plans.md#layout-demand-and-validation) computes concrete geometry only for actual consumers, entries, and selected Build-row closures. A row for a target outside the realization set still demands its applicable layouts, whereas a body reached by no row or entry does not materialize layouts for every target simply because it was source-checked. Later consumers must validate exact applications before use.

Build evaluation also runs once for the entire compilation and cannot branch on a single target. Target-dependent selections—provider plans, program entry, subsystem, application intent, opaque representations, grants, and behavior exclusions—live in target-keyed rows of that one Build. Rows for targets outside the realization set are checked and kept, not realized.

A constant that folds through a provider (a const application of a boundary operator or requirement backed by a checked body) belongs to the single checked program and cannot vary across targets. Every realized target's row must pick the same provider for that application so Psi folds it once; disagreeing rows reject the application and name the diverging targets. Realizing one target, or selecting one provider across all targets, satisfies this automatically.

Realization runs per target, defaulting to the host target profile; `--target` narrows realization to the explicitly selected target profile(s) and never narrows checking. For each realized target, Omega resolves every required provider from that target's Build row and checks its transitive closure against the requirement and the target's ABI, import, layout, and ISA rules. A missing, ambiguous, or incompatible row fails only that target's realization—not portable semantics or other targets. The compiler reports one outcome per realized target without letting one failure hide another. Aggregate exit codes and human summaries are orchestration, not support, audit, or completeness evidence.

A fat or universal artifact is an explicit envelope wrapping independently committed realizations. Cross-compiling several targets in CI or checking without native emission never defines a language support matrix.

Build owns selection between explicit requirements and named implementations. Callers rely solely on the requirement's public contract—never a selected implementation's private guarantees or a synthesized intersection of alternate bodies.

## Directional wire compatibility

The root Build may call `Build::require_wire_compatibility::<Edge, Lineage, Local, Peer, ...>(builder);`, borrowing that activation's original Build. Executed calls (including via helpers) register demands; unexecuted calls demand nothing. Only the directional facts listed after the first four type arguments are enforced. The compiler evaluates them against published schema, codec, unknown-member, canonicalization, and `FormatMigration` evidence, reporting every fact and rejecting any unmet demand. This expresses channel or store deployment policy rather than version metadata baked into the two data types.

The first four arguments name the edge, lineage, local schema, and peer schema. The remaining arguments come from this closed set:

| Fact | Demand |
| --- | --- |
| `Readable` | The local decoder accepts every peer value. |
| `Writable` | The peer decoder accepts every local value. |
| `PreserveUnknown` | Unknown fields/members survive for relay. |
| `Canonical` | The selected encoding emits canonical bytes. |
| `CompleteMigration` | Selected `FormatMigration<Lineage, Old, New>` conformances provide the peer-to-local migration path. |

Omitted facts still appear in the report but cannot fail the build. The wire report records schema and codec identities, numbered and retired members, accepted historical shapes, migration routes, unknown-member behavior, canonicalization, and derived/admitted realization provenance. `04_wire_protocols.txt` outputs every directional fact and explanation before unmet demands fail the build. Strict decoding never satisfies `PreserveUnknown` simply by validating known fields.
