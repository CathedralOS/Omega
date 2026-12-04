# Build declarations and package identity

`build.omg` is ordinary Omega orchestration running in an explicit build-host context—separate from the hermetic evaluator used for constants, proofs, plans, and generators. Host effects require admitted build authority, with no second configuration language or ambient runtime service.

The default build environment supplies confined filesystem backing through ordinary service contracts, with snapshot/staging as a supported library profile. Checked declarations and transitive build contracts expose every restricted host request. The invoker grants permissions for the root Build, and a parent may delegate them to a child; during migration, the [version 4 workflow](../packages/acceptance.md#restricted-build-acceptance) also checks retained lock acceptance. Build selections cannot choose an external ecosystem's receiving policy, and producing a binary requires no such policy.

Every Build runs as one checked Omega program. The invoker supplies library bindings for the root, and each parent configures bindings for its children before they start. Before entry, the compiler resolves the local and external imports needed to check that Build (see [checked Build stages](scoped_execution.md#checked-build-stages)).

A running Build can conditionally register product libraries via `Build::dependency`, locking in each registration's source, alias, and delegated context before the coordinator schedules work. Its immutable `DependencyRegistration` identifies the request for [validation](validation_subjects.md#buildvalidate). Neither registering a library nor suspending for work makes new code callable inside the running Build; on resume, the interpreter keeps the same mutable Build and live storage.

When `build` returns, package coordination joins every outstanding dependency request, rejects failed, cyclic, unresolved, or unadmitted edges, and freezes the normalized plan. Product selections may hold inert designated references that product discovery and checking resolve and validate before admitting any product or executable plan. Product bodies never execute during Build, and product compilation starts only after the join finishes.

## Native binding intent

A package records a direct native binding via `Build::bind_native::<Requirement>(builder, target, locator)` under [foreign bindings](foreign_bindings.md#build-owned-native-binding). The requirement stays an inert designated product reference until product discovery and checking resolve its owned declaration and application. The target is an exact toolchain profile reference, and the locator is closed data whose fixed-byte literal lengths are inferred without explicit `ForeignBinding<...>` counts or mandatory helper machines.

The call borrows the activation's original Build and records target-keyed intent without invoking the product operation or installing backing into the running Build. It grants no import of unresolved product code and never replaces Build-host readiness. Package bindings compose beneath the selected portable provider, so roots need not repeat dependency DLL symbols or name private raw requirements. Existing ownership, default/override precedence, and coverage checks still apply, and ambiguous same-precedence rows reject.

From this intent, the compiler derives the native candidate and executable plan while keeping all contract, lifetime, memory-access, calling-policy, native applicability, foreign admission, provenance, and runtime-authority checks. There is no source `via` clause, per-symbol forwarding wrapper, or author API to forge trusted plan rows. `Build::bind(builder, slot, entry)` selects the product entry, and for a `BuildProduct::SharedLibrary`, `Build::export_native` records target-keyed foreign symbol and optional section export intent under [foreign shared-library exports](foreign_bindings.md#foreign-shared-library-exports).

## Project role

Every build file declares one free entry. The invoker owns the plan and passes it by mutable borrow:

```omega
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}
```

This example uses the package already supplied to the invocation. Helpers may edit the same plan; when the driver runs the chosen successor, it hands that successor a fresh plan.

Before entry, the invoker installs the activation's [sandbox bindings](scoped_execution.md#build-sandbox-bindings). Filesystem and console use ordinary provider selection—selection picks the implementation, while the caller supplies its admitted backing (such as a confined directory or bounded output sink). Initial filesystem implementations may use disk throughout. A Git package doing a live fetch declares its network and filesystem effects and runs inside its invocation's grants, while later consumers of that fetched package run under their own grants ([dependency-use ceilings](../packages/staged_inputs.md#dependency-reach)).

The invoker starts `plan.product` at `BuildProduct::Unselected`, and the Build (or a helper) sets it before returning:

| Product | Meaning |
| --- | --- |
| `BuildProduct::Package { name: "kit" }` | Publish the named package. |
| `BuildProduct::Application { name: "editor" }` | Build the named application. |
| `BuildProduct::SharedLibrary { name: "synth" }` | Build the named foreign-facing shared library (`.dll`, `.so`, or `.dylib`). |
| `BuildProduct::Workspace { members: paths }` | Declare the workspace's member paths. |
| `BuildProduct::InterpretedBuild { entry: "configure.omg" }` | Run another Build in the selected package source. |

The driver inspects the final value in the returned plan (helpers may overwrite it before return), which must specify one complete product. Name and entry views must live until return: a helper taking `plan: @mutable BuildPlan<'s>` and `name: @'s [u8]` can store a name with the plan's storage lifetime, whereas borrowing an array local to the Build cannot ([stored views](../language/lifetimes.md)).

To keep locally computed bytes past a local buffer's lifetime, import `use {omega}/build/storage.omg;` and call `|storage|::copy(plan, @bytes[..])`. The returned view has the plan's storage lifetime, can initialize any shared byte view (including a Product name or successor entry), lets the caller reuse the source buffer immediately, and charges the Build's evaluation storage budget.

The driver rejects an authored Build that leaves the product unselected or returns an invalid name or path, an empty workspace, or a duplicate member. In `{omega}/build/workspace.omg`, `WorkspaceMembers {}` starts an empty catalog and `with_member(plan, catalog, path)` returns a new `WorkspaceMembers` with that copied path appended (owned by the invocation); only the catalog stored in the returned Workspace contributes members. Queries requiring a named Product read the name and role currently on the plan, and the returned plan must keep that identity.

When an interpreted successor is selected, after the current entry returns and its dependencies join, the driver freezes the selected source view, resolves the named file inside it, checks its free Build entry against the registered packages for the interpreter target, admits it, and follows its plan to the final result. Missing or invalid entries reject, any failed stage fails the chain, and every dependency must still produce the package its consumer asked for ([package handoff and example](../packages/staged_inputs.md#from-source-to-the-next-stage)).

`Owner::build` is never a project root and receives no synthesized receiver; a user machine with that name stays ordinary source.

When no build file is selected, the compiler supplies default Build source and runs it through the exact same check, interpret, join, and freeze pipeline—leaving `plan.product` unselected and preserving the invoker's supplied role, with no file written to disk. Loose standalone roots default to application role, while already-resolved packages keep their supplied role and owner. Source checking needs no executable entry, whereas executable output still requires target-slot selections and provider checks. When the named root has no build entry, core binds `main` under [build-first entry selection](command_line.md#build-first-entry-selection), checked under [entry admission](entry_roots.md).

Product selection and dependency registration act on the current activation's plan. Invoker bindings determine what Build code may import; the executed plan determines what Product code may import. Aliases must be unique within each scope, and any package used in both scopes (including `system`) needs a binding in each. Package tooling persists product dependencies by editing Build source; neither an import nor a legacy lock supplies a missing edge. [Scoped execution](scoped_execution.md#two-checked-contexts) defines purpose-specific scheduling, acquisition reuse, and provenance.

Applications default to executable output. A Build may request `artifact_only` once on an application—never on a package, shared library, or workspace. It requires at least one completed required artifact, rejects executable root or provider selections, and is not a new role or target profile ([staged products](scoped_execution.md#staged-products-and-failure)).

### Successor package and directories

Named decision: `successor-package-and-directories`.

An interpreted Build product has one package root and may pass extra runtime directory mappings to its immediate successor. Omitting `package_root` reuses the current captured package; otherwise the parent supplies a directory view it holds (such as a generator's output), kept as an owned view or a borrow valid through handoff. Once the parent returns and its dependencies join, the driver freezes that view once and resolves `entry` and local imports from that snapshot, while external imports use registered package bindings.

The successor sees its frozen package read-only and gets a fresh, private, bounded writable scratch directory; omitting `directories` or passing an empty list both select this default. Extra mappings pair a guest path, a parent-held directory view, and read-only or read-write access within the parent's authority. Mapped directories serve runtime filesystem calls only—they never create a second package root and never propagate past the immediate successor unless explicitly forwarded.

To make generated output the successor's package root, pass an issued path (an empty relative path selects the directory itself):

```omega
let generated: BuildPath = Build::output_path(plan, "");
plan.package_root = BuildPackageRoot::Directory { path: generated };
plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
```

A Build can also mount extra runtime directories while keeping its original package—for instance, lending `sdk/headers` read-only and its private output read-write:

```omega
let headers: BuildPath = Build::source_path(plan, "sdk/headers");
let out: BuildPath = Build::output_path(plan, "");
plan.directories = Build::map_readonly(plan.directories, headers, "/sdk");
plan.directories = Build::map_readwrite(plan.directories, out, "/results");
plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
```

Each call returns an extended list, and the returned plan determines what the successor receives. Captured snapshots can only be delegated read-only; delegated private output keeps its sponsor and its entry, byte, and file-size caps. Duplicate guest roots reject.

A Build can also forward an absolute path from its own runtime mounts—for example, exposing only `headers` from an SDK mounted at `/sdk`:

```omega
plan.directories = Build::forward_readonly(plan.directories, "/sdk/headers", "/include");
```

Forwarded subtrees preserve more-specific nested mounts, including mounts that hide files in a wider grant. A read-only forward makes every descendant read-only; a writable forward requires a writable root and keeps each descendant's access mode. Forwarding an ungranted path rejects.

With the default `BuildPackageRoot::Current`, `entry` resolves inside the parent's captured package. Mapping an SDK read-only at `/sdk` lets the successor read SDK data at runtime; leaving `directories` empty still lets it import its generated `parser.omg` while keeping the parent's SDK and output directory private.

These rules apply uniformly to confined disk directories and other filesystem backings through normal provision and admission. Explicit filesystem overrides for registered dependencies follow the [child filesystem contract](scoped_execution.md#supplying-a-filesystem-to-a-child-build).

## Names, lineage, and resolution

Package names start with a lowercase ASCII letter followed by lowercase letters, digits, and single underscores separating segments; leading, trailing, and repeated underscores reject. Default import aliases match the declared name unless renamed in the dependency description before registration. Directory and repository names are advisory—each fetched package declares its own name.

| Identity | Binds |
| --- | --- |
| Package name | Human-readable label; neither globally unique nor a security identity. |
| `PackageKey` | Declared name plus canonical source lineage for named projects; tagged content identity for anonymous roots (below). |
| `PackageInstance` | A `PackageKey` at one exact immutable source resolution, including workspace member path. |
| Root role | Separate package or application contract, carried beside the key. |

For Git sources, lineage is the canonical repository namespace—never the requested revision, resolved commit, tree, or content, which belong to resolution. Two same-named packages from different lineages stay distinct even with identical content or policy. Authored and compiler-derived symbols keep exact package or toolchain provenance; short names never replace the owner.

Packages and applications derive keys identically. A closure root may be either, while every dependency edge must target a package; workspace is never a compilation root role. Never infer application role from ProgramEntry. Once dependency admission checks a non-root package, its role need not be stored redundantly.

Root role persists through closure evidence, locks, review, compiler handoff, diagnostics, and audit. It stays outside the nominal key but enters root-consuming commitments. Switching package to application breaks dependency compatibility; switching application to package breaks executable-activation compatibility. Diagnostics report the directional contract break rather than treating it as a new identity or symmetric change.

## Library responsibilities and names

Named decision: `operating-system-library-name`, settled 2026-11-12: rename `std` to `system` and `alloc` to `allocation`. These names describe library responsibilities:

| Name | Responsibility |
| --- | --- |
| `core` | Foundational language-facing types, contracts, and mechanisms. Compiler privilege stays confined to exact primitives, never the whole package. |
| `build` | Typed host interface for the stock Build sandbox, used by providers running there ([Build sandbox bindings](scoped_execution.md#build-sandbox-bindings)). |
| `system` | Execution-environment interfaces and adapters: operating systems, firmware, platform entry, and related services. |
| `allocation` | Strategies for acquiring, partitioning, reusing, and returning storage under explicit contracts. |
| `collections` | Containers and element operations built over whatever storage arrangements their contracts allow. |

Firmware covers UEFI and its Boot Services handoff, so `system` is broader than OS syscalls. OS independence does not qualify a package for `core`: parsers, collections, and compression belong in ordinary packages. `allocation` does not imply a heap or ambient allocator—a strategy can partition explicitly supplied storage without minting backing authority.

These are guiding responsibilities, not compiler categories or a mandate to version each package separately. Modules can separate concerns until independent use, dependencies, or replacement warrants a separate package. Having containers inside `allocation` today does not turn all containers into allocation strategies or fix their final home, and this decision requires no container renames, element generalization, or `collections` extraction. Storage growth stays explicit wherever the container contract requires it; a library name never authorizes hidden allocation, release, or dropped cleanup.

Good names help readers predict the abstraction; conventional names help when they fit, while expanding an abbreviation proves nothing about the contract. `std` signals a standard distribution bundle, whereas `system` names this package's role. Neither package names nor matching file paths grant compiler custody, platform authority, or privileged provider selection—only exact primitives, admitted contracts, and resolved dependencies do. Each package declares its name in its own Build entry; ownership and compiler coupling follow below.

## Ordinary library packages

Named decision: `ordinary-library-packages`, settled 2026-11-12. Wherever no compiler privilege is needed, `system` and `allocation` use ordinary package ownership, dependencies, validation, and immutable version selection. They may ship beside the compiler, come from Git, or arrive from any accepted source without becoming a special package kind. The [standard distribution](../packages/toolchain.md#selecting-a-bundled-package) ships them for explicit selection by name.

Keep four concepts separate: the distribution digest verifies release files, the package owner identifies declarations, exact sealed bindings identify compiler-supplied behavior, and dependency resolution picks the instance a program uses. A bundle digest never merges nominal owners or shares primitive authority. Making `system` optional must keep integrity checks intact for every component the distribution declares rather than disabling verification to ignore missing files.

A compilation needing only `core` and target support must not require an installed `system` just to make library discovery work. Default runtime and entry support come from the target's declared dependencies through ordinary selection. Never quietly pull pieces of bundled `system` under toolchain custody or mix them into an independently chosen `system` revision. Distribution defaults pick ordinary package revisions without overriding the resolved dependency graph by filename or short name.

Compiler-supplied primitives and unavoidable entry/ABI bridges keep tight, explicit sealed-catalog admission, separated from ordinary wrappers—never make an entire library compiler-special or dump `system` into `core`. Owning a declaration in toolchain `core` does not automatically make it an intrinsic, and naming a package `system`, matching paths, or copying signatures never confers compiler custody. Console formatting, collections, and filesystem adapters stay ordinary checked code with ordinary package identities.

The [validation delivery plan](../../drafts/designs/validation_subjects.md#ordinary-library-migration) tracks decoupling mandatory `system` separately from registration validation and narrow core-check-root fixes. This decision does not itself implement the rename above or [runtime providers](task_runtime.md#runtime-providers-and-call-authority).

## Default builds and anonymous owner identity

A missing build file does not erase provenance. Keep any exact owner already present in the resolved source graph or imported artifact: `core` keeps its toolchain owner and `system` keeps its resolved package owner. Neither shares an anonymous key with the root, and repeated imports never mint fresh owners.

A genuinely anonymous root runs its Build under an invocation-private activation identity that scopes mutable state, continuations, diagnostics, and dependency requests, but never becomes a declaration owner or portable artifact identity. Once Build returns and dependencies join, the root gets a content-derived owner before product compilation: a domain-separated strong digest over a versioned canonical record containing:

- the full captured source snapshot, with root-relative paths and exact bytes under [source capture](../packages/sources.md#local-source-capture);
- its resolved dependency edges—purpose, local aliases, exact owner identities, and immutable resolutions—including the applicable `core` identity; and
- the language/default-build semantics identity and any captured semantic inputs affecting source meaning (excluding output paths, debug info, and backend optimizations).

The anonymous variant stays distinct from named and toolchain owners. Use canonical ordering and unambiguous framing rather than discovery order or private object serialization. Exclude host paths, timestamps, random IDs, cache state, unrelated consumers, and prior compilations. Dependency identities stay exact: changing a dependency's lineage changes the input rather than merely moving a snapshot. Root role and host/target build-instance selection stay separate from declaration owner. Generated outputs keep their generating owner and derivation identity; never hash a root's own future compiled output to derive its input owner.

Matching anonymous records produce identical owner identities even after relocating files or clearing caches; changing the snapshot, dependency resolution, or semantic inputs produces a new identity. This does not imply project continuity across edits—named source lineage provides that when needed, and distinct named lineages stay distinct even with identical content. An artifact digest identifies one exact product, not the evolving project behind it.

Declarations keep their owner plus owner-local identity through checking, specialization, and publication, and consumers preserve those identities instead of rebasing them onto the importing root. Importable products must carry those identities and provenance; caches can locate artifacts without acting as their authority. Older products lacking this metadata cannot fabricate portable nominal provenance from a guessed path or registry entry. Identity alone authenticates no producer and grants neither package acceptance nor execution authority.

## Evaluated build work

Local and package helpers can borrow the root Build value to register dependencies, pick providers, bind roots, stage files, and perform other build work. Build-dependency helpers call prepared declarations or exact static requirements once their admitted implementations are installed for that activation. Authority flows through operation arguments and the checked call graph, never through provider-slot selection. Transitive reach, invocation, blocking/suspension, termination, observations, and authority demands all compose into the root's published ceiling.

Filesystem access uses explicitly supplied backing and selected implementations. The old BuildSource and BuildOutput facets are retired, while the public dependency-helper interface stays. The sponsor—not constructor names or fabricated handles—enforces roots, confinement, limits, and custody under [inputs and default filesystem](scoped_execution.md#inputs-and-default-filesystem). Compiler publication and diagnostic records stay activation-scoped and never turn into filesystem authority. Logging is explicit and captured, selecting a runtime provider never injects it into build execution, extra host effects need explicit protocols and policy, and package code never receives resolver credentials.

[Build execution](execution.md) specifies admission, generated-source visibility, and dependency handoff.

## Exact-target evaluation

[Configuration and target selection](configuration.md) defines exact-target admissibility, activation-local state, and identity-preserving staged fan-out.

## Releases with independent products

An ordinary release program coordinates independent project builds. To package a kernel and bootloader, for example, it builds each product and hands both published artifacts to an image packer (either an ordinary machine or a separate image project taking them as explicit inputs), while each producer's own Build describes its project.

The release program can invoke `omega build` as a subprocess when granted process access, or call the project-build library directly. Both paths run normal package resolution, review, Build admission, target selection, and publication on every request. An interpreted release tool with process access might launch a native compiler binary, while a native release tool might link the build library directly. Because the release tool passes committed producer artifacts to each consumer, a failed producer can never feed a downstream build.

This decision (`independent-product-orchestration`, 2026-11-22) keeps multi-project coordination in the caller: Build has no operation for launching independent product builds and joining their outputs. Package dependency registration still runs a dependency's Build for its registered purpose.

### Outgoing operations from a checked entry

The compiler library provides a read-only, in-memory query on a checked product: given one of its entries, it returns a typed summary of every boundary operation and authority reachable from that entry under the product's exact target and provider selections. Callers can inspect multiple products before requesting native emission from the same checked inputs, without rerunning Build or writing an on-disk report.

The query follows [checked calls](../terminal-psi/product.md) through helpers, reachable callbacks, cleanup, and selected providers. A separate maintenance entry contributes to a public handler's result only if that handler can reach it. Replaceable providers cover every implementation permitted by the replacement contract; opaque code uses its admitted contract and lists the assumptions the bound relies on.

The result separates a complete upper bound from incomplete coverage. A complete bound covers every possible outgoing operation, including path-conditional ones. Incomplete coverage returns all known operations and pinpoints where analysis lost the bound; only a complete empty bound proves absence. External calls follow the same [coverage and authority rules](component_publication.md#verified-component-descriptions) as component inventories.

A release application maps those operations to service instances via its endpoint bindings and checks routes against its own policy. Knowing an entry can send on a socket or raw network device still leaves its destination open unless the installed transport or device enforces a narrower bound, so even a complete inventory of send calls can leave the peer unknown.

## Workspaces

A workspace is a path-declared catalog of locatable members—not a merged dependency graph or a node with its own package key. Every application or package remains an independent closure root; building one never pulls in unrelated members. Checking a workspace without naming a member checks every declared member as a [validation subject](validation_subjects.md), and a product can add registered dependencies to its subjects with `Build::validate`. Workspaces can pass shared pins and ceilings into member Build values, which members may only tighten. Source code never walks parent directories for imports—only CLI tooling discovers an enclosing build or workspace.

Remote selection addresses members by declared name, not path. Paths handle navigation and relative requests, so moving a member never renames it. Reject undeclared or escaping members, missing or duplicate names, and recursive scans for undeclared build files. Source kinds are extensible rather than hard-coded to Git, and there is no separate package version field—the exact resolved source supplies instance identity.

Under [staged package inputs](../packages/staged_inputs.md), each package writes its own direct requests, and workspace membership supplies neither pins nor approvals. In the version 4 workflow, the workspace owns its lock and dependency locks never pin the consumer's graph; membership never shares acceptance across roots. A multi-root workspace lock keeps each root's source closure, target sections, and acceptance separate so neither catalog membership nor another root's acceptance can fill missing state.
