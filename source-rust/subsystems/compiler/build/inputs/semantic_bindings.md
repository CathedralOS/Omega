# Consumer semantic bindings

[Provider acceptance](../providers/acceptance.rs) defines the fixed roles a package declaration can bind to and their normalized schema keys; the [toolchain/library contract](../../../../../wiki/spec/packages/toolchain.md) sets their permissions. Each role is a narrow signature, not a general protocol for arbitrary nominal types.

| Role | What must match exactly, and who uses it |
| --- | --- |
| Console exit | Package, boundary declaration, normalized service schema, and full selected-plan digest. Only the matched declaration is classified as Process. Physical `HostedExitProcessI32` lowering is a separate Linux x86-64/AArch64 and macOS AArch64 catalog entry; being in the catalog does not imply instruction-selection support. |
| `ProcessExit` exit | Package, normalized service schema, and full selected-plan digest for the canonical core `ProcessExit` boundary requirement. The toolchain trait and requirement carry no package identity; the binding pins only the package's provider type and plan. Shares `HostedExitProcessI32` lowering. |
| `FilesystemHostService` | Package, boundary declaration, and full schema, with no plan digest or generated provider. Review may suggest a reached same-named declaration and display its checked schema as inert input for policy authoring, while final checking requires the exact accepted binding. |

Both process-exit roles bind through `new` with a selected provider plan digest. `FilesystemHostService` and `TimeHostService` bind through `new_service`, without a plan digest or generated provider.

Filesystem permissions target the 50-method schema grouped into six portable facets (`ContentRead`, `ContentWrite`, `MetadataQuery`, `DirectoryEnumeration`, `NamespaceMutation`, `MetadataMutation`) from the compiler's terminal-authority vocabulary. The [filesystem policy](../../../../../wiki/spec/build/permissions.md#portable-filesystem-control-and-lifecycle-authority) governs each mechanism, and a missing entry is not an empty grant. Classification preserves exact requirement and mechanism IDs; narrowing a release requires checked occurrence flow and a release contract. A known class outside the policy fails containment, and missing classification fails lowering; neither alters source service reach or invalidates Terminal Psi.

Package-aware interpretation receives an opaque routing token for the exact resolved declaration and checked program instance, while provider permissions come separately from interpreter options. The standalone filesystem fallback matches exact bundled source bytes rather than service or method names.

Ordinary system review uses resolver snapshots and its declared alias, rejecting non-core `omega::language::*` shortcuts with dependency guidance. Only the real core directory is exempt from package overlap checks; the repository's system directory can act as an ordinary package. Standalone system/allocation source matching is temporary until every consumer recognizes exact source bytes or explicit bindings. The target profile names the installed physical entry package, exact file, and boundary declaration; source acceptance verifies its captured bytes and owner, and native planning replays the published target contract and both calling plans.

Repository names, aliases, and bundled-library identities never serve as bindings. Stale, foreign, ambiguous, or unmatched bindings fail before affecting review.
