/*
We own the package and standalone source subsystem for compilation: capturing and assembling the source forest (`source_assembly`), discovering imports in authored order (`source_imports`), binding neutral source acquisition to `Build`'s canonical input metadata (`source_snapshot`), recording exact consumed source bytes (`source_consumption`), deriving anonymous invocation ownership (`anonymous_owner`), locating the toolchain's own bundled library (`toolchain_library`), and enforcing canonical host-filesystem modes and byte ceilings (`canonical_fs`).
*/

/*
Why source assembly and source consumption live in `package-compilation`:
Both standalone and package-aware compilations must prove which exact source bytes, generated dependency handoffs, and toolchain contracts entered a checked program without letting `psi/` depend on package graphs or host staging sponsors. Centralizing source assembly, import discovery, and consumption commitments here keeps the `psi/` frontend target-neutral and package-graph-agnostic while binding every parsed `SourceId` to its exact package or anonymous content owner.
*/

/*
Provenance:
- Anonymous source owner derivation (`AnonymousSourceCapture`): `source/anonymous_owner.rs`.
- Canonical host filesystem mode and symlink target helpers: `source/canonical_fs.rs`.
- Source forest assembly (`ImmutableSourceParseCheckpoint`, `DeferredProductSources`, `AssembledSyntax`): `source/assembly/assembly.rs`.
- Source consumption commitments and custody (`PackageCompilationSubject`, `BuildSourceCustody`, `CheckedSourceCustody`): `source/source_consumption/source_consumption.rs`.
- Import discovery, frontier storage, and module bindings: `source/source_imports/source_imports.rs`.
- Canonical `Build` source snapshots and physical capture: `source/source_snapshot/source_snapshot.rs`.
- Toolchain library discovery and release digest verification: `source/toolchain_library.rs`.
*/

pub(crate) mod anonymous_owner;
#[path = "source/assembly/assembly.rs"]
pub mod assembly;
pub(crate) mod canonical_fs;
pub(crate) mod diagnostic_locations;
mod entry;
pub(crate) use entry::matches_build_entry;
#[path = "source/source_consumption/source_consumption.rs"]
pub(crate) mod source_consumption;
#[path = "source/source_imports/source_imports.rs"]
pub mod source_imports;
#[path = "source/source_snapshot/source_snapshot.rs"]
pub(crate) mod source_snapshot;
pub mod toolchain_library;

mod source_loading;
