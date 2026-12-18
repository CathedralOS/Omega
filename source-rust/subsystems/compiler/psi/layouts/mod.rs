// We hold the published layout realizations, native layout catalogs, overlay bit
// maps, and foreign boundary storage queries carried by a Psi module:
// - `declarations`: `LayoutDeclarations`, the top-level module container.
// - `target_layouts`: `StructuralRecordStorage`, `StructuralSumStorage`,
//   `TargetLayoutApplication` / `TargetLayoutRealization`, cross-target
//   `OverlappingFields` lookup, and projection into `ConventionalSumGeometry`.
// - `native_layouts`: arena-backed `NativeLayoutCatalog` storing per-record nominal
//   field identities and per-target `NativeLayoutPlanReport` realizations via
//   `HandleSpan`s.
// - `overlay`: `OverlayFields`, mapping each scalar overlay field's logical bits to
//   compact group-local physical bit indices for constructor agreement checks.
// - `record_storage`: `foreign_record_storage`, `foreign_opaque_carrier`, and
//   `RecordStorageResolver` for resolving target-selected boundary layouts.
//
// We intentionally stop at storing, validating, and querying published layout
// realizations. Evaluating layout policies and emitting target machine layouts
// belong to source checking and `psi-to-code`.

mod declarations;
pub mod native_layouts;
pub mod overlay;
pub mod record_storage;
pub mod target_layouts;

pub use declarations::LayoutDeclarations;
