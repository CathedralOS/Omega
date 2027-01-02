//! Machine, case-path, operation, and storage foundation checks.

// We split machine-level receiving validation into four submodules by pass scope:
// - `machine_foundations` checks per-machine structure: parameter ordering, specialization
//   identities, structural places, entry claims, loan completions, operation-result bindings,
//   normal return shapes, privilege exits, and partial affine discards.
// - `operation_validation` validates structural paths, parameters, qualifications, call
//   arguments, claim actions, and dispatches per-`OperationKind` checks.
// - `storage_foundations` validates reference establishment/release, native borrows,
//   byte sequences, element views, field stores/moves, structural transfers, and hardware
//   descriptor-table/array loans.
// - `case_path_foundations` runs a module-aware descriptor and affine-availability check
//   over `ReleaseReference` and `EliminateEmpty` sites that traverse sum cases.

pub(crate) mod case_path_foundations;
pub(crate) mod machine_foundations;
pub(crate) mod operation_validation;
#[path = "storage_foundations/storage_foundations.rs"]
pub(crate) mod storage_foundations;
pub(crate) mod timing_state;
