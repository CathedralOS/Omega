// Structural, ordinary, dynamic, tail, and normalized foreign call contracts,
// ABI constraint instantiation, and frame storage slot identities.
//
// `ordinary` defines `SelectedCallContract`, `SelectedLocalStorageSlot`,
// `SelectedOutgoingArgumentSlot`, `SelectedMemoryAccess`, and
// `SelectedBoundarySettlement`; `normalized_foreign` binds evaluated foreign
// boundary-entry plans and result normalization; `constraints` instantiates
// physical call operand constraints from retained evaluated placements;
// `private_inputs` orders internal extra inputs ahead of results; `dynamic`
// instantiates the dispatch selector register on dynamic calls; `tail_call`
// models tail-call contracts; and `inline_path` tracks inlined call provenance.

pub mod constraints;
pub mod inline_path;
pub mod normalized_foreign;
pub mod ordinary;

/// An internal call may need inputs in addition to its source parameters.
/// Keep all inputs before the first result so register constraints and encoded
/// effects use the same operand numbering on direct and indirect calls.
pub mod private_inputs;

pub mod dynamic;
pub mod tail_call;
