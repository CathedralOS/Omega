// Target-neutral structural semantics for `psi-semantics`. We group the
// structural judgments into four areas:
// - `declarations/`: structural type/claim/effect declarations, structural
//   domain qualifications and operation permissions, and capture-avoiding
//   clause/place substitution (`substitution/`).
// - `ownership/`: linear claim accounting (`owned_structure/`), nominal cleanup
//   selection/termination/decomposition (`nominal_cleanup/`), partial-affine
//   move residuals (`partial_affine`), and shared-borrow interior mutation
//   classification (`shared_mutation`).
// - `projections/`: runtime and canonical storage path walkers
//   (`primitive_place`, `record_field`, `static_path`, `structural_window`).
// - Direct storage/value judgments: atomic cells (`atomic_cell`), inline field
//   carriers (`inline_carriers`), store discardability (`structural_store`),
//   zero-initialized storage shapes (`zeroed_structural`), decoded record
//   requirements (`decoded_record`), and content conservation transforms
//   (`content_transformations/`).

// Scope boundary: everything here operates on target-neutral `TerminalPsi`
// declarations and paths. Physical byte offsets, ABI packing, and code
// generation live downstream in `psi-to-code`.

pub(crate) mod atomic_cell;
pub mod decoded_record;
pub(crate) mod inline_carriers;
#[path = "ownership/nominal_cleanup/nominal_cleanup.rs"]
pub mod nominal_cleanup;
#[path = "ownership/owned_structure/owned_structure.rs"]
pub mod owned_structure;
#[path = "ownership/partial_affine.rs"]
pub(crate) mod partial_affine;
#[path = "projections/primitive_place.rs"]
pub(crate) mod primitive_place;
#[path = "projections/record_field.rs"]
pub(crate) mod record_field;
#[path = "ownership/shared_mutation.rs"]
pub(crate) mod shared_mutation;
#[path = "projections/static_path.rs"]
pub(crate) mod static_path;
#[path = "declarations/structural_claims.rs"]
pub(crate) mod structural_claims;
#[path = "declarations/structural_declarations.rs"]
pub(crate) mod structural_declarations;
#[path = "declarations/structural_effect/structural_effect.rs"]
pub(crate) mod structural_effect;
pub(crate) mod structural_store;
#[path = "projections/structural_window.rs"]
pub(crate) mod structural_window;
pub(crate) mod zeroed_structural;

#[cfg(test)]
#[path = "ownership/owned_structure/call_claim_transfer_tests.rs"]
mod call_claim_transfer_tests;
#[cfg(test)]
#[path = "ownership/nominal_cleanup/tests.rs"]
mod nominal_cleanup_tests;

#[path = "content_transformations/content_transformations.rs"]
pub mod content_transformations;
#[path = "declarations/structural_qualifications/structural_qualifications.rs"]
pub mod structural_qualifications;
#[path = "declarations/substitution/substitution.rs"]
pub mod substitution;
