/*
Semantic judgments for owned structural values, structural type layouts, primitive places, static
paths, and affine cleanup obligations.
*/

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
