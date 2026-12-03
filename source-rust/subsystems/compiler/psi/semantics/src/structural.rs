/*
Semantic judgments for owned structural values, structural type layouts, primitive places, static
paths, and affine cleanup obligations.
*/

pub(crate) mod atomic_cell;
pub mod decoded_record;
pub(crate) mod inline_carriers;
#[path = "structural/nominal_cleanup/nominal_cleanup.rs"]
pub mod nominal_cleanup;
#[path = "structural/owned_structure/owned_structure.rs"]
pub mod owned_structure;
pub(crate) mod partial_affine;
#[path = "structural/projections/primitive_place.rs"]
pub(crate) mod primitive_place;
#[path = "structural/projections/record_field.rs"]
pub(crate) mod record_field;
pub(crate) mod shared_mutation;
#[path = "structural/projections/static_path.rs"]
pub(crate) mod static_path;
pub(crate) mod structural_claims;
pub(crate) mod structural_declarations;
#[path = "structural/structural_effect/structural_effect.rs"]
pub(crate) mod structural_effect;
pub(crate) mod structural_store;
#[path = "structural/projections/structural_window.rs"]
pub(crate) mod structural_window;
pub(crate) mod zeroed_structural;

#[cfg(test)]
#[path = "structural/owned_structure/call_claim_transfer_tests.rs"]
mod call_claim_transfer_tests;
#[cfg(test)]
#[path = "structural/nominal_cleanup/tests.rs"]
mod nominal_cleanup_tests;

#[path = "structural/content_transformations/content_transformations.rs"]
pub mod content_transformations;
#[path = "structural/structural_qualifications/structural_qualifications.rs"]
pub mod structural_qualifications;
#[path = "structural/substitution/substitution.rs"]
pub mod substitution;
