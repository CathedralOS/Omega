/*
Semantic judgments for owned structural values, structural type layouts, primitive places, static
paths, and affine cleanup obligations.
*/

pub(crate) mod atomic_cell;
pub mod decoded_record;
pub(crate) mod inline_carriers;
pub mod nominal_cleanup;
pub mod owned_structure;
pub(crate) mod partial_affine;
pub(crate) mod primitive_place;
pub(crate) mod record_field;
pub(crate) mod shared_mutation;
pub(crate) mod static_path;
pub(crate) mod structural_claims;
pub(crate) mod structural_declarations;
pub(crate) mod structural_effect;
pub(crate) mod structural_store;
pub(crate) mod structural_window;
pub(crate) mod zeroed_structural;

#[cfg(test)]
mod call_claim_transfer_tests;
#[cfg(test)]
mod nominal_cleanup_tests;

pub mod content_transformations;
pub mod structural_qualifications;
pub mod substitution;
