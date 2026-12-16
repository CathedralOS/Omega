/*
Semantic judgments for scalar leaf evaluation, arithmetic and comparison contracts.
*/

pub(crate) mod atomic_update;
#[path = "proof_bearing_scalar/proof_bearing_scalar.rs"]
pub(crate) mod proof_bearing_scalar;
pub(crate) mod scalar_array;

#[path = "conditions/scalar_field_requirements.rs"]
pub(crate) mod scalar_field_requirements;
#[path = "leaf_operations/schema.rs"]
pub(crate) mod scalar_leaf_schema;
#[path = "leaf_operations/semantics.rs"]
pub(crate) mod scalar_leaf_semantics;
#[path = "scalar_observations/scalar_observations.rs"]
pub(crate) mod scalar_observations;
#[path = "scalar_ordering/scalar_ordering.rs"]
pub mod scalar_ordering;
pub(crate) mod unchanged_scalar;

#[cfg(test)]
mod symbolic_integer_widths;

#[cfg(test)]
#[path = "leaf_operations/trapping_integer_tests.rs"]
mod trapping_integer_tests;

#[path = "bytes/bytes.rs"]
pub(crate) mod bytes;
pub mod float_meaning_sources;
pub mod numeric_primitives;
#[path = "conditions/scalar_conditions.rs"]
pub mod scalar_conditions;
#[path = "conditions/scalar_qualifications.rs"]
pub mod scalar_qualifications;
#[path = "conditions/scalar_target_ranges/scalar_target_ranges.rs"]
pub(crate) mod scalar_target_ranges;
