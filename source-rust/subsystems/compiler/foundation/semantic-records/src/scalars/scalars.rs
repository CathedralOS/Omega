// We group the portable scalar vocabulary records here: target address
// models, bounded integer ranges, packed-operation descriptors, IEEE float
// comparisons, qualified scalar types, and closed scalar refinement
// predicates. Each submodule owns its own validation and canonicalization
// rules; this file only exposes them inside the crate.

pub(crate) mod address_model;
#[path = "bounded_integer_type/bounded_integer_type.rs"]
pub(crate) mod bounded_integer_type;
pub(crate) mod packed_operations;

pub(crate) mod ieee_float_comparison_operation;

pub(crate) mod qualified_scalar_type;

#[path = "scalar_refinement/scalar_refinement.rs"]
pub(crate) mod scalar_refinement;
