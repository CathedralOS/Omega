// Independently checked integer affine forms, witness replay, bound mapping,
// wrapping evidence, bitwise prefix images, and remainder bounds.
//
// We replay cited SSA definition and literal-landing axioms into canonical
// `CheckedIntegerAffineForm` chains (`witness_checking`), then map root bounds
// (`bound_mapping`), total truth bounds (`truth_bounds`), bitwise prefix images
// (`bitwise_prefix`), and remainder/quotient/multiple-divisibility bounds
// (`remainder`).

// Scope boundary: this module checks submitted witnesses and bound conversions
// without proof search; every SSA definition and literal landing must be cited
// explicitly in canonical order.

// Provenance: unit tests live in `tests/tests.rs` and per-submodule `tests.rs` files.

#[path = "bitwise_prefix/bitwise_prefix.rs"]
mod bitwise_prefix;
#[path = "bound_mapping/bound_mapping.rs"]
mod bound_mapping;
#[path = "remainder/remainder.rs"]
mod remainder;
mod truth_bounds;
#[path = "witness_checking/witness_checking.rs"]
mod witness_checking;

pub use bound_mapping::{
    IntegerAffineBoundConversionError, check_integer_affine_bound_conversion,
    integer_affine_wrapping_evidence, map_integer_affine_bound,
};
pub use terminal_psi::IntegerAffineWitness;
pub use truth_bounds::integer_affine_truth_bounds;
pub use witness_checking::{
    CheckedIntegerAffineForm, IntegerAffineWitnessError, check_integer_affine_witness,
    check_integer_affine_witness_with_premise,
};

#[cfg(test)]
#[path = "tests/tests.rs"]
mod tests;
