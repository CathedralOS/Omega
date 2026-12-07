/*
    Independently checked integer affine forms, witness replay, bound mapping,
    wrapping evidence, and remainder bounds.

    We replay cited SSA definition and literal equality axioms into canonical
    affine combinations and verify affine bound conversions without search.
*/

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
