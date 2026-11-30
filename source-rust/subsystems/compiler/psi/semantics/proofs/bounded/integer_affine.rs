/*
    Independently checked integer affine forms, witness replay, bound mapping,
    wrapping evidence, and remainder bounds.

    We replay cited SSA definition and literal equality axioms into canonical
    affine combinations and verify affine bound conversions without search.
*/

mod bound_mapping;
mod remainder;
mod truth_bounds;
mod witness_checking;

pub use bound_mapping::{
    IntegerAffineBoundConversionError, check_integer_affine_bound_conversion,
    integer_affine_wrapping_evidence, map_integer_affine_bound,
};
pub use terminal_psi::IntegerAffineWitness;
pub use truth_bounds::integer_affine_truth_bounds;
pub use witness_checking::{
    CheckedIntegerAffineForm, IntegerAffineWitnessError, check_integer_affine_witness,
};

#[cfg(test)]
mod tests;
