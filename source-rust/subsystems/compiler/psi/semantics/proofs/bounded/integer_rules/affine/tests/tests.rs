// Test module entry and shared declarative helpers for integer affine rules.

mod bound_mapping;
mod witness_checking;
mod wrapping_bounds;
mod wrapping_subtraction;

use crate::integer_rules::integer_affine::{
    CheckedIntegerAffineForm, IntegerAffineWitnessError, check_integer_affine_witness,
};
use crate::test_dsl::{conjunction, direct_affine_witness, prop_le, signed_lit, unsigned_lit};
use semantic_vocabulary::{IntegerSign, IntegerType, Proposition, PropositionContext, ScalarTerm};

pub(super) fn typed_lit(integer_type: IntegerType, value: i128) -> ScalarTerm {
    match integer_type.sign() {
        IntegerSign::Signed => signed_lit(integer_type, value),
        IntegerSign::Unsigned => unsigned_lit(integer_type, value as u128),
    }
}

pub(super) fn order_bound(term: ScalarTerm, endpoint: ScalarTerm, lower: bool) -> Proposition {
    if lower {
        prop_le(endpoint, term)
    } else {
        prop_le(term, endpoint)
    }
}

pub(super) fn check_direct_witness(
    context: &PropositionContext,
    root: &ScalarTerm,
    target: &ScalarTerm,
) -> Result<CheckedIntegerAffineForm, IntegerAffineWitnessError> {
    check_integer_affine_witness(
        context,
        &[],
        &direct_affine_witness(root.clone(), target.clone()),
    )
}

pub(super) fn rectangle_evidence(
    left: &ScalarTerm,
    left_bounds: (ScalarTerm, ScalarTerm),
    right: &ScalarTerm,
    right_bounds: (ScalarTerm, ScalarTerm),
    lower: bool,
) -> Proposition {
    let mut parts = vec![
        prop_le(left_bounds.0, left.clone()),
        prop_le(left.clone(), left_bounds.1),
        prop_le(right_bounds.0, right.clone()),
        prop_le(right.clone(), right_bounds.1),
    ];
    if !lower {
        parts.swap(0, 1);
        parts.swap(2, 3);
    }
    conjunction(parts)
}
