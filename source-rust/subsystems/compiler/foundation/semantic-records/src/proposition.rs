/*
We define the proposition calculus (`Proposition`, `PropositionContext`),
arbitrary-precision integer types and mathematical terms (`integer_types`),
erased proof-only terms (`proof_terms`), and dense `ValueId` remapping
(`value_ids`).
*/

mod expression_clone;
mod expression_ops;
#[path = "proposition/float_integer_conversions/float_integer_conversions.rs"]
pub(crate) mod float_integer_conversions;
#[path = "proposition/float_meaning_clauses/float_meaning_clauses.rs"]
pub(crate) mod float_meaning_clauses;
#[path = "proposition/integer_types/integer_types.rs"]
mod integer_types;
mod proof_terms;
#[path = "proposition/propositions/propositions.rs"]
mod propositions;
#[path = "proposition/scalar_terms/scalar_terms.rs"]
mod scalar_terms;
#[path = "proposition/value_ids/value_ids.rs"]
mod value_ids;

pub use integer_types::{
    IntegerCarrier, IntegerMathLiteral, IntegerMathTerm, IntegerSign, IntegerType, IntegerValue,
    IntegerWidth, MAXIMUM_FIXED_INTEGER_WIDTH, WidthParameter,
};
pub use proof_terms::{MathematicalArgument, ProofFormalScope, ProofTerm, ProofTermField};
pub use propositions::{Proposition, PropositionContext, PropositionError};
pub use scalar_terms::{
    CanonicalStructuralPathSegment, IeeeFloatComparisonKind, IeeeFloatFormat,
    IeeeFloatStructuralField, IeeeFloatValue, ScalarReadProjection, ScalarTerm, ScalarType,
    StructuralCaseSubject,
};

#[cfg(test)]
mod tests;
