/*
We define the proposition calculus (`Proposition`, `PropositionContext`),
arbitrary-precision integer types and mathematical terms (`integer_types`),
erased proof-only terms (`proof_terms`), and dense `ValueId` remapping
(`value_ids`).
*/

mod expression_clone;
mod expression_ops;
mod integer_types;
mod proof_terms;
mod propositions;
mod scalar_terms;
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
