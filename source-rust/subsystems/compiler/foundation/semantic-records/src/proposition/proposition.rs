/*
We define the proposition calculus (`Proposition`, `PropositionContext`),
arbitrary-precision integer types and mathematical terms (`integer_types`),
erased proof-only terms (`proof_terms`), and dense `ValueId` remapping
(`value_ids`).
*/

#[path = "expression_clone/expression_clone.rs"]
mod expression_clone;
mod expression_ops;
#[path = "integer_types/integer_types.rs"]
mod integer_types;
mod proof_terms;
#[path = "propositions/propositions.rs"]
mod propositions;
#[path = "scalar_terms/scalar_terms.rs"]
mod scalar_terms;
#[path = "value_ids/value_ids.rs"]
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
