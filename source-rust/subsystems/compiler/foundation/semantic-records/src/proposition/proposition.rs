// We assemble the compiler's proposition calculus here: `Proposition` and
// `PropositionContext` (`propositions`), fixed/address/unbounded `IntegerType`
// and `IntegerMathTerm` (`integer_types`), `ScalarType` and `ScalarTerm`
// (`scalar_terms`), erased `ProofTerm` (`proof_terms`), and dense `ValueId`
// remapping (`value_ids`). Expression cloning (`expression_clone`) and
// stack-safe `Drop`/`Eq`/`Ord`/`Hash` (`expression_ops`) live in sibling
// submodules so deeply nested trees cannot overflow the Rust call stack.

// This module owns only the data representations, structural operations, and
// well-formedness validators for propositions and terms. It does not discharge
// obligations, simplify formulas, or evaluate runtime values; those belong to
// the lowered-form checker and downstream consumers.

#[path = "expression_clone/expression_clone.rs"]
mod expression_clone;
#[path = "expression_ops/expression_ops.rs"]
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
    BooleanWidth, CanonicalStructuralPathSegment, IeeeFloatComparisonKind, IeeeFloatFormat,
    IeeeFloatStructuralField, IeeeFloatValue, ScalarReadProjection, ScalarTerm, ScalarType,
    StructuralCaseSubject,
};

pub(crate) fn purge_thread_local_scratch() {
    expression_ops::purge_thread_local_scratch();
    propositions::purge_thread_local_scratch();
}

#[cfg(test)]
mod tests;
