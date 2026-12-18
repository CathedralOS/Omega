// Re-exports budgeted closed integer evaluation and combines it with open-term constant-difference ordering in `compare_integer_math_terms`.

use super::open_terms;
use semantic_vocabulary::IntegerMathTerm;
use std::cmp::Ordering;

pub(crate) use closed_predicates::check_integer_math_term_size;
pub use closed_predicates::{
    ClosedIntegerEvaluationError, ClosedIntegerEvaluator, big_integer_literal,
};

pub fn compare_integer_math_terms(
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
) -> Result<Option<Ordering>, ClosedIntegerEvaluationError> {
    let mut evaluator = ClosedIntegerEvaluator::default();
    if let Some(ordering) = evaluator.compare(left, right)? {
        return Ok(Some(ordering));
    }
    open_terms::constant_difference_ordering(left, right)
}
