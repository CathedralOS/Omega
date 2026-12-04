/*
    Independently checked integer rules: budgeted closed integer evaluation,
    open-term ring normalization, fixed native integer readings, and cast,
    forbidden-root, shift, and wrapping-equality witness replay.

    We re-decide closed arbitrary-precision integer relations under explicit node
    and limb budgets and replay step-by-step cast, shift, and correlated
    forbidden-root witnesses against cited semantic axioms.
*/

#[cfg(test)]
use semantic_vocabulary::IntegerType;
pub(crate) mod closed_integer;

pub(crate) mod fixed_integer;
pub(crate) use crate::integer_affine;
#[path = "integer_cast/integer_cast.rs"]
pub(crate) mod integer_cast;
#[path = "integer_forbidden_root/integer_forbidden_root.rs"]
pub(crate) mod integer_forbidden_root;
#[path = "integer_shift/integer_shift.rs"]
pub(crate) mod integer_shift;
#[path = "open_terms/open_terms.rs"]
pub(crate) mod open_terms;
#[path = "wrapping_equality/wrapping_equality.rs"]
pub(crate) mod wrapping_equality;

#[cfg(test)]
pub(crate) fn value(id: u64, integer_type: IntegerType) -> semantic_vocabulary::ScalarTerm {
    semantic_vocabulary::ScalarTerm::value(
        semantic_vocabulary::ValueId::new(id).expect("value"),
        semantic_vocabulary::ScalarType::Integer(integer_type),
    )
}
