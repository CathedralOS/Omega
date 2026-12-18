// Independently checked integer proof rules: budgeted closed integer
// evaluation (`closed_integer`), open-term polynomial ring normalization
// (`open_terms`), fixed native integer helpers (`fixed_integer`), modular
// wrapping-word equality (`wrapping_equality`), and step-by-step witness
// checkers for affine chains (`integer_affine`), cast chains (`integer_cast`),
// shift chains (`integer_shift`), and correlated forbidden division roots
// (`integer_forbidden_root`).
//
// We re-decide closed arbitrary-precision integer relations under explicit node
// and limb budgets, normalize open polynomial expressions over Z or Z/2^N Z,
// and replay step-by-step witnesses against cited semantic axioms without
// trusting proof-builder heuristics.

// Scope boundary: this module owns integer-specific decision and witness rules.
// Floating-point rules, general propositional proof-node dispatch, and
// fixed-width bit-blasted or carry-automaton kernel deciders live in sibling
// modules (`kernel`, `proof`).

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
