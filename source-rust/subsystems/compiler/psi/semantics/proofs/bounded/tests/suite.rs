// Single-binary integration test harness for bounded proof admission, grouping
// admission, indexed-data, integer-bounds, logic, predicate, and theorem suites.

mod common;

#[path = "admission/source_checked_authority.rs"]
mod source_checked_authority;
#[path = "admission/theorem_proof_evidence_admission.rs"]
mod theorem_proof_evidence_admission;

#[path = "indexed_data/derivation.rs"]
mod indexed_derivation;
#[path = "indexed_data/levels.rs"]
mod indexed_levels;
#[path = "indexed_data/mutual.rs"]
mod indexed_mutual;
#[path = "indexed_data/nested.rs"]
mod indexed_nested;
#[path = "indexed_data/relations.rs"]
mod indexed_relations;
#[path = "indexed_data/vector.rs"]
mod indexed_vector;

#[path = "integer_bounds/bitwise_sibling_premises.rs"]
mod bitwise_sibling_premises;
#[path = "integer_bounds/bitwise_within_prefix.rs"]
mod bitwise_within_prefix;
#[path = "integer_bounds/exact_multiply_result_bound.rs"]
mod exact_multiply_result_bound;
#[path = "integer_bounds/integer_order_weakening.rs"]
mod integer_order_weakening;
#[path = "integer_bounds/multiple_remainder.rs"]
mod multiple_remainder;
#[path = "integer_bounds/quotient_at_most_dividend.rs"]
mod quotient_at_most_dividend;
#[path = "integer_bounds/remainder_within_dividend.rs"]
mod remainder_within_dividend;

#[path = "logic/contradiction_elimination.rs"]
mod contradiction_elimination;
#[path = "logic/equality_symmetry.rs"]
mod equality_symmetry;
#[path = "logic/nonconstructive_existence.rs"]
mod nonconstructive_existence;

#[path = "predicates/predicate_conversion.rs"]
mod predicate_conversion;
#[path = "predicates/predicate_denotation.rs"]
mod predicate_denotation;
#[path = "predicates/value_equality_transport.rs"]
mod value_equality_transport;

#[path = "theorems/sum_subjects.rs"]
mod sum_subjects;
#[path = "theorems/theorem_parameters.rs"]
mod theorem_parameters;
