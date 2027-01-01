// Core proof-search machinery supporting `Prover`:
// - `fact_tables` builds lazy exact-match, implication, and value-indexed CSR
//   fact tables (`ExactFacts`, `ImplicationConclusions`, `BoundFacts`) plus
//   `ProofSearchActivity` counters and budget handoff.
// - `reach` classifies whether an unproved goal depends on operations the
//   integer rules cannot bound (`Incomplete` vs. `NoDerivation`).
// - `splitting` handles contradiction search (`unreachable`, `refute`,
//   `refute_guard`), unit-propagated disjunction case splits, and in-place
//   implication/branch premise refutation.
// - `structural` drives `direct_leaf_proof`, `prove_direct`, and
//   `prove_structural` dispatch across every `Proposition` variant.
// - `translation` translates proved orders across arithmetic offsets, maps
//   operands through `IntegerAffineBound`, and connects equalities through
//   shared mathematical terms.
// - `transport` runs `ValueEqualityTransport` (normal, arrival, and landed
//   definitions) and primitive closed/reflexive judgments.

pub(super) mod fact_tables;
pub(super) mod reach;
pub(super) mod splitting;
pub(super) mod structural;
pub(super) mod translation;
pub(super) mod transport;

pub(crate) use fact_tables::CheckingScratch;
pub use fact_tables::ProofSearchActivity;
