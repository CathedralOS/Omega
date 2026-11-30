/*
We define the typed type-reference vocabulary (`type_system::types`), closed
numeric types (`closed_numeric`), and proven case-membership type predicates
(`type_predicates`) in `TypedTrees`.
*/

pub mod closed_numeric;
pub use crate::source_state::type_identity;
pub(crate) mod type_predicates;
pub mod types;

/// Source type projection uses exact declarations and applied operands only.
/// It grants no ownership, lifetime or proof judgment.
pub mod source_projections;
