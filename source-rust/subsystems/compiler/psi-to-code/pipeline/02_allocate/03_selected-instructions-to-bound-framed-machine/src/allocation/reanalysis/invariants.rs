// Enforces the post-copy reanalysis invariant that zero fixed-view entry transitions remain in the re-analyzed legality facts.

use crate::allocation::ValidatedAllocationLegality;

use super::OptimizedSelectedReanalysisError;

// Downstream transition-free home assignment assumes fixed-view copy recovery
// eliminated every entry transition; fail closed if any survived.
pub(crate) fn require_no_transitions(
    legality: &ValidatedAllocationLegality,
) -> Result<(), OptimizedSelectedReanalysisError> {
    let count = legality.receipt().entry_transition_count();
    if count != 0 {
        return Err(OptimizedSelectedReanalysisError::RemainingTransitions { count });
    }
    Ok(())
}
