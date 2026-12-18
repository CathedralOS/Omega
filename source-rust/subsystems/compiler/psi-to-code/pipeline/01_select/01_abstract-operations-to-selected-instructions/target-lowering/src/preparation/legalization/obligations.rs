// Looks up admitted obligation fact identities by `(machine, owner, obligation)`
// via binary search over the sorted, deduplicated fact catalog.

use crate::preparation::LegalizationError;
use semantic_vocabulary::ObligationId;

pub(crate) fn retained_fact(
    facts: &[optimization_unit::AcceptedObligationFact],
    machine: semantic_vocabulary::MachineId,
    owner: impl Into<optimization_unit::AcceptedObligationOwner>,
    obligation: ObligationId,
) -> Result<optimization_core::AcceptedObligationFactIdentity, LegalizationError> {
    matching_fact(facts, machine, owner.into(), obligation)
        .map(|fact| fact.identity)
        .ok_or_else(LegalizationError::custody)
}

fn matching_fact(
    facts: &[optimization_unit::AcceptedObligationFact],
    machine: semantic_vocabulary::MachineId,
    owner: optimization_unit::AcceptedObligationOwner,
    obligation: ObligationId,
) -> Option<&optimization_unit::AcceptedObligationFact> {
    // Attachment sorts these exact keys and admission rejects duplicates or
    // disorder. Borrow that index; don't scan or build another per-query one.
    facts
        .binary_search_by_key(&(machine, owner, obligation), |fact| {
            (fact.machine, fact.owner, fact.obligation)
        })
        .ok()
        .map(|position| &facts[position])
}
