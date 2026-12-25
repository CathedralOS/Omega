// Looks up admitted obligation fact identities by `(machine, owner, obligation)`
// via binary search over the sorted, deduplicated fact catalog, resolving
// caller-local IDs created by abstract-operation inlining back to their origin
// `(MachineId, owner)` without mutating sealed Terminal Psi obligation tables.

use crate::preparation::LegalizationError;
use abstract_operations::InlinedProvenanceOrigins;
use optimization_unit::{AcceptedObligationFact, AcceptedObligationOwner};
use semantic_vocabulary::{MachineId, ObligationId};

#[derive(Clone, Copy)]
pub(crate) struct ObligationFacts<'a> {
    pub(crate) facts: &'a [AcceptedObligationFact],
    pub(crate) origins: Option<&'a InlinedProvenanceOrigins>,
}

impl<'a> ObligationFacts<'a> {
    pub(crate) const fn new(
        facts: &'a [AcceptedObligationFact],
        origins: Option<&'a InlinedProvenanceOrigins>,
    ) -> Self {
        Self { facts, origins }
    }
}

impl<'a> From<&'a [AcceptedObligationFact]> for ObligationFacts<'a> {
    fn from(facts: &'a [AcceptedObligationFact]) -> Self {
        Self {
            facts,
            origins: None,
        }
    }
}

impl<'a, const N: usize> From<&'a [AcceptedObligationFact; N]> for ObligationFacts<'a> {
    fn from(facts: &'a [AcceptedObligationFact; N]) -> Self {
        Self {
            facts: facts.as_slice(),
            origins: None,
        }
    }
}

impl<'a> From<&'a Vec<AcceptedObligationFact>> for ObligationFacts<'a> {
    fn from(facts: &'a Vec<AcceptedObligationFact>) -> Self {
        Self {
            facts: facts.as_slice(),
            origins: None,
        }
    }
}

pub(crate) fn retained_fact<'a>(
    facts: impl Into<ObligationFacts<'a>>,
    machine: MachineId,
    owner: impl Into<AcceptedObligationOwner>,
    obligation: ObligationId,
) -> Result<optimization_core::AcceptedObligationFactIdentity, LegalizationError> {
    let lookup = facts.into();
    let owner = owner.into();
    let (resolved_machine, resolved_owner, resolved_obligation) = match lookup.origins {
        Some(origins) if !origins.is_empty() => match owner {
            AcceptedObligationOwner::Operation(operation) => {
                let (origin_machine, origin_op, origin_obligation) =
                    origins.resolve_obligation(machine, operation, obligation);
                (
                    origin_machine,
                    AcceptedObligationOwner::Operation(origin_op),
                    origin_obligation,
                )
            }
            AcceptedObligationOwner::Edge(edge) => {
                let (origin_machine, origin_edge) = origins.resolve_edge(machine, edge);
                (
                    origin_machine,
                    AcceptedObligationOwner::Edge(origin_edge),
                    obligation,
                )
            }
            AcceptedObligationOwner::Terminator(block) => {
                let (origin_machine, origin_block) = origins.resolve_block(machine, block);
                (
                    origin_machine,
                    AcceptedObligationOwner::Terminator(origin_block),
                    obligation,
                )
            }
        },
        _ => (machine, owner, obligation),
    };
    matching_fact(
        lookup.facts,
        resolved_machine,
        resolved_owner,
        resolved_obligation,
    )
    .map(|fact| fact.identity)
    .ok_or_else(LegalizationError::custody)
}

fn matching_fact(
    facts: &[AcceptedObligationFact],
    machine: MachineId,
    owner: AcceptedObligationOwner,
    obligation: ObligationId,
) -> Option<&AcceptedObligationFact> {
    // Attachment sorts these exact keys and admission rejects duplicates or
    // disorder. Borrow that index; don't scan or build another per-query one.
    facts
        .binary_search_by_key(&(machine, owner, obligation), |fact| {
            (fact.machine, fact.owner, fact.obligation)
        })
        .ok()
        .map(|position| &facts[position])
}
