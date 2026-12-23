// Resolves retained structural runtime-index operands against the admitted
// obligation fact catalog without reopening earlier function bodies.

use crate::preparation::LegalizationError;
use legalized_operations::LegalizedRuntimeIndexOperand;

/// Resolve retained proof keys against the admitted catalog, without reading
/// an earlier function body or recomputing its structural projection.
pub(crate) fn retained_operands<'a>(
    facts: impl Into<super::obligations::ObligationFacts<'a>>,
    machine: semantic_vocabulary::MachineId,
    owner: impl Into<optimization_unit::AcceptedObligationOwner>,
    indices: &[target_operations::TargetStructuralRuntimeIndex],
) -> Result<Vec<LegalizedRuntimeIndexOperand>, LegalizationError> {
    let facts = facts.into();
    let owner = owner.into();
    indices
        .iter()
        .map(|index| {
            let accepted_fact =
                super::obligations::retained_fact(facts, machine, owner, index.obligation)?;
            Ok(LegalizedRuntimeIndexOperand {
                operand: abstract_operations::AbstractResult {
                    value: index.operand.source_value(),
                    scalar_type: index.operand.scalar_type(),
                },
                stride: index.stride,
                extent: index.extent,
                obligation: index.obligation,
                accepted_fact,
            })
        })
        .collect()
}

#[cfg(test)]
mod retained_tests;
