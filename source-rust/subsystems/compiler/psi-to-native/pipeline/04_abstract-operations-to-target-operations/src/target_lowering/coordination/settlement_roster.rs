use super::installed_provider_calls::BoundaryCallsByKey;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::selected_boundary_calls::SelectedCallsByCall;
use abstract_operations::AbstractOperationPlan;
use semantic_vocabulary::BoundaryMachineId;
use std::collections::BTreeSet;
use target_operations::BoundarySettlementBinding;

pub(crate) type SettlementsByBoundary = DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>;

pub(crate) fn index_settlement_bindings(
    plan: &AbstractOperationPlan,
    settlement_bindings: &[BoundarySettlementBinding],
) -> Result<SettlementsByBoundary, LoweringError> {
    let mut settlements_by_boundary = SettlementsByBoundary::new();
    for binding in settlement_bindings {
        if settlements_by_boundary
            .insert(binding.boundary, binding.clone())
            .is_some()
        {
            return Err(LoweringError::DuplicateBoundarySettlement(binding.boundary));
        }
        if !plan
            .boundary_machines
            .iter()
            .any(|boundary| boundary.id == binding.boundary)
        {
            return Err(LoweringError::UnknownBoundarySettlement(binding.boundary));
        }
    }
    Ok(settlements_by_boundary)
}

pub(crate) fn validate_settlement_roster(
    settlements_by_boundary: &SettlementsByBoundary,
    installed_by_call: &SelectedCallsByCall,
    boundary_calls: &BoundaryCallsByKey<'_>,
) -> Result<(), LoweringError> {
    let installed_boundaries = installed_by_call
        .keys()
        .map(|(_, _, boundary)| *boundary)
        .collect::<BTreeSet<_>>();
    if let Some(boundary) = settlements_by_boundary
        .keys()
        .find(|boundary| installed_boundaries.contains(boundary))
    {
        return Err(LoweringError::BoundarySettlementOverlapsInstalledProvider(
            boundary,
        ));
    }
    if let Some((machine, operation, boundary)) = boundary_calls
        .keys()
        .find(|key| installed_boundaries.contains(&key.2) && !installed_by_call.contains_key(key))
        .copied()
    {
        return Err(LoweringError::PartialInstalledProviderBoundary {
            machine,
            invocation_site: operation,
            boundary,
        });
    }
    let required_settlements = boundary_calls
        .keys()
        .filter_map(|key| (!installed_by_call.contains_key(key)).then_some(key.2))
        .collect::<BTreeSet<_>>();
    for boundary in &required_settlements {
        if !settlements_by_boundary.contains_key(boundary) {
            return Err(LoweringError::MissingBoundarySettlement(*boundary));
        }
    }
    if let Some(extra) = settlements_by_boundary
        .keys()
        .find(|boundary| !required_settlements.contains(boundary))
    {
        return Err(LoweringError::UnusedBoundarySettlement(extra));
    }
    Ok(())
}
