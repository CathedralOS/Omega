// Indexes boundary settlement bindings and enforces that every boundary call
// is covered by either an installed provider or a settlement binding with no
// overlap, gaps, or unused entries.

use super::installed_provider_calls::{BoundaryCallsByKey, InstalledCallsByCall};
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use semantic_vocabulary::BoundaryMachineId;
use target_operations::BoundarySettlementBinding;

pub(crate) type SettlementsByBoundary = DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>;

pub(crate) fn index_settlement_bindings(
    boundary_machines: &DenseIdMap<BoundaryMachineId, &terminal_psi::BoundaryMachineDeclaration>,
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
        if !boundary_machines.contains_key(&binding.boundary) {
            return Err(LoweringError::UnknownBoundarySettlement(binding.boundary));
        }
    }
    Ok(settlements_by_boundary)
}

pub(crate) fn validate_settlement_roster(
    settlements_by_boundary: &SettlementsByBoundary,
    installed_by_call: &InstalledCallsByCall,
    boundary_calls: &BoundaryCallsByKey<'_>,
) -> Result<(), LoweringError> {
    // Installed providers and boundary settlements partition the boundary
    // roster: a boundary cannot be served by both, and if any call to a
    // boundary uses an installed provider then every call to that boundary
    // must have an installed-provider entry.
    if !installed_by_call.is_empty() {
        let mut installed_boundaries: Vec<BoundaryMachineId> = installed_by_call
            .keys()
            .map(|(_, _, boundary)| *boundary)
            .collect();
        if installed_boundaries.len() > 1 {
            if !installed_boundaries.is_sorted() {
                installed_boundaries.sort_unstable();
            }
            installed_boundaries.dedup();
        }
        if let Some(boundary) = settlements_by_boundary
            .keys()
            .find(|boundary| installed_boundaries.binary_search(boundary).is_ok())
        {
            return Err(LoweringError::BoundarySettlementOverlapsInstalledProvider(
                boundary,
            ));
        }
        if let Some((machine, operation, boundary)) = boundary_calls
            .keys()
            .find(|key| {
                installed_boundaries.binary_search(&key.2).is_ok()
                    && !installed_by_call.contains_key(key)
            })
            .copied()
        {
            return Err(LoweringError::PartialInstalledProviderBoundary {
                machine,
                invocation_site: operation,
                boundary,
            });
        }
    }
    let mut required_settlements: Vec<BoundaryMachineId> = boundary_calls
        .keys()
        .filter_map(|key| (!installed_by_call.contains_key(key)).then_some(key.2))
        .collect();
    if required_settlements.len() > 1 {
        if !required_settlements.is_sorted() {
            required_settlements.sort_unstable();
        }
        required_settlements.dedup();
    }
    for &boundary in &required_settlements {
        if !settlements_by_boundary.contains_key(&boundary) {
            return Err(LoweringError::MissingBoundarySettlement(boundary));
        }
    }
    if let Some(extra) = settlements_by_boundary
        .keys()
        .find(|boundary| required_settlements.binary_search(boundary).is_err())
    {
        return Err(LoweringError::UnusedBoundarySettlement(extra));
    }
    Ok(())
}

#[test]
fn only_an_admitted_site_can_account_for_a_pruned_settlement() {
    use super::installed_provider_calls::BoundarySite;
    use semantic_vocabulary::{MachineId, OperationId};
    use target_vocabulary::{
        BoundaryExecutionBinding, CompilerBuiltinExecution, HostedExitProcessI32Realization,
    };

    let boundary = BoundaryMachineId::new(1).unwrap();
    let key = (
        MachineId::new(1).unwrap(),
        OperationId::new(2).unwrap().into(),
        boundary,
    );
    let mut settlements = SettlementsByBoundary::new();
    let installed = InstalledCallsByCall::new();
    let mut calls = BoundaryCallsByKey::new();
    calls.insert(key, BoundarySite::AdmittedOnly);
    assert!(matches!(
        validate_settlement_roster(&settlements, &installed, &calls),
        Err(LoweringError::MissingBoundarySettlement(id)) if id == boundary
    ));
    settlements.insert(
        boundary,
        BoundarySettlementBinding {
            boundary,
            execution: BoundaryExecutionBinding::CompilerBuiltin(
                CompilerBuiltinExecution::HostedExitProcessI32,
            ),
            realization: HostedExitProcessI32Realization.into(),
        },
    );
    validate_settlement_roster(&settlements, &installed, &calls).unwrap();
    assert!(matches!(
        validate_settlement_roster(&settlements, &installed, &BoundaryCallsByKey::new()),
        Err(LoweringError::UnusedBoundarySettlement(id)) if id == boundary
    ));
}
