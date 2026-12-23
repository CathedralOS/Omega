// Bridges `ValidatedTargetRegisterEnvironment` and the canonical catalog into `analyze_pre_allocation_machine_effects`.

use crate::ValidatedPreAllocationMachineEffects;
use crate::analyze_pre_allocation_machine_effects;

use register_environment::ValidatedTargetRegisterEnvironment;

use super::MachineEffectDerivation;
use super::MachineEffectStageError;
use super::catalog::prepared_catalog;

pub(super) fn analyze<S: crate::SelectedProgramView>(
    selected: &S,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<ValidatedPreAllocationMachineEffects, MachineEffectStageError> {
    let catalog = prepared_catalog(selected.selected_plan().target, environment.constraints())?;
    analyze_pre_allocation_machine_effects(
        selected,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        &catalog,
    )
    .map_err(MachineEffectStageError::Analysis)
}

/// Check the roots `analyze` checks, then derive functions on request.
pub(super) fn derive<'a, S: crate::SelectedProgramView>(
    selected: &'a S,
    environment: &'a ValidatedTargetRegisterEnvironment,
    catalog: &'a selected_instructions::PreparedMachineEffectCatalog,
) -> Result<MachineEffectDerivation<'a>, MachineEffectStageError> {
    MachineEffectDerivation::new(
        selected,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        catalog,
    )
    .map_err(MachineEffectStageError::Analysis)
}
