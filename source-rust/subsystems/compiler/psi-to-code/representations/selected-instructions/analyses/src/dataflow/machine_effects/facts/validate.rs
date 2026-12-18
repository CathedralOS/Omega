// Seals a computed `PreAllocationMachineEffectPlan` into `ValidatedPreAllocationMachineEffects`.

use super::{MachineEffectError, ValidatedPreAllocationMachineEffects};
use selected_instructions::PreAllocationMachineEffectPlan;

pub(crate) fn seal_pre_allocation_machine_effects(
    plan: PreAllocationMachineEffectPlan,
) -> Result<ValidatedPreAllocationMachineEffects, MachineEffectError> {
    Ok(ValidatedPreAllocationMachineEffects::new(plan))
}
