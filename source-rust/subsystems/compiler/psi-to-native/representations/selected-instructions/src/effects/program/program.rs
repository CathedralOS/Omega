/*
  Pre-allocation machine effects of a selected instruction plan
  (`PreAllocationMachineEffectPlan`, `FunctionMachineEffects`,
  `BlockMachineEffects`, `InstructionMachineEffects`) bound to the plan they
  describe and to its exact target, register-constraint, and machine-effect
  catalog identities. The plan shares that `SelectedInstructionPlan`; a reader
  that must know which program the effects describe compares it directly.
*/

mod instructions;

pub use instructions::{BlockMachineEffects, FunctionMachineEffects, InstructionMachineEffects};

use crate::{MachineEffectCatalogIdentity, SelectedInstructionPlan};
use optimization_core::OptimizationUnitIdentity;
use register_model::{RegisterConstraintCatalogIdentity, TargetRegisterEnvironmentIdentity};
use semantic_vocabulary::WorkScheduleIdentity;
use std::sync::Arc;
use target::NativeTarget;

impl PreAllocationMachineEffectPlan {
    pub fn blocks(&self) -> impl Iterator<Item = &BlockMachineEffects> + '_ {
        self.functions.iter().flat_map(|function| &function.blocks)
    }

    pub fn instructions(&self) -> impl Iterator<Item = &InstructionMachineEffects> + '_ {
        self.functions
            .iter()
            .flat_map(|function| function.instructions())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreAllocationMachineEffectPlan {
    pub selected: Arc<SelectedInstructionPlan>,
    pub optimization_unit: OptimizationUnitIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub target: NativeTarget,
    pub register_environment: TargetRegisterEnvironmentIdentity,
    pub register_constraints: RegisterConstraintCatalogIdentity,
    pub machine_effect_catalog: MachineEffectCatalogIdentity,
    pub functions: Vec<FunctionMachineEffects>,
}
