// Pre-allocation machine effects of a selected instruction plan
// (`PreAllocationMachineEffectPlan`, `FunctionMachineEffects`,
// `BlockMachineEffects`, `InstructionMachineEffects`).
//
// We bind each selected instruction to its target register-unit uses/defs/clobbers,
// memory/trap/barrier/call/cleanup surface, and shared `MachineAlternative` slice
// from the validated `MachineEffectCatalog`. The plan holds the shared
// `Arc<SelectedInstructionPlan>` alongside the exact target, register-environment,
// register-constraint, and machine-effect catalog identities it was derived from.

// We do not hash `PreAllocationMachineEffectPlan` separately: a consumer that
// needs to verify which program the effects belong to compares `selected`
// directly (by `Arc` pointer or structural equality) and checks the bound
// catalog identities.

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
    pub selected: Arc<SelectedInstructionPlan>, // Exact selected plan these per-instruction effects describe.
    pub optimization_unit: OptimizationUnitIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub target: NativeTarget,
    pub register_environment: TargetRegisterEnvironmentIdentity,
    pub register_constraints: RegisterConstraintCatalogIdentity,
    pub machine_effect_catalog: MachineEffectCatalogIdentity, // Catalog whose declarations supplied every `InstructionMachineEffects::alternatives`.
    pub functions: Vec<FunctionMachineEffects>,               // Parallel to `selected.functions`.
}
