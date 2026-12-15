mod compute;
mod foreign_call;
mod validate;

pub use compute::{machine_alternative_is_transparent, machine_semantic_kind};
pub use selected_instructions::PreAllocationMachineEffectPlan;

use crate::SelectedProgramView;
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};
use selected_instructions::PreparedMachineEffectCatalog;
use selected_instructions::SelectedInstructionId;
use std::sync::Arc;

#[allow(clippy::too_many_arguments)]
pub fn analyze_pre_allocation_machine_effects<S: SelectedProgramView>(
    selected: &S,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    catalog: &PreparedMachineEffectCatalog,
) -> Result<ValidatedPreAllocationMachineEffects, MachineEffectError> {
    let plan = compute::compute_terminal_pre_allocation_machine_effects(
        selected,
        register_environment,
        physical,
        constraints,
        reservations,
        selected_keys,
        catalog,
    )?;
    validate::seal_pre_allocation_machine_effects(plan)
}

/// Machine effects analysis checked for the program its plan shares.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedPreAllocationMachineEffects {
    plan: Arc<PreAllocationMachineEffectPlan>,
}

impl ValidatedPreAllocationMachineEffects {
    pub fn plan(&self) -> &PreAllocationMachineEffectPlan {
        &self.plan
    }

    pub fn shared_plan(&self) -> Arc<PreAllocationMachineEffectPlan> {
        Arc::clone(&self.plan)
    }

    pub fn new(plan: PreAllocationMachineEffectPlan) -> Self {
        Self {
            plan: Arc::new(plan),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MachineEffectError {
    RegisterEnvironmentMismatch,
    CatalogTargetMismatch,
    CatalogConstraintMismatch,
    CatalogSelectedKeysMismatch,
    SelectedRootMismatch,
    MissingDeclaration {
        machine: semantic_vocabulary::MachineId,
        instruction: SelectedInstructionId,
        semantic: selected_instructions::MachineSemanticKind,
        constraint: register_model::RegisterConstraintKey,
    },
    AmbiguousDeclaration {
        instruction: SelectedInstructionId,
    },
    ConstraintEffectMismatch {
        instruction: SelectedInstructionId,
    },
    ConstraintOperandMismatch {
        machine: semantic_vocabulary::MachineId,
        instruction: SelectedInstructionId,
        semantic: selected_instructions::MachineSemanticKind,
        constraint: register_model::RegisterConstraintKey,
        detail: String,
    },
    WorkProvenanceMismatch {
        instruction: SelectedInstructionId,
    },
    NonCanonicalFunction,
    NonCanonicalBlock,
    InstructionMismatch {
        instruction: SelectedInstructionId,
    },
    IdentityMismatch,
}

failed_display!(MachineEffectError, "machine-effect analysis failed");
