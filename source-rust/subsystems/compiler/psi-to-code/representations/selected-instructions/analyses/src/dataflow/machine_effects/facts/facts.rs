// Pre-allocation machine-effect computation and sealing
// (`analyze_pre_allocation_machine_effects`, `ValidatedPreAllocationMachineEffects`,
// `MachineEffectError`).
//
// `analyze_pre_allocation_machine_effects` checks that the selected program,
// target register environment, constraint catalog, and machine-effect catalog
// all share matching root identities, then delegates per-function computation
// to `compute` (using `foreign_call` for call-site constraint/declaration
// instantiation) and seals the resulting `PreAllocationMachineEffectPlan`
// through `validate`. `MachineEffectDerivation` performs the same checks and
// hands out one function at a time, so a single reader never holds the
// whole program's rows.

// Scope boundary: this module owns instruction-level effect derivation and
// constraint verification against an already-prepared catalog. Target catalog
// lookup and architecture dispatch live one level up in `machine_effects`.

mod compute;
mod foreign_call;
mod validate;

pub use compute::{
    MachineEffectDerivation, PreparedFunctionEffects, machine_alternative_is_transparent,
    machine_semantic_kind, prepare_function_effects, validate_catalog_for_environment,
};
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

pub fn analyze_pre_allocation_machine_effects<S: SelectedProgramView>(
    selected: &S,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    catalog: &PreparedMachineEffectCatalog,
) -> Result<ValidatedPreAllocationMachineEffects, MachineEffectError> {
    let plan = MachineEffectDerivation::new(
        selected,
        register_environment,
        physical,
        constraints,
        reservations,
        selected_keys,
        catalog,
    )?
    .into_plan()?;
    validate::seal_pre_allocation_machine_effects(plan)
}

/// Machine effects analysis checked for the program its plan shares.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedPreAllocationMachineEffects {
    plan: Arc<PreAllocationMachineEffectPlan>, // Shared across downstream stages; constructed only after root and instruction-constraint checks pass.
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
        detail: std::sync::Arc<str>,
    },
    WorkProvenanceMismatch {
        instruction: SelectedInstructionId,
    },
    InstructionMismatch {
        instruction: SelectedInstructionId,
    },
    IdentityMismatch,
}

failed_display!(MachineEffectError, "machine-effect analysis failed");
