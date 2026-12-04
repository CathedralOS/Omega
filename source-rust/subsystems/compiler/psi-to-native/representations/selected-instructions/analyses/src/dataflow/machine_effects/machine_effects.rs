/*
  Pre-allocation machine-effect analysis and catalog admission
  (`analyze_machine_effects`, `analyze_pre_allocation_machine_effects`,
  `prepared_machine_effect_catalog`, `ValidatedPreAllocationMachineEffects`).

  Derives per-instruction register-unit uses/defs/clobbers, memory footprints,
  trap behaviors, barriers, call effects, cleanup actions, and ISA encoding
  alternatives from a `SelectedInstructionPlan` and its target environment.
*/

mod analysis;
mod catalog;
mod error;
#[path = "facts/facts.rs"]
mod facts;

pub use error::MachineEffectStageError;
pub use facts::MachineEffectError;
pub use facts::ValidatedPreAllocationMachineEffects;
pub use facts::{
    analyze_pre_allocation_machine_effects, machine_alternative_is_transparent,
    machine_semantic_kind,
};

use crate::SelectedProgramView;
use register_environment::ValidatedTargetRegisterEnvironment;

pub fn prepared_machine_effect_catalog(
    target: target::NativeTarget,
    constraints: &register_model::PreparedRegisterConstraintCatalog,
) -> Result<
    std::sync::Arc<selected_instructions::PreparedMachineEffectCatalog>,
    MachineEffectStageError,
> {
    catalog::prepared_catalog(target, constraints)
}

pub fn analyze_machine_effects<S: SelectedProgramView>(
    selected: &S,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<ValidatedPreAllocationMachineEffects, MachineEffectStageError> {
    analysis::analyze(selected, environment)
}

#[cfg(test)]
mod catalog_handoff_tests;

#[cfg(test)]
pub(crate) mod indirect_call_tests;
