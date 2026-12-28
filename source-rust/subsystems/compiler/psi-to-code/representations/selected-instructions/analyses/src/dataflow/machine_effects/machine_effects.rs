// Pre-allocation machine-effect analysis and catalog admission
// (`analyze_machine_effects`, `analyze_pre_allocation_machine_effects`,
// `prepared_machine_effect_catalog`, `ValidatedPreAllocationMachineEffects`).
//
// `prepared_machine_effect_catalog` resolves the canonical ISA-owned
// `PreparedMachineEffectCatalog` for a `NativeTarget` and its constraint
// catalog. `analyze_machine_effects` feeds that catalog and a
// `ValidatedTargetRegisterEnvironment` into `facts` to verify every selected
// instruction's operand/implicit-register constraints and derive its
// per-instruction unit uses/defs/clobbers, memory footprints, trap behaviors,
// barriers, call effects, cleanup actions, and ISA encoding alternatives.

// Scope boundary: this module computes pre-allocation machine effects over
// virtual-register selected instructions. It does not choose among encoding
// alternatives or assign physical register homes; register allocation and
// post-allocation encoding consume the sealed `PreAllocationMachineEffectPlan`.

// Provenance: catalog-handoff identity and foreign-validation tests live in
// `catalog_handoff_tests.rs`; indirect-call and suspension-crossing tests live
// in `indirect_call_tests.rs`.

mod analysis;
mod catalog;
mod error;
#[path = "facts/facts.rs"]
mod facts;

pub use error::MachineEffectStageError;
pub use facts::MachineEffectDerivation;
pub use facts::MachineEffectError;
pub use facts::PreparedFunctionEffects;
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

/// Machine effects derived one function at a time from the catalog that
/// `prepared_machine_effect_catalog` returned for this environment.
pub fn derive_machine_effects<'a, S: SelectedProgramView>(
    selected: &'a S,
    environment: &'a ValidatedTargetRegisterEnvironment,
    catalog: &'a selected_instructions::PreparedMachineEffectCatalog,
) -> Result<MachineEffectDerivation<'a>, MachineEffectStageError> {
    analysis::derive(selected, environment, catalog)
}

/// Validate `catalog` against `environment` once before streaming per-function
/// machine effects through [`prepare_function_machine_effects`].
pub fn validate_machine_effect_catalog(
    environment: &ValidatedTargetRegisterEnvironment,
    catalog: &selected_instructions::PreparedMachineEffectCatalog,
) -> Result<(), MachineEffectStageError> {
    facts::validate_catalog_for_environment(environment, catalog)
        .map_err(MachineEffectStageError::Analysis)
}

/// Prepare per-function machine-effect validation indices directly from a single
/// `SelectedFunction` without wrapping it in a synthetic `SelectedInstructionPlan`.
pub fn prepare_function_machine_effects<'a>(
    function: &'a selected_instructions::SelectedFunction,
    environment: &'a ValidatedTargetRegisterEnvironment,
    catalog: &'a selected_instructions::PreparedMachineEffectCatalog,
) -> Result<PreparedFunctionEffects<'a, 'a>, MachineEffectStageError> {
    facts::prepare_function_effects(function, environment, catalog)
        .map_err(MachineEffectStageError::Analysis)
}

#[cfg(test)]
mod catalog_handoff_tests;

#[cfg(test)]
pub(crate) mod indirect_call_tests;
