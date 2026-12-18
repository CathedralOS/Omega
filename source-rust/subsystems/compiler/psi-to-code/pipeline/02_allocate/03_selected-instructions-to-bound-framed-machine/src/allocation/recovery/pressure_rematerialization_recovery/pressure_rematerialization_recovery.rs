// Active-resident immediate `u64` rematerialization before future flexible uses.
//
// When register pressure forces a victim out of a physical register and the
// victim is an active-resident `MaterializeI64` value with one or more later
// unpinned uses in the same block, we avoid allocating a stack spill slot by
// emitting a fresh `MaterializeI64` immediately before the first rewritten use
// and retargeting the eligible future uses to the new virtual register.
// `rematerialize_selected_active_resident` delegates candidate derivation,
// rewrite application, and budget accounting to `compute`, then seals the
// resulting `PressureRematerializationPlan` and transformed
// `SelectedInstructionPlan` with a `PressureRematerializationReceipt`.

// Scope boundary: this module handles only active-resident `MaterializeI64`
// victims whose future flexible uses stay within the defining block and match
// the active `PressureRematerializationPolicy` arity. Cross-block
// rematerialization (frame addresses, float/packed constants, read-only loads)
// and stack spilling belong to `runtime_spill_and_split`.

use crate::allocation::{
    ValidatedAllocatorAvailability, ValidatedLiveRanges, ValidatedRecoveryClassifications,
    ValidatedSelectedAnalysis,
};
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity,
};

#[path = "compute/compute.rs"]
pub(crate) mod compute;
pub(crate) mod receipt;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget, OptimizationWorkUsage};
use register_homes::AllocatorAvailabilityIdentity;
pub use register_homes::{
    FunctionPressureRematerialization, PressureRematerializationAction,
    PressureRematerializationPlan, PressureRematerializationPolicy,
    PressureRematerializationRewrite,
};
use selected_instructions::SelectedInstructionPlan;
use semantic_vocabulary::WorkScheduleIdentity;

pub fn rematerialize_selected_active_resident<S: ValidatedSelectedAnalysis>(
    selected: &S,
    ranges: &ValidatedLiveRanges,
    recovery: &ValidatedRecoveryClassifications,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    constraints: &PreparedRegisterConstraintCatalog,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    policy: PressureRematerializationPolicy,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<ValidatedPressureRematerialization, PressureRematerializationError> {
    let compute::ComputedPressureRematerialization {
        plan,
        transformed,
        applied,
        rewritten_uses,
    } = compute::compute_terminal_pressure_rematerialization(
        selected,
        ranges,
        recovery,
        availability,
        register_environment,
        constraints,
        selected_keys,
        policy,
        budget,
    )?;
    let receipt = receipt::bind(&plan, transformed.functions.len(), applied, rewritten_uses);
    Ok(ValidatedPressureRematerialization {
        plan,
        transformed,
        receipt,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PressureRematerializationReceipt {
    pub(crate) register_environment: TargetRegisterEnvironmentIdentity,
    pub(crate) allocator_availability: AllocatorAvailabilityIdentity,
    pub(crate) optimization_unit: OptimizationUnitIdentity,
    pub(crate) work_schedule: WorkScheduleIdentity,
    pub(crate) policy: PressureRematerializationPolicy,
    pub(crate) usage: OptimizationWorkUsage,
    pub(crate) function_count: usize, // Must equal `transformed.functions.len()`.
    pub(crate) applied_count: usize,  // Always >= 1; zero actions fail with `NoAction`.
    pub(crate) rewritten_use_count: usize, // Sum of `action.rewrites.len()` across all applied functions.
}

impl PressureRematerializationReceipt {
    receipt_accessor_rows!(PressureRematerializationReceipt {
        policy: PressureRematerializationPolicy,
        usage: OptimizationWorkUsage,
        function_count: usize,
        applied_count: usize,
        rewritten_use_count: usize,
    });
    shared_analysis_identity_accessors!(pub);
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedPressureRematerialization {
    pub(crate) plan: PressureRematerializationPlan,
    pub(crate) transformed: std::sync::Arc<SelectedInstructionPlan>, // Shared with `plan.transformed_selected`.
    pub(crate) receipt: PressureRematerializationReceipt,
}

impl ValidatedPressureRematerialization {
    pub const fn plan(&self) -> &PressureRematerializationPlan {
        &self.plan
    }
    pub fn shared_transformed(&self) -> std::sync::Arc<SelectedInstructionPlan> {
        std::sync::Arc::clone(&self.transformed)
    }

    pub fn transformed(&self) -> &SelectedInstructionPlan {
        &self.transformed
    }
    receipt_accessor_rows!(ref ValidatedPressureRematerialization {
        receipt: PressureRematerializationReceipt,
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PressureRematerializationError {
    RootMismatch,
    WorkOverflow,
    BudgetExceeded {
        required: OptimizationWorkUsage,
        budget: OptimizationWorkBudget,
    },
    FunctionMismatch {
        function: usize,
    },
    FutureUseMismatch {
        function: usize,
    },
    MaterializeMismatch {
        function: usize,
    },
    MaterializeConstraintMismatch,
    IdentifierOverflow {
        function: usize,
    },
    DecisionMismatch {
        function: usize,
    },
    NoAction,
}

failed_display!(
    PressureRematerializationError,
    "terminal pressure rematerialization failed"
);
