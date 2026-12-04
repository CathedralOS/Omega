/*
We compute, encode, and validate active-resident immediate `u64`
rematerialization (`ValidatedPressureRematerialization`) before single or
multiple future flexible uses to relieve register pressure without spilling to
the stack frame.
*/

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
    pub(crate) function_count: usize,
    pub(crate) applied_count: usize,
    pub(crate) rewritten_use_count: usize,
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
    pub(crate) transformed: std::sync::Arc<SelectedInstructionPlan>,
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
