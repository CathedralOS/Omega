// We provide the entry point for one `SelectedLowering` literal-fold pass
// (`fold_selected_incoming_literal`). It delegates target rule selection,
// single-use fold derivation, in-place function rewriting, and work-budget
// checking to `compute::compute_terminal_literal_fold`, totals the applied
// actions across all functions, and seals `ValidatedLiteralFold` through
// `receipt::admit_literal_fold`.
//
// Submodules split the declarative rules (`pair_rule/`), the fold execution
// engine (`compute/`), and receipt construction (`receipt`).

use crate::selected_rewrites::{ValidatedAllocatorAvailability, ValidatedSelectedAnalysis};
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity,
};

#[path = "compute/compute.rs"]
pub(crate) mod compute;
#[path = "pair_rule/pair_rule.rs"]
pub(crate) mod pair_rule;
pub(crate) mod receipt;

use optimization_core::{
    Optimization, OptimizationUnitIdentity, OptimizationWorkBudget, OptimizationWorkUsage,
};
pub(crate) use pair_rule::{
    PairResultDisposition, PairUnitDefRelation, SelectedInstructionPairRule,
};
use register_homes::AllocatorAvailabilityIdentity;
pub(crate) use register_homes::literal_fold::{
    FunctionLiteralFold, LiteralFoldAction, LiteralFoldPlan, LiteralFoldPolicy,
};
use selected_instructions::{MachineEffectCatalogIdentity, SelectedInstructionPlan};
use semantic_vocabulary::WorkScheduleIdentity;

pub(crate) fn fold_selected_incoming_literal<S: ValidatedSelectedAnalysis>(
    selected: &S,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    constraints: &PreparedRegisterConstraintCatalog,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    effect_catalog: &selected_instructions::PreparedMachineEffectCatalog,
    policy: LiteralFoldPolicy,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<ValidatedLiteralFold, LiteralFoldError> {
    let (plan, transformed) = compute::compute_terminal_literal_fold(
        selected,
        availability,
        register_environment,
        constraints,
        selected_keys,
        effect_catalog,
        policy,
        budget,
    )?;
    let applied_count = plan
        .functions
        .iter()
        .map(|function| function.actions.len())
        .sum();
    Ok(receipt::admit_literal_fold(
        plan,
        transformed,
        applied_count,
    ))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LiteralFoldValidationReceipt {
    pub(crate) register_environment: TargetRegisterEnvironmentIdentity,
    pub(crate) allocator_availability: AllocatorAvailabilityIdentity,
    pub(crate) machine_effect_catalog: MachineEffectCatalogIdentity,
    pub(crate) optimization_unit: OptimizationUnitIdentity,
    pub(crate) work_schedule: WorkScheduleIdentity,
    pub(crate) policy: LiteralFoldPolicy,
    pub(crate) usage: OptimizationWorkUsage,
    pub(crate) function_count: usize,
    pub(crate) applied_count: usize,
}

impl LiteralFoldValidationReceipt {
    receipt_accessor_rows!(LiteralFoldValidationReceipt {
        machine_effect_catalog: MachineEffectCatalogIdentity,
        policy: LiteralFoldPolicy,
        usage: OptimizationWorkUsage,
        function_count: usize,
        applied_count: usize,
    });
    shared_analysis_identity_accessors!(pub);
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedLiteralFold {
    pub(crate) plan: LiteralFoldPlan,
    pub(crate) transformed: std::sync::Arc<SelectedInstructionPlan>,
    pub(crate) receipt: LiteralFoldValidationReceipt,
}

impl ValidatedLiteralFold {
    pub const fn plan(&self) -> &LiteralFoldPlan {
        &self.plan
    }
    pub(crate) fn shared_transformed(&self) -> std::sync::Arc<SelectedInstructionPlan> {
        std::sync::Arc::clone(&self.transformed)
    }

    pub fn transformed(&self) -> &SelectedInstructionPlan {
        &self.transformed
    }
    receipt_accessor_rows!(ref ValidatedLiteralFold {
        receipt: LiteralFoldValidationReceipt,
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LiteralFoldError {
    RootMismatch,
    WorkOverflow,
    BudgetExceeded {
        required: OptimizationWorkUsage,
        budget: OptimizationWorkBudget,
    },
    FunctionMismatch {
        function: usize,
    },
    ConsumerMismatch {
        function: usize,
    },
    ImmediateConstraintMismatch,
    /// The target has no form, with the effects this optimization needs, for a rewrite
    /// it makes.
    UnsupportedTarget {
        optimization: Optimization,
    },
    IdentifierUnderflow {
        function: usize,
    },
    DecisionMismatch {
        function: usize,
    },
}

failed_display!(LiteralFoldError, "terminal literal fold failed");
