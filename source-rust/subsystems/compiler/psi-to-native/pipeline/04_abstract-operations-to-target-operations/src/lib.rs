//! Lower optimized abstract operations, prepare their target instructions and publish the facts needed by emission.
#![forbid(unsafe_code)]

pub use native_body_plan::NativeBodyPlan;

mod abstract_input;
mod descriptor_input;
mod emission_facts;
mod preparation;
mod target_lowering;
mod target_replay;
#[cfg(any(test, feature = "test-support"))]
pub mod test_support;
pub use abstract_input::AbstractInputError;
pub use target_lowering::{LoweringError, OptimizedTargetLoweringRequest};
pub use target_replay::RetainedTargetOperations;

#[derive(Debug)]
pub enum NativeBodyPlanningError {
    AbstractInput(AbstractInputError),
    Target(LoweringError),
}

/// Stage 04 publishes the prepared body plan and, when requested for explicit
/// target correspondence replay, keeps the archived inputs beside it rather
/// than threading them through downstream stages.
pub struct TargetLoweringOutput {
    pub plan: NativeBodyPlan,
    pub replay: Option<RetainedTargetOperations>,
}

impl TargetLoweringOutput {
    pub fn release_replay(&mut self) {
        self.replay = None;
        self.plan.release_audit_token();
    }
}

/// Admit Stage 02's verified abstract program, lower it to target operations,
/// and publish the sealed `NativeBodyPlan` for instruction selection.
pub fn lower_abstract_body(
    input: verified_optimization_input::VerifiedPsiOptimizationInput,
    selections: &optimization_core::OptimizationSelections,
    budget_per_pass: optimization_core::OptimizationWorkBudget,
    request: OptimizedTargetLoweringRequest<'_>,
    retain_original: bool,
) -> Result<TargetLoweringOutput, NativeBodyPlanningError> {
    let (optimized, lowering_facts) =
        abstract_input::admit_abstract_body(input, selections, budget_per_pass)
            .map_err(NativeBodyPlanningError::AbstractInput)?;
    target_lowering::lower_native_body(optimized, lowering_facts, request, retain_original)
        .map_err(NativeBodyPlanningError::Target)
}

pub mod replay {
    pub use crate::preparation::{
        TargetOperationAuditError, verify_execution_plan,
        verify_target_operation_plan_with_closed_module,
    };
    pub use crate::target_lowering::require_lowering_context;
    pub use crate::target_replay::{BoundaryOriginFacts, TargetOperationsForReplay};
}
