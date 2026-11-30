pub(crate) mod admission;
pub(crate) mod rewrite;

use std::sync::Arc;

use optimization_core::OptimizationUnitIdentity;
use selected_instructions::SelectedInstructionPlan;
use semantic_vocabulary::WorkScheduleIdentity;

pub use rewrite::rematerialize_selected_runtime_value;

validated_transformed_receipt!(
    ValidatedRuntimeRematerialization,
    RuntimeRematerializationReceipt
);

rewrite_receipt!(RuntimeRematerializationReceipt);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeRematerializationError {
    SourceMismatch,
    UnsupportedValue,
    UnsupportedControlFlow,
    UnsupportedUse,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
}

failed_display!(
    RuntimeRematerializationError,
    "invalid runtime-value rematerialization"
);
