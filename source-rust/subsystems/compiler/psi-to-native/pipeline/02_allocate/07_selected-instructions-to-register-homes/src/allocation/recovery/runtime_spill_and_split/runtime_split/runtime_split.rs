pub(crate) mod admission;
pub(crate) mod before_use;
pub(crate) mod rewrite;

use std::sync::Arc;

use optimization_core::OptimizationUnitIdentity;
use selected_instructions::SelectedInstructionPlan;
use semantic_vocabulary::WorkScheduleIdentity;

pub(crate) use admission::visit_structural_registers;
pub use rewrite::split_selected_runtime_value;

validated_transformed_receipt!(ValidatedRuntimeSplit, RuntimeSplitReceipt);

rewrite_receipt!(RuntimeSplitReceipt);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeSplitError {
    SourceMismatch,
    UnsupportedValue,
    UnsupportedUse,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
}

impl RuntimeSplitError {
    pub const fn is_inadmissible(self) -> bool {
        matches!(self, Self::UnsupportedValue | Self::UnsupportedUse)
    }
}

failed_display!(RuntimeSplitError, "invalid runtime live-range split");

pub(crate) const fn shifted_position(position: u32, definition_index: u32) -> Option<u32> {
    if position > definition_index {
        position.checked_add(1)
    } else {
        Some(position)
    }
}
