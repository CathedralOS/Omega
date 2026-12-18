// We split a scalar virtual register's live range around fixed-register pins
// by inserting a register-to-register copy (`CopyI64` or `CopyFloat64`) into a
// fresh unconstrained register and sealing the transformed plan with a
// `ValidatedRuntimeSplit` receipt. Two directions are supported:
// - Post-definition (`split_selected_runtime_value`, via `admission` +
//   `rewrite`): copies immediately after a fixed-view Def and rebinds every
//   dominated use so the fixed register is freed right away.
// - Pre-use (`ValidatedRuntimeSplit::before_fixed_use`, in `before_use`):
//   inserts a copy immediately before one fixed-view Use so the long-lived
//   original register stays unconstrained.
// Both paths shift `boundary_settlements` indices past the inserted copy.

// We intentionally refuse address integers, tied or early-clobber operands,
// structural edge transports, and non-dominated uses; callers treat
// `is_inadmissible()` as a clean shape refusal and fall back to spilling.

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
    SourceMismatch,     // Plan target/schedule or function index disagreed with caller.
    UnsupportedValue,   // Victim type, origin, or defining operand is outside split scope.
    UnsupportedUse,     // A use is tied, early-clobber, structural, or not dominated.
    ConstraintMismatch, // Target environment lacks a matching unconstrained copy row.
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
