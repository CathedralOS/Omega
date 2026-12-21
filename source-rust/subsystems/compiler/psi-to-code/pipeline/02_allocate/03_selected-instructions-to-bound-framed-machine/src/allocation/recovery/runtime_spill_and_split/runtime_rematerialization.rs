// Runtime-value rematerialization for cheap, recomputable virtual registers.
//
// Instead of allocating a stack spill slot, `admission` checks whether a victim
// virtual register's definition can be safely re-emitted before each use: pure
// integer/float/packed-zero constants, local or incoming `FrameAddress`, single-LEA offsets,
// `ByteLiteral` image addresses, incoming frame loads, or 1-input packed loads
// off a provably read-only `SharedBorrow` base, or broadcasts of stable scalar
// registers. `rewrite` then inserts fresh
// definitions immediately before each use (deduplicating identical fixed-view
// uses within one instruction and sharing one unpinned copy across terminator
// operands and outgoing successor edges) and seals the result with a
// `RuntimeRematerializationReceipt`.

// Scope boundary: we refuse any value whose memory stability cannot be proved,
// whose uses are not dominated by its definition, or whose re-emission would
// clobber live physical units (such as x86-64 condition flags for over-aligned
// `FrameAddress`). Values refused here fall through to `runtime_spill`.

pub(crate) mod admission;
pub(crate) mod constants;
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

/// Both selected forms encode as a single flag-preserving LEA. Larger
/// unsigned displacements need a sequence of instructions on x86-64.
pub(crate) fn single_lea_offset(
    architecture: target::Architecture,
    kind: selected_instructions::SelectedInstructionKind,
) -> bool {
    use selected_instructions::SelectedInstructionKind;
    architecture == target::Architecture::X86_64
        && (matches!(kind, SelectedInstructionKind::AddressOffset { byte_offset } if i32::try_from(byte_offset).is_ok())
            || matches!(
                kind,
                SelectedInstructionKind::WrappingAddI64Immediate { .. }
            ))
}
