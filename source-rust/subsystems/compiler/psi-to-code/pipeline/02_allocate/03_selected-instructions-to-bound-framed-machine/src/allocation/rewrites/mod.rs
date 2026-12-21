// We coordinate allocation-recovery rewrites over the selected CFG and
// re-export the underlying rewrite primitives:
// - `rematerialization`: stages active-resident pressure rematerialization.
// - `fixed_occurrences`: materializes temporary registers around fixed-view
//   and tied operand groups.
// - `fixed_view`: stages precolored segment homes and fixed-view copies.
// - `settlement_gaps`: remaps boundary settlement indices across inserted
//   instructions.
// - `runtime_rematerialization`, `runtime_spill`, `runtime_split`: re-exported
//   from `allocation::recovery::runtime_spill_and_split`.

#[path = "rematerialization/rematerialization.rs"]
pub(crate) mod rematerialization;

pub(crate) use selected_instruction_analyses::rewriting::*;
pub(crate) use selected_instruction_analyses::sealed;

pub(super) use crate::allocation::fixed_view_copy_recovery as allocation_recovery;
pub(crate) mod fixed_occurrences;
pub(crate) mod fixed_view;
pub(super) use crate::allocation::runtime_spill_and_split::runtime_rematerialization;
pub(super) use crate::allocation::runtime_spill_and_split::runtime_spill;
pub(super) use crate::allocation::runtime_spill_and_split::runtime_split;
pub(crate) mod settlement_gaps;

pub(crate) use allocation_recovery::FixedViewCopyDestination;
pub use allocation_recovery::{
    FixedViewCopy, FixedViewCopyPlan, FixedViewCopyPolicy, MaterializedFixedViewCopies,
    PressureRematerializationError, PressureRematerializationPolicy,
    ValidatedPressureRematerialization, rematerialize_selected_active_resident,
};
pub(crate) use allocation_recovery::{
    FixedViewCopyError, FixedViewCopyReceipt, FunctionPressureRematerialization,
    PressureRematerializationAction, PressureRematerializationPlan,
    PressureRematerializationReceipt, PressureRematerializationRewrite,
    materialize_fixed_view_copies,
};
pub use fixed_occurrences::{
    FixedOccurrencesError, ValidatedFixedOccurrences, materialize_selected_fixed_occurrences,
};
pub use fixed_view::{
    OptimizedFixedPrecoloredSegmentHomeCustodyError, OptimizedFixedViewCopyCustodyError,
    probe_optimized_fixed_precolored_segment_homes, stage_optimized_fixed_precolored_segment_homes,
    stage_optimized_fixed_view_copies,
};
pub(crate) use fixed_view::{
    StagedOptimizedFixedPrecoloredSegmentHomes, StagedOptimizedFixedViewCopies,
    StagedOptimizedFixedViewCopyCustodyReceipt,
};
pub use runtime_rematerialization::{
    RuntimeRematerializationError, ValidatedRuntimeRematerialization,
    rematerialize_selected_runtime_value,
};
pub(crate) use runtime_spill::BlockDominance;
#[cfg(test)]
pub use runtime_spill::spill_selected_runtime_value;
pub use runtime_spill::{
    RuntimeSpillError, RuntimeSpillSpanPolicy, ValidatedRuntimeSpill,
    spill_selected_runtime_value_with_crossing_status,
};
pub use runtime_split::{RuntimeSplitError, ValidatedRuntimeSplit, split_selected_runtime_value};

pub(crate) use rematerialization::complete_optimized_active_resident_rematerialization;

pub(crate) use rematerialization::{
    ActiveResidentRematerializationStage, OptimizedActiveResidentRematerializationError,
    StagedOptimizedActiveResidentRematerialization,
    StagedOptimizedActiveResidentRematerializationCustodyReceipt,
    StagedOptimizedActiveResidentRematerializationPressure,
    stage_optimized_active_resident_rematerialization_pressure,
};
