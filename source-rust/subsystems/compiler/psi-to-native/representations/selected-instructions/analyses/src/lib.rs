//! Shared pre-allocation dataflow, live-range, machine-effect, and allocation
//! legality analyses over `SelectedInstructionPlan`.
//!
//! Stages 06 (`06_selected-instructions-to-selected-instructions`) and 07
//! (`07_selected-instructions-to-register-homes`) both consume these analyses
//! over the shared selected representation without linking each other.
//! `handoff` moves admitted analysis records across `SelectedBody`, while
//! `recovery_reanalysis` reuses unchanged per-function rows across rewrites and
//! iterative spill/split recovery.
#![forbid(unsafe_code)]

#[macro_use]
mod macros;

mod allocation_recovery_catalog;
mod handoff;
mod optimization_input;
mod recovery_reanalysis;
mod selected_input;

pub mod allocation_legality;
pub mod allocator_availability;
pub mod fixed_precolored_intervals;
mod fixed_precolored_segment_homes;
pub mod fixed_precolored_split_requirements;
mod legality;
pub mod live_ranges;
pub mod liveness;
pub mod machine_effects;
pub mod recovery_classification;
pub mod register_writes;
pub mod rewriting;
pub mod spill_choice;
mod tied_registers;
pub mod work_accounting;

pub mod codec_bytes {
    pub use ::wire::codec_bytes::push_encoded;
    pub use ::wire::codec_bytes::{decode_header, encode_header};
}
pub use ::wire::cursor;

pub use allocation_legality::{
    AllocationLegalityError, AllocationLegalityValidationReceipt, ValidatedAllocationLegality,
    analyze_allocation_legality,
};
pub use allocation_recovery_catalog::{
    ALLOCATION_RECOVERY_RULE_CATALOG, AllocationRecoveryRule, AllocationRecoveryRuleCatalogEntry,
    AllocationRecoveryRuleCatalogError, AllocationRecoveryRuleCatalogPayload,
    selected_allocation_recovery_entry,
};
pub use allocator_availability::{
    AllocatorAvailabilityError, ValidatedAllocatorAvailability, materialize_allocator_availability,
};
pub use fixed_precolored_intervals::{
    FixedPrecoloredIntervalError, ValidatedFixedPrecoloredIntervals,
    analyze_fixed_precolored_intervals,
};
pub use fixed_precolored_segment_homes::{
    FixedPrecoloredSegmentHomeError, ValidatedFixedPrecoloredSegmentHomes,
    assign_fixed_precolored_segment_homes,
};
pub use fixed_precolored_split_requirements::{
    FixedPrecoloredSplitRequirementError, ValidatedFixedPrecoloredSplitRequirements,
    analyze_fixed_precolored_split_requirements,
};
pub use handoff::{prepare_allocation_legality, publish_legality, publish_live_ranges};
pub use legality::{
    AllocatorAvailabilityRequirement, OptimizedAllocationLegalityCustodyError,
    StagedOptimizedAllocationLegality, StagedOptimizedAllocationLegalityCustodyReceipt,
    admit_optimized_allocation_legality, stage_optimized_allocation_legality,
};
pub use live_ranges::{
    LiveRangeError, LiveRangeValidationReceipt, OptimizedLiveRangeCustodyError,
    StagedOptimizedLiveRangeCustodyReceipt, StagedOptimizedLiveRanges, ValidatedLiveRanges,
    admit_optimized_live_ranges, analyze_live_ranges, stage_optimized_live_ranges,
};
pub use liveness::{
    LivenessError, LivenessValidationReceipt, OptimizedLivenessCustodyError,
    StagedOptimizedLiveness, StagedOptimizedLivenessCustodyReceipt, ValidatedLiveness,
    admit_optimized_liveness, analyze_liveness, stage_optimized_liveness,
};
pub use machine_effects::{
    MachineEffectError, MachineEffectStageError, ValidatedPreAllocationMachineEffects,
    analyze_machine_effects, analyze_pre_allocation_machine_effects,
    prepared_machine_effect_catalog,
};
pub use optimization_input::SelectedOptimizationInput;
pub use recovery_classification::{
    RecoveryClassificationError, ValidatedRecoveryClassifications, classify_pressure_recovery,
};
pub use recovery_reanalysis::{
    RecoveryReanalysisError, UnsealedRecoveryFacts, reanalyze_rewritten_functions,
};
pub use selected_analysis_facts::SelectedOptimizationRecord;
pub use selected_input::{
    OwnedSelectedProgram, SelectedProgramRef, SelectedProgramView, ValidatedSelectedAnalysis,
    validated_selected_support,
};
pub use spill_choice::{SpillChoiceError, ValidatedSpillChoices, choose_spill_victims};
pub use work_accounting::WorkDefect;

work_defect_conversion!(
    FixedPrecoloredIntervalError,
    FixedPrecoloredSegmentHomeError,
    FixedPrecoloredSplitRequirementError,
    RecoveryClassificationError,
    SpillChoiceError,
);

#[cfg(test)]
mod tests;
