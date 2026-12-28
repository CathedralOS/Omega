// This crate is the shared pre-allocation analysis layer over
// `SelectedInstructionPlan`. Both stage 06 (selected-to-selected optimization)
// and stage 07 (selected-to-bound-framed-machine lowering) depend on these
// analyses without linking each other. Each analysis wraps its output in a
// `Validated*` carrier (and optional receipt) produced from validated inputs,
// organized into five internal domains: `inputs` (program views, handoff across
// `SelectedBody`, work accounting), `dataflow` (liveness, live ranges, machine
// effects, register writes, tied registers), `admission` (allocator
// availability and allocation legality), `precolored` (fixed-register
// intervals, split requirements, and segment homes), and `recovery` (pressure
// classification, spill choice, rewriting, and incremental per-function
// reanalysis).
//
// Wire serialization helpers live in the separate `wire` crate and are
// intentionally kept out of this public surface (enforced by the `compile_fail`
// doc-tests below). This crate computes and validates pre-allocation facts and
// rewrite inputs; it does not emit target machine code or own downstream framed
// representations.

//! Shared pre-allocation dataflow, live-range, machine-effect, and allocation
//! legality analyses over `SelectedInstructionPlan`.
//!
//! Stages 06 (`02_selected-instructions-to-selected-instructions`) and 07
//! (`03_selected-instructions-to-bound-framed-machine`) both consume these analyses
//! over the shared selected representation without linking each other.
//! `handoff` moves admitted analysis records across `SelectedBody`, while
//! `recovery_reanalysis` reuses unchanged per-function rows across rewrites and
//! iterative spill/split recovery.
//!
//! Wire codec helpers live in `wire` and are not re-exported from this crate:
//!
//! ```compile_fail,E0432
//! use selected_instruction_analyses::codec_bytes;
//! ```
//!
//! ```compile_fail,E0432
//! use selected_instruction_analyses::cursor;
//! ```
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[macro_use]
mod macros;

pub mod access_footprint;
mod admission;
pub mod auto_vectorize;
pub mod block_hotness;
mod dataflow;
pub mod feature_availability;
pub mod function_machine_context;
mod inputs;
pub mod loop_optimization;
mod precolored;
mod recovery;
pub mod simd_cost;

pub use access_footprint::{
    AccessFootprint, AccessKind, AffineByteOffset, LoopAccessFootprints, StorageRootId,
    StorageVersionId, UnresolvedMemoryAccess, analyze_loop_access_footprints,
    footprints_disjoint_across_iterations, footprints_disjoint_same_iteration,
};
pub use admission::{allocation_legality, allocator_availability};
pub use block_hotness::{
    BlockHotness, BlockHotnessTier, STATIC_WEIGHT_COLD, STATIC_WEIGHT_HOT, STATIC_WEIGHT_WARM,
};
pub use dataflow::{live_ranges, liveness, machine_effects, register_writes};
pub use feature_availability::{
    AvailableFeatures, FeatureAvailability, analyze_feature_availability,
    analyze_feature_availability_with_entry, compute_x86_entry_avx_proven,
};
pub use function_machine_context::FunctionMachineContext;
pub use inputs::work_accounting;
pub use precolored::{fixed_precolored_intervals, fixed_precolored_split_requirements};
pub use recovery::{recovery_classification, rewriting, spill_choice};

pub(crate) use admission::legality;
pub(crate) use dataflow::tied_registers;
pub(crate) use inputs::{handoff, optimization_input, selected_input};
pub(crate) use precolored::fixed_precolored_segment_homes;
pub(crate) use recovery::{allocation_recovery_catalog, recovery_reanalysis};

pub use admission::allocation_legality::compute::AnalyzedFunction;
pub use allocation_legality::{
    AllocationLegalityAnchorCounts, AllocationLegalityError, AllocationLegalityValidationReceipt,
    ValidatedAllocationLegality, analyze_allocation_legality,
};
pub use allocation_recovery_catalog::{
    ALLOCATION_RECOVERY_RULE_CATALOG, AllocationRecoveryRule, AllocationRecoveryRuleCatalogEntry,
    AllocationRecoveryRuleCatalogError, AllocationRecoveryRuleCatalogPayload, RecoverySearch,
    selected_allocation_recovery,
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
pub use handoff::{
    prepare_allocation_legality_for_recovery, publish_legality, publish_live_ranges,
};
pub use legality::{
    AllocatorAvailabilityRequirement, OptimizedAllocationLegalityCustodyError,
    PreparedAllocationLegality, StagedOptimizedAllocationLegality,
    StagedOptimizedAllocationLegalityCustodyReceipt, admit_optimized_allocation_legality,
    materialize_availability_for_environment, stage_optimized_allocation_legality,
    stage_optimized_allocation_legality_for_recovery,
    stage_optimized_allocation_legality_for_recovery_with_availability,
};
pub use live_ranges::{
    CompactFlows, CompactLiveRangeStageError, LiveRangeAnchorCounts, LiveRangeError,
    LiveRangeValidationReceipt, OptimizedLiveRangeCustodyError,
    StagedOptimizedLiveRangeCustodyReceipt, StagedOptimizedLiveRanges, ValidatedLiveRanges,
    admit_optimized_live_ranges, analyze_live_ranges, stage_optimized_live_ranges,
    stage_optimized_live_ranges_compact,
};
pub use liveness::{
    LivenessError, LivenessValidationReceipt, OptimizedLivenessCustodyError,
    StagedOptimizedLiveness, StagedOptimizedLivenessCustodyReceipt, ValidatedLiveness,
    admit_optimized_liveness, analyze_liveness, stage_optimized_liveness,
};
pub use machine_effects::{
    MachineEffectDerivation, MachineEffectError, MachineEffectStageError, PreparedFunctionEffects,
    ValidatedPreAllocationMachineEffects, analyze_machine_effects,
    analyze_pre_allocation_machine_effects, derive_machine_effects,
    prepare_function_machine_effects, prepared_machine_effect_catalog,
    validate_machine_effect_catalog,
};
pub use optimization_input::SelectedOptimizationInput;
pub use recovery_classification::{
    RecoveryClassificationError, ValidatedRecoveryClassifications, classify_pressure_recovery,
};
pub use recovery_reanalysis::{
    NoCandidateViewsSite, PartialLegalityRecoveryFacts, ReanalysisScratch, RecoveryReanalysisError,
    RecoveryReanalysisInputs, RecoverySealTarget, UnsealedRecoveryFacts,
    analyze_single_function_legality, reanalyze_rewritten_functions,
    reanalyze_single_function_legality,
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
