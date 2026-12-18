#![forbid(unsafe_code)]

/*
We assign physical register homes and execute admitted register-pressure
recovery over the selected instruction program. `stage_register_allocation`
in `../../allocate_registers.rs` consumes the `SelectedBody` from
selected instruction optimization. It carries the current program, its
validated analyses and its `SelectedOptimizationRecord`. The entry point
runs the allocation procedure the selected allocation-recovery catalog entry
names (or plain assignment), falls back to runtime spilling under remaining
pressure, and publishes one `AllocationResult` carrying the
current allocated program and its checked facts. The manifest records the
preceding optimization phase for validation.
*/

/*
Register allocation must satisfy target register views, storage/write-unit
aliasing, fixed-operand pins, tied operands, directional early clobbers, and
ABI call reservations without inventing unchecked moves or silently altering
recovery policy. We separate transition-free home assignment (`home_assignment/home_assignment.rs`)
from explicit CFG recovery rewrites (`rewrites/mod.rs`, `recovery/fixed_view_copy_recovery/fixed_view_copy_recovery.rs`,
`recovery/pressure_rematerialization_recovery/pressure_rematerialization_recovery.rs`, `recovery/runtime_spill_and_split/runtime_spill_and_split.rs`) and seal
`ValidatedSelectedAnalysis` so every post-rewrite graph is re-analyzed through
fresh liveness, live-range, and legality checks before its homes are accepted.
*/

/*
- Native stage 06 (`selected-instructions-to-selected-instructions`) supplies `SelectedBody`.
- Post-allocation machine lowering (`crate::post_allocation`) consumes `RetainedAllocation` directly and publishes `machine_body::MachineBody` for native stage 09; replay evidence stays with the driver.
- Module map:
  - `../../allocate_registers.rs`: the stage entrance: select the recovery catalog entry, take the legality analysis, run the procedure the entry names, admit the result.
  - `assignment/mod.rs`: baseline homes, the three allocation procedures, runtime-spill recovery, and post-allocation manifest staging.
  - `home_assignment/home_assignment.rs`: transition-free constraint solver and interference/early-clobber preparation (no home replay).
  - `rewrites/mod.rs`: fixed-occurrence materialization, fixed-view segment-home staging, settlement-gap alignment, and active-resident rematerialization staging.
  - `recovery/fixed_view_copy_recovery/fixed_view_copy_recovery.rs`: fixed-view copy materialization (no CFG replay).
  - `recovery/pressure_rematerialization_recovery/pressure_rematerialization_recovery.rs`: active-resident immediate rematerialization under register pressure.
  - `recovery/runtime_spill_and_split/runtime_spill_and_split.rs`: runtime value spilling, live-range splitting, and runtime rematerialization.
  - `reanalysis/reanalysis.rs`: liveness, live-range, and legality reanalysis over fixed-view copy graphs.
  - `output/output.rs`: `StagedAllocation`, `AllocationOutput` projection and `RetainedAllocation` retention.
  - `publication_validation/mod.rs`: explicit replay of the retained recovery decision and manifest history.
  - `preservation/preservation.rs`: allocation-visible callee-saved register modification discovery and replay.
*/

use selected_instruction_analyses as analyses;
pub(crate) use selected_instruction_analyses::*;

#[macro_use]
mod assignment;
#[path = "recovery/fixed_view_copy_recovery/fixed_view_copy_recovery.rs"]
mod fixed_view_copy_recovery;
#[path = "home_assignment/home_assignment.rs"]
mod home_assignment;
mod scalar;
#[cfg(feature = "allocation-research")]
pub(crate) use home_assignment::compute::research;
pub use scalar::{ScalarHome, assign_scalar_homes, assign_scalar_homes_for_class};
pub mod invariants;
#[cfg(test)]
pub use invariants::verify_function_register_homes;
pub use invariants::{
    PostAllocationInvariantError, verify_frame_layout_disjointness,
    verify_post_allocation_invariants, verify_spill_reload_not_clobbered,
};
#[path = "output/output.rs"]
mod output;
#[path = "preservation/preservation.rs"]
mod preservation;
mod publication_validation;
pub use publication_validation::AllocationPublicationValidationError;
#[path = "recovery/pressure_rematerialization_recovery/pressure_rematerialization_recovery.rs"]
mod pressure_rematerialization_recovery;
#[path = "reanalysis/reanalysis.rs"]
mod reanalysis;
mod rewrites;
#[path = "recovery/runtime_spill_and_split/runtime_spill_and_split.rs"]
mod runtime_spill_and_split;
mod selected_input;

pub use reanalysis::{
    OptimizedSelectedReanalysisError, StagedOptimizedSelectedReanalysis,
    StagedOptimizedSelectedReanalysisCustodyReceipt, stage_optimized_selected_reanalysis,
};
pub(crate) use rewrites::*;
pub use rewrites::{
    FixedOccurrencesError, FixedViewCopy, FixedViewCopyPlan, FixedViewCopyPolicy,
    MaterializedFixedViewCopies, OptimizedFixedPrecoloredSegmentHomeCustodyError,
    OptimizedFixedViewCopyCustodyError, PressureRematerializationError,
    PressureRematerializationPolicy, RuntimeRematerializationError, RuntimeSpillError,
    RuntimeSpillSpanPolicy, RuntimeSplitError, ValidatedFixedOccurrences,
    ValidatedPressureRematerialization, ValidatedRuntimeRematerialization, ValidatedRuntimeSpill,
    ValidatedRuntimeSplit, materialize_selected_fixed_occurrences,
    probe_optimized_fixed_precolored_segment_homes, rematerialize_selected_active_resident,
    rematerialize_selected_runtime_value, spill_selected_runtime_value,
    spill_selected_runtime_value_with_crossing_status, split_selected_runtime_value,
    stage_optimized_fixed_precolored_segment_homes, stage_optimized_fixed_view_copies,
};
pub use selected_input::ValidatedSelectedAnalysis;

pub(crate) use assignment::recovery::{
    assign_with_runtime_recovery, fixed_view_allocation, pressure_rematerialization_allocation,
    recover_without_candidate_views,
};

pub(crate) use assignment::baseline::{
    OptimizedPostCopyRegisterHomeCustodyError, OptimizedRegisterHomeCustodyError,
    StagedOptimizedPostCopyRegisterHomeCustodyReceipt, StagedOptimizedRegisterHomeCustodyReceipt,
    StagedOptimizedRegisterHomes, StagedOptimizedRegisterHomesAfterFixedViewCopies,
};
pub use assignment::home_assignment::{
    AssignedRegisterHomes, FunctionRegisterHomes, RegisterHomePlan, VirtualRegisterHome,
};
pub(crate) use assignment::home_assignment::{
    RegisterHomeError, RegisterHomeReceipt, assign_register_homes,
};
pub use assignment::post_allocation_manifest::{
    PostAllocationSelectedTransformation, ValidatedPostAllocationOptimizationManifest,
};

pub(crate) use assignment::runtime_spill::RuntimeSpillAllocationError;

pub(crate) use rewrites::{
    ActiveResidentRematerializationStage, OptimizedActiveResidentRematerializationError,
    StagedOptimizedActiveResidentRematerialization,
    StagedOptimizedActiveResidentRematerializationCustodyReceipt,
    StagedOptimizedActiveResidentRematerializationPressure,
    stage_optimized_active_resident_rematerialization_pressure,
};

pub(crate) use output::AllocationAdmissionError;
pub use output::{AllocationOutput, AllocationResult, RetainedAllocation};

pub use preservation::{
    AllocatedCalleeSavedRequirementError, AllocatedCalleeSavedRequirementPolicy,
    ValidatedAllocatedCalleeSavedRequirements, stage_allocated_callee_saved_requirements,
};

pub use selected_instruction_analyses::{ValidatedAllocationLegality, ValidatedLiveRanges};
