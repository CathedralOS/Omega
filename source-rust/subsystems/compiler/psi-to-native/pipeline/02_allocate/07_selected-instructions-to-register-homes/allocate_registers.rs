/*
`stage_register_allocation` finds the catalog entry named by the build's
allocation-recovery selection. It gets legality under the allocator availability
that entry requires, or all allocatable environment views without a recovery
selection. The preceding analysis is reused only when its availability matches;
otherwise allocation derives legality from the unchanged live ranges. It then
runs the procedure the entry's rule names (plain assignment when nothing is
selected), each falling back to runtime spilling under remaining register
pressure, and admits the result.

The allocation manifest carries the program's `SelectedOptimizationRecord`
as evidence of the preceding rewrites. Allocation uses the resulting
instructions, analyses, constraints, recovery selection and work budgets.
See wiki/spec/build/optimizations.md#phase-and-product-boundaries.
*/

#![forbid(unsafe_code)]

#[macro_use]
extern crate selected_instruction_analyses;

#[path = "src/allocation/mod.rs"]
mod allocation;
#[path = "src/post_allocation/mod.rs"]
mod post_allocation;

pub use allocation::{AllocationResult, RetainedAllocation};
pub use post_allocation::{
    OptimizedPostAllocationMachinePipelineError, RetainedPostAllocationMachine,
};

use crate::allocation::{
    OptimizedFixedPrecoloredSegmentHomeCustodyError, OptimizedFixedViewCopyCustodyError,
    OptimizedRegisterHomeCustodyError, OptimizedSelectedReanalysisError,
};
use allocation::AllocationAdmissionError;
use allocation::{
    assign_with_runtime_recovery, fixed_view_allocation, pressure_rematerialization_allocation,
    recover_without_candidate_views,
};
use optimization_core::OptimizationExecutionPhase;
use selected_instruction_analyses::{
    AllocationRecoveryRule, AllocationRecoveryRuleCatalogError,
    OptimizedAllocationLegalityCustodyError, PreparedAllocationLegality,
    prepare_allocation_legality_for_recovery, selected_allocation_recovery_entry,
};

/// Allocation consumes the completed rewrite, including an identity rewrite.
///
/// ```compile_fail,E0308
/// fn bypass(bare: selected_body::SelectedFactsParts) {
///     let _ = selected_instructions_to_register_homes::stage_register_allocation(bare);
/// }
/// ```
pub fn stage_register_allocation(
    input: selected_body::SelectedBody,
) -> Result<AllocationResult, RegisterAllocationError> {
    let (body, facts) = input.into_parts();
    let recovery = selected_allocation_recovery_entry(
        &facts
            .parts()
            .selections
            .project_phase(OptimizationExecutionPhase::AllocationRecovery),
    )
    .map_err(RegisterAllocationError::RecoveryCatalog)?;
    let prepared = prepare_allocation_legality_for_recovery(
        facts,
        recovery.map(|entry| entry.payload().availability()),
    )
    .map_err(RegisterAllocationError::Legality)?;
    let staged = match prepared {
        PreparedAllocationLegality::Ready(legality) => {
            match recovery.map(|entry| entry.payload().rule()) {
                None => assign_with_runtime_recovery(legality)?,
                Some(AllocationRecoveryRule::FixedViewCopies(policy)) => {
                    fixed_view_allocation(legality, policy)?
                }
                Some(AllocationRecoveryRule::PressureRematerialization {
                    choice,
                    classification,
                    rematerialization,
                }) => pressure_rematerialization_allocation(
                    legality,
                    choice,
                    classification,
                    rematerialization,
                )?,
            }
        }
        PreparedAllocationLegality::NoCandidateViews {
            ranges,
            availability,
        } => recover_without_candidate_views(ranges, availability)?,
    };
    let retained =
        RetainedAllocation::admit(staged, recovery.map(|entry| entry.optimization()), body)
            .map_err(RegisterAllocationError::Admission)?;
    retained
        .publish()
        .map_err(RegisterAllocationError::PostAllocationMachine)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegisterAllocationError {
    RecoveryCatalog(AllocationRecoveryRuleCatalogError),
    FixedSegments(OptimizedFixedPrecoloredSegmentHomeCustodyError),
    FixedViewCopies(OptimizedFixedViewCopyCustodyError),
    FixedViewHomes(crate::allocation::OptimizedPostCopyRegisterHomeCustodyError),
    Reanalysis(OptimizedSelectedReanalysisError),
    Rematerialization(crate::allocation::OptimizedActiveResidentRematerializationError),
    RuntimeSpill(crate::allocation::RuntimeSpillAllocationError),
    Legality(OptimizedAllocationLegalityCustodyError),
    Homes(OptimizedRegisterHomeCustodyError),
    Admission(AllocationAdmissionError),
    PostAllocationMachine(OptimizedPostAllocationMachinePipelineError),
}

impl RegisterAllocationError {
    /// The selected optimization that this target has no implementation of, when that is
    /// why staging failed.
    pub fn unimplemented_optimization(&self) -> Option<optimization_core::Optimization> {
        match self {
            Self::PostAllocationMachine(error) => error.unimplemented_optimization(),
            _ => None,
        }
    }
}

failed_display!(RegisterAllocationError, "register allocation failed");
