// We audit an admitted `AllocationOutput` against its retained producer
// evidence (`AllocationEvidence`) and the build's `OptimizationSelections`.
// Specifically, we verify two things: (1) the recovery rule(s) that executed
// match the `AllocationRecovery` phase selection exactly, and (2) the
// post-allocation manifest preserves the incoming `SelectedOptimizationRecord`
// prefix and phase outputs, followed by only the recovery transformation(s)
// recorded by the evidence.

// Scope boundary: default compilation never runs these checks — `RetainedAllocation`
// simply retains the facts and hands off directly to post-allocation lowering.
// This module runs only when an explicit publication-validation replay is
// requested after allocation finishes.

use super::output::{AllocationEvidence, AllocationOutput};
use optimization_core::{Optimization, OptimizationSelections};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocationPublicationValidationError {
    SelectionMismatch,
    PublicationMismatch,
}

failed_display!(
    AllocationPublicationValidationError,
    "allocation publication validation failed"
);

pub(crate) fn validate(
    current: &AllocationOutput<'_>,
    recovery: &[Optimization],
) -> Result<(), AllocationPublicationValidationError> {
    validate_recovery_selection(current.selections(), recovery)?;
    validate_history(
        current.post_allocation_manifest().record(),
        current.history(),
        current.evidence(),
        current.selections(),
    )
}

/// The manifest must carry the program's Omega 04 record unchanged, then
/// exactly the recovery rewrites this allocation applied; the record's phase
/// outputs must agree with which Omega 04 phases the build selected.
fn validate_history(
    post: &register_homes::PostAllocationOptimizationManifest,
    history: &selected_instruction_analyses::SelectedOptimizationRecord,
    evidence: &AllocationEvidence,
    selections: &OptimizationSelections,
) -> Result<(), AllocationPublicationValidationError> {
    use crate::allocation::PostAllocationSelectedTransformation;
    use optimization_core::OptimizationExecutionPhase;

    let expected_transformations = match evidence {
        AllocationEvidence::RegisterHomes(_) => history.transformations.clone(),
        AllocationEvidence::FixedViewCopies(_) => {
            history.followed_by(&[PostAllocationSelectedTransformation::FixedViewCopy])
        }
        AllocationEvidence::ActiveResidentRematerialization(_) => {
            history.followed_by(&[PostAllocationSelectedTransformation::PressureRematerialization])
        }
        // Runtime spilling can append multiple recovery steps, so we verify
        // pointer or value identity against the published manifest and require
        // that the incoming optimization history remains an intact prefix.
        AllocationEvidence::RuntimeSpill(manifest)
            if std::ptr::eq(manifest.as_ref(), post) || **manifest == *post =>
        {
            if !post
                .selected_transformations
                .starts_with(&history.transformations)
            {
                return Err(AllocationPublicationValidationError::PublicationMismatch);
            }
            post.selected_transformations.clone()
        }
        AllocationEvidence::RuntimeSpill(_) => {
            return Err(AllocationPublicationValidationError::PublicationMismatch);
        }
    };
    let selected = |phase| !selections.for_phase(phase).is_empty();
    if post.selected_transformations != expected_transformations
        || post.selected_lowering_output != history.selected_lowering_output
        || post.pre_allocation_output != history.pre_allocation_output
        || history.selected_lowering_output.is_some()
            != selected(OptimizationExecutionPhase::SelectedLowering)
        || history.pre_allocation_output.is_some()
            != selected(OptimizationExecutionPhase::PreAllocation)
    {
        return Err(AllocationPublicationValidationError::PublicationMismatch);
    }
    Ok(())
}

/// The recovery rule that ran must be exactly the build's
/// allocation-recovery selection: none when nothing is selected.
fn validate_recovery_selection(
    selections: &OptimizationSelections,
    recovery: &[Optimization],
) -> Result<(), AllocationPublicationValidationError> {
    use optimization_core::OptimizationExecutionPhase;
    if selections
        .for_phase(OptimizationExecutionPhase::AllocationRecovery)
        .as_slice()
        != recovery
    {
        return Err(AllocationPublicationValidationError::SelectionMismatch);
    }
    Ok(())
}
#[cfg(test)]
mod tests;
