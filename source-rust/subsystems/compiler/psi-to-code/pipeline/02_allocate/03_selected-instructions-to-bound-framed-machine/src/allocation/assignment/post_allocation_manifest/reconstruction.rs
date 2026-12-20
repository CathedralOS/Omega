// Support submodule for `post_allocation_manifest`: validates cross-stage root
// alignment, rejects unresolved fixed-view transitions, and computes manifest statistics.
use crate::register_mask::RegisterMask;
use selected_instructions::{SelectedInstructionPlanHandle, StagedOptimizedCustodyCore};

use crate::allocation::AssignedRegisterHomes;
use selected_instruction_analyses::{ValidatedAllocationLegality, ValidatedLiveRanges};

use super::{
    PostAllocationManifestStage, PostAllocationOptimizationManifest,
    PostAllocationOptimizationManifestError, PostAllocationSelectedTransformation,
    PostAllocationSpillStatus, PostAllocationStatistics, PostAllocationUnavailableData,
};

pub(crate) fn expected_record(
    upstream: StagedOptimizedCustodyCore,
    selected_lowering_output: Option<SelectedInstructionPlanHandle>,
    pre_allocation_output: Option<SelectedInstructionPlanHandle>,
    selected_transformations: &[PostAllocationSelectedTransformation],
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    homes: &AssignedRegisterHomes,
) -> Result<PostAllocationOptimizationManifest, PostAllocationOptimizationManifestError> {
    if legality.plan().selected != ranges.plan().selected
        || homes.plan().selected != ranges.plan().selected
        || homes.receipt().register_environment() != legality.receipt().register_environment()
        || homes.receipt().allocator_availability() != legality.receipt().allocator_availability()
        || homes.plan().functions.len() != ranges.plan().functions.len()
        || homes.plan().functions.len() != legality.plan().functions.len()
    {
        return Err(PostAllocationOptimizationManifestError::RootMismatch);
    }
    let transition_count = legality
        .plan()
        .virtual_registers()
        .map(|register| register.entry_transitions.len())
        .sum::<usize>();
    if transition_count != 0 {
        return Err(PostAllocationOptimizationManifestError::UnresolvedFixedViewTransitions);
    }
    // Count inline views directly and deduplicate only overflow IDs.
    let mut views_mask = RegisterMask::EMPTY;
    let mut high_views: Vec<register_model::RegisterViewId> = Vec::new();
    for function in &homes.plan().functions {
        for assignment in &function.assignments {
            let bit = usize::from(assignment.view.0);
            if bit < RegisterMask::CAPACITY {
                views_mask.set(bit);
            } else {
                high_views.push(assignment.view);
            }
        }
    }
    if high_views.len() > 1 {
        if !high_views.is_sorted() {
            high_views.sort_unstable();
        }
        high_views.dedup();
    }
    let distinct_views = views_mask.count_ones() as usize + high_views.len();
    let interference_count = ranges
        .plan()
        .functions
        .iter()
        .map(|function| function.interference.len())
        .sum::<usize>();
    let statistics = PostAllocationStatistics {
        functions: count(homes.plan().functions.len())?,
        assignments: count(homes.receipt().assignment_count())?,
        distinct_physical_views: count(distinct_views)?,
        virtual_interferences: count(interference_count)?,
        fixed_view_transitions: 0,
    };
    Ok(PostAllocationOptimizationManifest {
        stage: PostAllocationManifestStage::RegisterHomes,
        optimization_unit: upstream.optimization_unit,
        selection: upstream.selection,
        budget_per_pass: upstream.budget_per_pass,
        target: ranges.plan().target,
        selected: SelectedInstructionPlanHandle::of(&ranges.plan().selected),
        selected_lowering_output,
        pre_allocation_output,
        selected_transformations: selected_transformations.to_vec(),
        register_environment: legality.receipt().register_environment(),
        allocator_availability: legality.receipt().allocator_availability(),
        homes: register_homes::RegisterHomePlanHandle::of(&homes.shared_plan()),
        spills: if selected_transformations.iter().any(|transformation| {
            matches!(
                transformation,
                PostAllocationSelectedTransformation::RuntimeSpill
            )
        }) {
            PostAllocationSpillStatus::RealizedInSelectedProgram
        } else {
            PostAllocationSpillStatus::NotRequiredForValidatedHomePlan
        },
        frame: PostAllocationUnavailableData::Unavailable,
        emission: PostAllocationUnavailableData::Unavailable,
        publication: PostAllocationUnavailableData::Unavailable,
        statistics,
    })
}

fn count(value: usize) -> Result<u64, PostAllocationOptimizationManifestError> {
    u64::try_from(value).map_err(|_| PostAllocationOptimizationManifestError::StatisticsOverflow)
}
