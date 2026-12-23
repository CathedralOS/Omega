// Support submodule for `assignment`: dispatches the three catalog-selected
// allocation procedures (direct assignment, fixed-view copies, and pressure
// rematerialization), each falling back to `runtime_spill` when register pressure remains.
use crate::RegisterAllocationError;
use crate::allocation::FixedViewCopyPolicy;
use crate::allocation::home_assignment::compute::{
    PlacementInputs, PlacementScratch, compute_function_with_avoided_views_and_scratch,
};
use crate::allocation::output::StagedAllocation;
use crate::allocation::stage_optimized_active_resident_rematerialization_pressure;
use crate::allocation::{
    PressureRematerializationPolicy, StagedOptimizedSelectedReanalysis,
    probe_optimized_fixed_precolored_segment_homes, stage_optimized_fixed_precolored_segment_homes,
    stage_optimized_fixed_view_copies, stage_optimized_selected_reanalysis,
};
use crate::register_mask::RegisterMask;
use register_homes::{RecoveryClassificationPolicy, SpillChoicePolicy};
use selected_instruction_analyses::{
    AnalyzedFunction, StagedOptimizedAllocationLegality, StagedOptimizedLiveRanges,
    ValidatedAllocatorAvailability,
};

pub(crate) fn recover_without_candidate_views(
    ranges: StagedOptimizedLiveRanges,
    availability: ValidatedAllocatorAvailability,
    cached_legality: Vec<Option<std::sync::Arc<register_homes::FunctionAllocationLegality>>>,
    search: selected_instruction_analyses::RecoverySearch,
    retain_liveness: bool,
) -> Result<StagedAllocation, RegisterAllocationError> {
    Ok(StagedAllocation::RuntimeSpill(
        crate::allocation::assignment::runtime_spill::recover_before_legality(
            ranges,
            availability,
            cached_legality,
            search,
            retain_liveness,
        )
        .map_err(RegisterAllocationError::RuntimeSpill)?,
    ))
}

/// Whether plain placement leaves this function short of registers, which sends
/// the program to `recover_without_candidate_views`.
pub(crate) fn exceeds_registers(function: AnalyzedFunction<'_>) -> bool {
    compute_function_with_avoided_views_and_scratch(
        PlacementInputs {
            function: 0,
            legality: function.legality,
            ranges: function.ranges,
            selected: Some(function.selected),
            physical: function.physical,
            avoid_mask: RegisterMask::EMPTY,
            avoid_views: &[],
        },
        None,
        &mut PlacementScratch::default(),
    )
    .is_err_and(|error| error.admits_runtime_recovery())
}

/// Assign homes directly; spill and split at run time when pressure
/// leaves values without a register.
pub(crate) fn assign_with_runtime_recovery(
    legality: StagedOptimizedAllocationLegality,
    search: selected_instruction_analyses::RecoverySearch,
    retain_liveness: bool,
) -> Result<StagedAllocation, RegisterAllocationError> {
    let mut home_reuse =
        crate::allocation::assignment::home_assignment::compute::FunctionHomeReuse::with_options(
            search.ipra,
            search.post_coloring_coalescing,
        );
    match crate::allocation::assignment::runtime_spill::assign_source_reusing(
        &legality,
        &mut home_reuse,
    ) {
        Ok(homes) => Ok(StagedAllocation::Homes(
            crate::allocation::assignment::baseline::stage_register_homes_with_assignment(
                legality, homes,
            )
            .map_err(RegisterAllocationError::Homes)?,
        )),
        Err(error) if error.admits_runtime_recovery() => Ok(StagedAllocation::RuntimeSpill(
            crate::allocation::assignment::runtime_spill::recover_with_reuse(
                legality,
                home_reuse,
                search,
                retain_liveness,
            )
            .map_err(RegisterAllocationError::RuntimeSpill)?,
        )),
        Err(error) => Err(RegisterAllocationError::Homes(
            crate::allocation::OptimizedRegisterHomeCustodyError::Assignment(error),
        )),
    }
}

fn fixed_view_reanalysis(
    legality: StagedOptimizedAllocationLegality,
    policy: FixedViewCopyPolicy,
) -> Result<StagedOptimizedSelectedReanalysis, RegisterAllocationError> {
    let budget = legality.budget_per_pass();
    let segments = stage_optimized_fixed_precolored_segment_homes(legality, budget)
        .map_err(RegisterAllocationError::FixedSegments)?;
    let copies = stage_optimized_fixed_view_copies(segments, policy, budget)
        .map_err(RegisterAllocationError::FixedViewCopies)?;
    stage_optimized_selected_reanalysis(copies).map_err(RegisterAllocationError::Reanalysis)
}

/// Split fixed-register conflicts with explicit copies under `policy`,
/// then assign homes.
pub(crate) fn fixed_view_allocation(
    legality: StagedOptimizedAllocationLegality,
    policy: FixedViewCopyPolicy,
    retain_liveness: bool,
) -> Result<StagedAllocation, RegisterAllocationError> {
    // Probe segment capacity before committing to shared-entry fixed-view copies;
    // when the probe declines on capacity, hand directly to runtime spill recovery.
    if policy == FixedViewCopyPolicy::SharedEntryAfterCompareBeforeBranchV1 {
        let budget = legality.budget_per_pass();
        if probe_optimized_fixed_precolored_segment_homes(&legality, budget)
            .err()
            .and_then(|error| error.capacity_decline())
            .is_some()
        {
            return Ok(StagedAllocation::RuntimeSpill(
                crate::allocation::assignment::runtime_spill::recover_after_declined_fixed_view_probe(
                    legality,
                    retain_liveness,
                )
                .map_err(RegisterAllocationError::RuntimeSpill)?,
            ));
        }
    }
    let reanalysis = fixed_view_reanalysis(legality, policy)?;
    match crate::allocation::assignment::baseline::assign_optimized_register_homes_after_fixed_view_copies(
        &reanalysis,
    ) {
        Ok(homes) => Ok(StagedAllocation::FixedViewHomes(
            crate::allocation::assignment::baseline::stage_register_homes_after_fixed_view_copies_with_assignment(
                reanalysis,
                homes,
            )
            .map_err(RegisterAllocationError::FixedViewHomes)?,
        )),
        Err(error) if error.admits_runtime_recovery() => Ok(StagedAllocation::RuntimeSpill(
            crate::allocation::assignment::runtime_spill::recover_after_fixed_view_copies(
                reanalysis,
                retain_liveness,
            )
            .map_err(RegisterAllocationError::RuntimeSpill)?,
        )),
        Err(error) => Err(RegisterAllocationError::FixedViewHomes(
            crate::allocation::OptimizedPostCopyRegisterHomeCustodyError::Assignment(error),
        )),
    }
}

/// Rematerialize a chosen active-resident immediate before its uses under
/// the given policies, then assign homes. A program with nothing the rule
/// applies to is assigned as if no recovery rule were selected, and the
/// rule stays recorded as the one that ran.
pub(crate) fn pressure_rematerialization_allocation(
    legality: StagedOptimizedAllocationLegality,
    search: selected_instruction_analyses::RecoverySearch,
    choice: SpillChoicePolicy,
    classification: RecoveryClassificationPolicy,
    rematerialization: PressureRematerializationPolicy,
    retain_liveness: bool,
) -> Result<StagedAllocation, RegisterAllocationError> {
    let budget = legality.budget_per_pass();
    let pressure = stage_optimized_active_resident_rematerialization_pressure(
        legality,
        choice,
        classification,
        rematerialization,
        budget,
    )
    .map_err(RegisterAllocationError::Rematerialization)?;
    let pressure = match pressure {
        crate::allocation::ActiveResidentRematerializationStage::Applied(pressure) => pressure,
        crate::allocation::ActiveResidentRematerializationStage::NothingToApply(legality) => {
            // The rule's legality sees only the two views it reasons about.
            // Plain assignment uses every allocatable view, as it would
            // with no recovery rule selected.
            return match legality
                .for_availability_for_recovery(
                    selected_instruction_analyses::AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews,
                )
                .map_err(RegisterAllocationError::Legality)?
            {
                selected_instruction_analyses::PreparedAllocationLegality::Ready(legality) => {
                    assign_with_runtime_recovery(legality, search, retain_liveness)
                }
                selected_instruction_analyses::PreparedAllocationLegality::NoCandidateViews {
                    ranges,
                    availability,
                    cached_legality,
                } => recover_without_candidate_views(
                    ranges,
                    availability,
                    cached_legality,
                    search,
                    retain_liveness,
                ),
            };
        }
    };
    let environment = pressure.source().register_environment();
    let mut reuse =
        crate::allocation::assignment::home_assignment::compute::FunctionHomeReuse::with_options(
            search.ipra,
            search.post_coloring_coalescing,
        );
    match crate::allocation::assignment::home_assignment::assign_register_homes_reusing(
        pressure.legality(), pressure.ranges(), environment, Some(&mut reuse),
    ) {
        Ok(homes) => Ok(StagedAllocation::Rematerialized(
            crate::allocation::rewrites::complete_optimized_active_resident_rematerialization(
                pressure, homes,
            )
            .map_err(RegisterAllocationError::Rematerialization)?,
        )),
        Err(error) if error.admits_runtime_recovery() => Ok(StagedAllocation::RuntimeSpill(
            crate::allocation::assignment::runtime_spill::recover_after_active_resident_rematerialization(
                pressure,
                reuse,
                search,
                retain_liveness,
            )
            .map_err(RegisterAllocationError::RuntimeSpill)?,
        )),
        Err(error) => Err(RegisterAllocationError::Rematerialization(
            crate::allocation::OptimizedActiveResidentRematerializationError::Homes(error),
        )),
    }
}
