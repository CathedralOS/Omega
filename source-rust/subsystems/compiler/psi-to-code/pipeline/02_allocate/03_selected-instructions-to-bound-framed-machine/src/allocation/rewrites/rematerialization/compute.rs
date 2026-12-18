// Executes the two phases of staged active-resident pressure rematerialization:
// victim selection, classification, rewrite, and legality re-analysis, followed
// by post-allocation manifest projection once homes are assigned.

use crate::allocation::assignment::post_allocation_manifest::project_post_allocation_optimization_manifest;
use crate::allocation::{
    PressureRematerializationError, PressureRematerializationPolicy,
    rematerialize_selected_active_resident,
};
use optimization_core::OptimizationWorkBudget;
use register_homes::{
    PostAllocationSelectedTransformation, RecoveryClassificationPolicy, SpillChoicePolicy,
};
use selected_instruction_analyses::{
    analyze_allocation_legality, analyze_live_ranges, analyze_liveness, choose_spill_victims,
    classify_pressure_recovery,
};

use selected_instruction_analyses::{SpillChoiceError, StagedOptimizedAllocationLegality};

use super::custody::{custody_receipt, pressure_custody_receipt};
use super::{
    ActiveResidentRematerializationStage, OptimizedActiveResidentRematerializationError,
    StagedOptimizedActiveResidentRematerialization,
    StagedOptimizedActiveResidentRematerializationPressure,
};

pub(crate) fn stage_optimized_active_resident_rematerialization_pressure(
    source: StagedOptimizedAllocationLegality,
    choice_policy: SpillChoicePolicy,
    classification_policy: RecoveryClassificationPolicy,
    rematerialization_policy: PressureRematerializationPolicy,
    budget: OptimizationWorkBudget,
) -> Result<ActiveResidentRematerializationStage, OptimizedActiveResidentRematerializationError> {
    if choice_policy != SpillChoicePolicy::SingleBlockFarthestEndThenHighestVregV1
        || classification_policy
            != RecoveryClassificationPolicy::SelectedVictimImmediateU64EligibilityV1
        || rematerialization_policy
            != PressureRematerializationPolicy::SelectedActiveResidentImmediateU64BeforeFirstOfMultipleFutureFlexibleUsesV1
    {
        return Err(OptimizedActiveResidentRematerializationError::UnsupportedPolicy);
    }
    let source_receipt = source.custody();
    let environment = source.register_environment();
    let selected = source.selected();
    let source_ranges = source.ranges();
    let choices = match choose_spill_victims(
        source.legality(),
        source_ranges,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        choice_policy,
        budget,
    ) {
        Ok(choices) => choices,
        Err(error) if outside_victim_choice_shape(&error) => {
            return Ok(ActiveResidentRematerializationStage::NothingToApply(source));
        }
        Err(error) => {
            return Err(OptimizedActiveResidentRematerializationError::SpillChoice(
                error,
            ));
        }
    };
    let classifications = classify_pressure_recovery(
        selected,
        source_ranges,
        source.legality(),
        &choices,
        classification_policy,
        budget,
    )
    .map_err(OptimizedActiveResidentRematerializationError::Classification)?;
    let rematerialization = match rematerialize_selected_active_resident(
        selected,
        source_ranges,
        &classifications,
        source.allocator_availability(),
        environment.identity(),
        environment.constraints(),
        &environment.allocation_constraint_keys(),
        rematerialization_policy,
        budget,
    ) {
        Ok(rematerialization) => rematerialization,
        Err(PressureRematerializationError::NoAction) => {
            return Ok(ActiveResidentRematerializationStage::NothingToApply(source));
        }
        Err(error) => {
            return Err(OptimizedActiveResidentRematerializationError::Rematerialization(error));
        }
    };
    if rematerialization.receipt().applied_count() == 0 {
        return Err(OptimizedActiveResidentRematerializationError::NoAppliedAction);
    }

    // Re-analyze liveness, live ranges, and legality on the rewritten program
    // and verify that no entry transitions remain before accepting the stage.
    let liveness = analyze_liveness(&rematerialization)
        .map_err(OptimizedActiveResidentRematerializationError::Liveness)?;
    let ranges = analyze_live_ranges(&rematerialization, &liveness)
        .map_err(OptimizedActiveResidentRematerializationError::Ranges)?;
    let legality = analyze_allocation_legality(
        &ranges,
        source.allocator_availability(),
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
    )
    .map_err(OptimizedActiveResidentRematerializationError::Legality)?;
    if legality.receipt().entry_transition_count() != 0 {
        return Err(
            OptimizedActiveResidentRematerializationError::RemainingTransitions {
                count: legality.receipt().entry_transition_count(),
            },
        );
    }
    let custody = pressure_custody_receipt(
        source_receipt,
        &choices,
        &classifications,
        &rematerialization,
        &legality,
    );
    Ok(ActiveResidentRematerializationStage::Applied(
        StagedOptimizedActiveResidentRematerializationPressure {
            source,
            rematerialization,
            liveness,
            ranges,
            legality,
            custody,
        },
    ))
}

/// The victim choice covers single-block pressure over values that keep
/// one register view for their whole range. A program outside that shape
/// has no rewrite this rule can make, which is not a defect.
fn outside_victim_choice_shape(error: &SpillChoiceError) -> bool {
    matches!(
        error,
        SpillChoiceError::UnsupportedTiedOperands { .. }
            | SpillChoiceError::UnsupportedEarlyClobber { .. }
            | SpillChoiceError::NoCommonCandidate { .. }
            | SpillChoiceError::UnsupportedPressureShape { .. }
    )
}

pub(crate) fn complete_optimized_active_resident_rematerialization(
    pressure: StagedOptimizedActiveResidentRematerializationPressure,
    homes: crate::allocation::AssignedRegisterHomes,
) -> Result<
    StagedOptimizedActiveResidentRematerialization,
    OptimizedActiveResidentRematerializationError,
> {
    let StagedOptimizedActiveResidentRematerializationPressure {
        source,
        rematerialization,
        liveness,
        ranges,
        legality,
        custody: prefix_custody,
    } = pressure;
    let manifest = project_post_allocation_optimization_manifest(
        prefix_custody.source().core(),
        source.record(),
        &[PostAllocationSelectedTransformation::PressureRematerialization],
        &ranges,
        &legality,
        &homes,
    )
    .map_err(OptimizedActiveResidentRematerializationError::Manifest)?;
    let custody = custody_receipt(prefix_custody, &homes);
    Ok(StagedOptimizedActiveResidentRematerialization {
        source,
        rematerialization,
        liveness,
        ranges,
        legality,
        homes,
        manifest,
        custody,
    })
}
