// Translates staged liveness, live-range, and legality carriers across the `selected_analysis_facts` stage boundary without re-walking plans.

use crate::{
    AllocatorAvailabilityRequirement, OptimizedAllocationLegalityCustodyError,
    PreparedAllocationLegality, SelectedOptimizationInput, StagedOptimizedAllocationLegality,
    StagedOptimizedLiveRanges, StagedOptimizedLiveness, ValidatedAllocationLegality,
    ValidatedAllocatorAvailability, ValidatedLiveRanges, ValidatedLiveness,
    allocation_legality::compute::AnalyzedFunction,
    legality::stage_optimized_allocation_legality_before_recovery,
};
use selected_analysis_facts::{
    AllocationLegalityFacts, LiveRangeFacts, LivenessFacts, SelectedFacts, SelectedFactsParts,
};

pub fn publish_live_ranges(ranges: StagedOptimizedLiveRanges) -> SelectedFactsParts {
    let (liveness, ranges, compact_flows) = ranges.into_parts_with_flows();
    let (selected, liveness) = liveness.into_parts();
    SelectedFactsParts {
        selected: selected.program,
        custody: selected.custody,
        environment: selected.register_environment,
        selections: selected.selections,
        budget: selected.budget_per_pass,
        history: selected.record,
        liveness: LivenessFacts {
            plan: liveness.plan,
            receipt: liveness.receipt,
        },
        ranges: LiveRangeFacts {
            plan: ranges.plan,
            receipt: ranges.receipt,
            function_counts: ranges.function_counts,
        },
        legality: None,
        compact_flows: compact_flows.map(crate::live_ranges::CompactFlows::into_snapshot),
    }
}

pub fn publish_legality(legality: StagedOptimizedAllocationLegality) -> SelectedFactsParts {
    let (ranges, availability, legality) = legality.into_parts();
    let mut parts = publish_live_ranges(ranges);
    parts.legality = Some(AllocationLegalityFacts {
        plan: legality.plan,
        receipt: legality.receipt,
        function_counts: legality.function_counts,
        availability: availability.plan,
        availability_receipt: availability.receipt,
    });
    parts
}

fn decompose_facts(
    facts: SelectedFacts,
    required: Option<AllocatorAvailabilityRequirement>,
) -> (
    StagedOptimizedLiveRanges,
    Option<AllocationLegalityFacts>,
    AllocatorAvailabilityRequirement,
) {
    let parts = facts.into_parts();
    let selected = SelectedOptimizationInput {
        program: parts.selected,
        custody: parts.custody,
        register_environment: parts.environment,
        selections: parts.selections,
        budget_per_pass: parts.budget,
        record: parts.history,
    };
    let liveness = StagedOptimizedLiveness::from_published(
        selected,
        ValidatedLiveness {
            plan: parts.liveness.plan,
            receipt: parts.liveness.receipt,
        },
    );
    let ranges = StagedOptimizedLiveRanges::from_published_with_flows(
        liveness,
        ValidatedLiveRanges {
            plan: parts.ranges.plan,
            receipt: parts.ranges.receipt,
            function_counts: parts.ranges.function_counts,
        },
        parts
            .compact_flows
            .and_then(crate::live_ranges::CompactFlows::from_snapshot),
    );
    let required =
        required.unwrap_or(AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews);
    (ranges, parts.legality, required)
}

/// Allocation chooses the availability policy. Reuse issued legality only when
/// it names that policy; otherwise derive it from the issued live ranges,
/// returning live ranges and allocator availability when allocation legality
/// fails only because a live range has `NoCandidateViews`, allowing Stage 07
/// runtime recovery to spill or split it.
///
/// Recovery rewrites and analyzes every body again, so deriving legality for the
/// whole program first is wasted once any function needs it. `needs_recovery`
/// tests the leading functions of a large program and stops the derivation at
/// the first that does.
pub fn prepare_allocation_legality_for_recovery<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    facts: SelectedFacts,
    required: Option<AllocatorAvailabilityRequirement>,
    needs_recovery: impl Fn(AnalyzedFunction<'_>) -> bool + Sync,
) -> Result<PreparedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
    let (ranges, legality, required) = decompose_facts(facts, required);
    match legality {
        None => stage_optimized_allocation_legality_before_recovery::<Workers>(
            ranges,
            required,
            needs_recovery,
        ),
        Some(legality) => {
            let environment = ranges.register_environment();
            let availability = ValidatedAllocatorAvailability::from_plan(
                legality.availability,
                legality.availability_receipt,
                environment.physical(),
                environment.reservations(),
            );
            StagedOptimizedAllocationLegality::from_published(
                ranges,
                availability,
                ValidatedAllocationLegality {
                    plan: legality.plan,
                    receipt: legality.receipt,
                    function_counts: legality.function_counts,
                },
            )
            .for_availability_before_recovery::<Workers>(required, needs_recovery)
        }
    }
}
