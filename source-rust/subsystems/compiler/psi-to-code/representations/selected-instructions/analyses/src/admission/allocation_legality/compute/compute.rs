// Program-level driver for allocation-legality computation: verifies root
// identities and dispatches per-function legality across the worker pool.

mod early_clobbers;
mod evex;
pub use evex::eligible_registers as evex_vl_eligible_registers;
pub(crate) use evex::{EvexVl, supports as supports_evex_vl};
mod fixed_views;
mod function;
mod live_points;
mod view_candidates;

pub(crate) use function::compute_reusing as compute_function_reusing;

use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile, target_register_environment_identity,
};

use crate::{AllocationLegalityError, ValidatedAllocatorAvailability, ValidatedLiveRanges};
use register_homes::AllocationLegalityPlan;

pub(crate) fn compute_terminal_allocation_legality(
    ranges: &ValidatedLiveRanges,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
) -> Result<AllocationLegalityPlan, AllocationLegalityError> {
    validate_roots(
        ranges,
        availability,
        register_environment,
        physical,
        constraints,
        reservations,
    )?;
    let environment = target_register_environment_identity(
        ranges.plan().target,
        physical,
        constraints,
        reservations,
        selected_keys,
    );
    if environment != register_environment {
        return Err(AllocationLegalityError::RootMismatch);
    }
    let evex = EvexVl::new(&ranges.plan().selected);
    let compute_one = |(function_index, live_ranges): (
        usize,
        &std::sync::Arc<selected_instructions::FunctionLiveRanges>,
    )| {
        function::compute_reusing(
            function_index,
            live_ranges,
            &ranges.plan().selected.functions[function_index].blocks,
            &evex.eligible(function_index),
            availability,
            physical,
            reservations,
            None,
        )
        .map(std::sync::Arc::new)
    };
    // Only fan out across workers when there are at least two functions to
    // amortize parallel scheduling overhead.
    let functions = if worker_budget::current_workers() > 1 && ranges.plan().functions.len() >= 2 {
        use worker_budget::prelude::*;
        ranges
            .plan()
            .functions
            .par_iter()
            .enumerate()
            .map(compute_one)
            .collect::<Result<Vec<_>, _>>()?
    } else {
        ranges
            .plan()
            .functions
            .iter()
            .enumerate()
            .map(compute_one)
            .collect::<Result<Vec<_>, _>>()?
    };
    Ok(AllocationLegalityPlan {
        selected: ranges.plan().selected.clone(),
        register_environment,
        allocator_availability: availability.receipt().identity(),
        functions,
    })
}

/// Functions checked before the first look for one that needs recovery. Each
/// later slice doubles, so a program that needs none pays few extra joins.
const FIRST_LEGALITY_SLICE: usize = 256;

/// One analyzed function, as a recovery test sees it.
#[derive(Clone, Copy)]
pub struct AnalyzedFunction<'a> {
    pub selected: &'a selected_instructions::SelectedFunction,
    pub ranges: &'a selected_instructions::FunctionLiveRanges,
    pub legality: &'a register_homes::FunctionAllocationLegality,
    pub physical: &'a ValidatedPhysicalRegisterModel,
}

/// The recovery test of a caller that only stops at `NoCandidateViews`.
pub(crate) fn only_missing_views(_: AnalyzedFunction<'_>) -> bool {
    false
}

/// Same as `compute_terminal_allocation_legality`, but when a function hits
/// `NoCandidateViews` returns the leading functions computed so far, so
/// pre-legality recovery can reuse the unchanged ones. Recovery analyzes every
/// function past the returned prefix itself.
///
/// `needs_recovery` is asked about the functions of the first slice when the
/// roster continues past it. A yes ends the walk the same way.
pub(crate) fn compute_terminal_allocation_legality_partial(
    ranges: &ValidatedLiveRanges,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    needs_recovery: impl Fn(AnalyzedFunction<'_>) -> bool + Sync,
) -> Result<
    Result<
        AllocationLegalityPlan,
        Vec<Option<std::sync::Arc<register_homes::FunctionAllocationLegality>>>,
    >,
    AllocationLegalityError,
> {
    validate_roots(
        ranges,
        availability,
        register_environment,
        physical,
        constraints,
        reservations,
    )?;
    let environment = target_register_environment_identity(
        ranges.plan().target,
        physical,
        constraints,
        reservations,
        selected_keys,
    );
    if environment != register_environment {
        return Err(AllocationLegalityError::RootMismatch);
    }
    let evex = EvexVl::new(&ranges.plan().selected);
    let compute_one = |(function_index, live_ranges): (
        usize,
        &std::sync::Arc<selected_instructions::FunctionLiveRanges>,
    )| {
        match function::compute_reusing(
            function_index,
            live_ranges,
            &ranges.plan().selected.functions[function_index].blocks,
            &evex.eligible(function_index),
            availability,
            physical,
            reservations,
            None,
        ) {
            Ok(legality) => Ok(Some(std::sync::Arc::new(legality))),
            Err(AllocationLegalityError::NoCandidateViews { .. }) => Ok(None),
            Err(error) => Err(error),
        }
    };
    // One function without candidate views sends the whole program to recovery,
    // which rewrites most bodies and analyzes them again. Stop at the end of
    // the slice that finds one. Slice bounds depend only on the roster, so
    // every run stops at the same function.
    let live_ranges = &ranges.plan().functions;
    let mut partial = Vec::with_capacity(live_ranges.len());
    let mut slice_length = FIRST_LEGALITY_SLICE;
    while partial.len() < live_ranges.len() {
        let slice_start = partial.len();
        let slice_end = live_ranges.len().min(slice_start + slice_length);
        slice_length *= 2;
        let slice = &live_ranges[slice_start..slice_end];
        let compute_at = |(offset, live_ranges)| compute_one((slice_start + offset, live_ranges));
        let computed = if worker_budget::current_workers() > 1 && slice.len() >= 2 {
            use worker_budget::prelude::*;
            slice
                .par_iter()
                .enumerate()
                .map(compute_at)
                .collect::<Result<Vec<_>, _>>()?
        } else {
            slice
                .iter()
                .enumerate()
                .map(compute_at)
                .collect::<Result<Vec<_>, _>>()?
        };
        let recovers = computed.iter().any(Option::is_none)
            || slice_start == 0
                && slice_end < live_ranges.len()
                && computed
                    .iter()
                    .enumerate()
                    .any(|(function_index, legality)| {
                        legality.as_ref().is_some_and(|legality| {
                            needs_recovery(AnalyzedFunction {
                                selected: &ranges.plan().selected.functions[function_index],
                                ranges: &live_ranges[function_index],
                                legality,
                                physical,
                            })
                        })
                    });
        partial.extend(computed);
        if recovers {
            return Ok(Err(partial));
        }
    }
    Ok(Ok(AllocationLegalityPlan {
        selected: ranges.plan().selected.clone(),
        register_environment,
        allocator_availability: availability.receipt().identity(),
        functions: partial.into_iter().flatten().collect(),
    }))
}

fn validate_roots(
    ranges: &ValidatedLiveRanges,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
) -> Result<(), AllocationLegalityError> {
    let physical_identity = physical.identity();
    if ranges.plan().target.architecture != physical.model().architecture
        || constraints.physical_identity() != physical_identity
        || reservations.physical_identity() != physical_identity
        || reservations.target() != ranges.plan().target
        || availability.receipt().register_environment() != register_environment
        || availability.receipt().physical() != physical_identity
    {
        return Err(AllocationLegalityError::RootMismatch);
    }
    Ok(())
}
