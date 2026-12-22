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

/// Same as `compute_terminal_allocation_legality`, but retains every function's
/// computed legality when one or more functions hit `NoCandidateViews` so
/// pre-legality recovery can reuse unchanged functions without recomputing them.
pub(crate) fn compute_terminal_allocation_legality_partial(
    ranges: &ValidatedLiveRanges,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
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
    let partial = if worker_budget::current_workers() > 1 && ranges.plan().functions.len() >= 2 {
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
    if partial.iter().all(Option::is_some) {
        let functions = partial
            .into_iter()
            .map(|entry| entry.expect("checked all Some above"))
            .collect();
        Ok(Ok(AllocationLegalityPlan {
            selected: ranges.plan().selected.clone(),
            register_environment,
            allocator_availability: availability.receipt().identity(),
            functions,
        }))
    } else {
        Ok(Err(partial))
    }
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
