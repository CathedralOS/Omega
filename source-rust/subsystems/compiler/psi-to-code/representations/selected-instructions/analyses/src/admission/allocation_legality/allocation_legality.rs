// Exact physical-view allocation legality analysis (`analyze_allocation_legality`,
// `ValidatedAllocationLegality`, `AllocationLegalityValidationReceipt`).
//
// Given validated live ranges and a materialized `ValidatedAllocatorAvailability`,
// we compute for every virtual register:
//   1. A list of maximal constant-candidate spans (`VirtualLegalitySpan`) covering
//      each live-range fragment, splitting at every architectural-unit boundary,
//      fixed-register constraint site, and extra-write-unit occurrence, then
//      coalescing adjacent sub-spans whose legal candidate set is identical.
//   2. Per-site candidate sets for early-clobber definitions, checked with write
//      units active at the early point.
//   3. Entry fixed-view transitions whenever a virtual register is pinned to more
//      than one distinct physical view across its live range.
//
// `validate::admit` then tallies covered live points, candidate pairings, virtual
// registers, and entry transitions with checked arithmetic and seals the plan
// inside `ValidatedAllocationLegality` alongside its validation receipt.

// This module only determines which physical views are legal at each point; it
// does not choose assignments, insert copies, or recover from an empty candidate
// set. Callers that want to widen availability or rewrite on `NoCandidateViews`
// route through `admission::legality::stage_optimized_allocation_legality_for_recovery`.

use crate::{ValidatedAllocatorAvailability, ValidatedLiveRanges};
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};

#[path = "compute/compute.rs"]
pub mod compute;
#[path = "validate/validate.rs"]
pub(crate) mod validate;

use register_homes::AllocationLegalityPlan;

pub fn analyze_allocation_legality(
    ranges: &ValidatedLiveRanges,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
) -> Result<ValidatedAllocationLegality, AllocationLegalityError> {
    let plan = compute::compute_terminal_allocation_legality(
        ranges,
        availability,
        register_environment,
        physical,
        constraints,
        reservations,
        selected_keys,
    )?;
    validate::admit(plan, &[], &[])
}

pub(crate) fn analyze_allocation_legality_partial(
    ranges: &ValidatedLiveRanges,
    availability: &ValidatedAllocatorAvailability,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    needs_recovery: impl Fn(compute::AnalyzedFunction<'_>) -> bool + Sync,
) -> Result<
    Result<
        ValidatedAllocationLegality,
        Vec<Option<std::sync::Arc<register_homes::FunctionAllocationLegality>>>,
    >,
    AllocationLegalityError,
> {
    match compute::compute_terminal_allocation_legality_partial(
        ranges,
        availability,
        register_environment,
        physical,
        constraints,
        reservations,
        selected_keys,
        needs_recovery,
    )? {
        Ok(plan) => Ok(Ok(validate::admit(plan, &[], &[])?)),
        Err(partial) => Ok(Err(partial)),
    }
}

pub use selected_analysis_facts::AllocationLegalityValidationReceipt;

/// Retained per-function validation counts from an anchor `ValidatedAllocationLegality`,
/// allowing callers to release the anchor's full legality tables early while
/// preserving O(1) count carry-forward for untouched functions during sealing.
#[derive(Debug, Clone)]
pub struct AllocationLegalityAnchorCounts(pub(crate) std::sync::Arc<[validate::FunctionCounts]>);

shared_plan_carrier!(
    ValidatedAllocationLegality: AllocationLegalityPlan, AllocationLegalityValidationReceipt {
        pub(crate) function_counts: std::sync::Arc<[validate::FunctionCounts]>,
    }
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AllocationLegalityError {
    /// Upstream live ranges, availability, register environment, or reservation
    /// profiles disagree on target or identity.
    RootMismatch,
    UnknownClass {
        function: usize,
        register: u32,
        class: u16,
    },
    UnknownFixedView {
        function: usize,
        register: u32,
        view: u16,
    },
    /// Either two conflicting fixed views were pinned at the same site (reporting
    /// the highest view id deterministically) or the fixed view conflicts with a
    /// reserved or active architectural unit.
    IllegalFixedView {
        function: usize,
        register: u32,
        view: u16,
    },
    NoCandidateViews {
        function: usize,
        register: u32,
        block: u32,
        point: u32,
    },
    /// Aggregate live-point or candidate-pairing counts overflowed `usize`.
    PointOverflow {
        function: usize,
    },
    FunctionMismatch {
        function: usize,
    },
    VirtualRegisterMismatch {
        function: usize,
        register: u32,
    },
    NonCanonicalRows {
        function: usize,
        register: u32,
    },
}

failed_display!(
    AllocationLegalityError,
    "Terminal allocation-legality derivation failed"
);

impl ValidatedAllocationLegality {
    /// Drop the underlying per-function legality rows in parallel when this
    /// handle is the sole owner and multiple workers are available.
    pub fn parallel_drop(self) {
        if worker_budget::current_workers() > 1
            && let Ok(plan) = std::sync::Arc::try_unwrap(self.plan)
        {
            use worker_budget::prelude::*;
            plan.functions.into_par_iter().for_each(drop);
        }
    }

    pub fn shared_plan(&self) -> std::sync::Arc<AllocationLegalityPlan> {
        std::sync::Arc::clone(&self.plan)
    }

    pub fn anchor_counts(&self) -> AllocationLegalityAnchorCounts {
        AllocationLegalityAnchorCounts(std::sync::Arc::clone(&self.function_counts))
    }
}
