// Staged allocation-legality custody entrances (`stage_optimized_allocation_legality`,
// `admit_optimized_allocation_legality`, `StagedOptimizedAllocationLegality`,
// `StagedOptimizedAllocationLegalityCustodyReceipt`).
//
// `stage_optimized_allocation_legality` chains `StagedOptimizedLiveRanges`
// through one explicit `AllocatorAvailabilityRequirement`, materializes the
// matching `ValidatedAllocatorAvailability`, and computes `ValidatedAllocationLegality`
// sealed under a combined custody receipt. `admit_optimized_allocation_legality`
// stages a legality a rewrite already validated for the same program instead of
// recomputing it, accepting the analysis only when its receipt names those exact
// live ranges, register environment, and allocator availability.
//
// `for_availability` and `for_availability_for_recovery` let a later consumer
// switch to a different `AllocatorAvailabilityRequirement` without letting an
// earlier rewrite's narrower policy leak into allocation: if the materialized
// availability identity matches we return `self` untouched; otherwise we
// re-derive legality from the unchanged `ranges`.

// Custody staging checks identities and routes recovery; it does not perform
// register allocation or rewrite instructions when `NoCandidateViews` occurs.

mod compute;
mod custody;
mod policies;

use crate::ValidatedAllocatorAvailability;
use crate::admission::allocation_legality::compute::{AnalyzedFunction, only_missing_views};

use crate::{
    AllocationLegalityError, AllocatorAvailabilityError, StagedOptimizedLiveRanges,
    ValidatedAllocationLegality, ValidatedLiveRanges, ValidatedLiveness,
};
use optimization_core::{
    OptimizationSelectionIdentity, OptimizationSelections, OptimizationUnitIdentity,
    OptimizationWorkBudget,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_homes::AllocatorAvailabilityIdentity;
use selected_instructions::SelectedProgram;
use selected_instructions::StagedOptimizedCustodyCore;
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use terminal_psi::TerminalPsiIdentity;

/// Which physical register views a legality analysis lets allocation use.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocatorAvailabilityRequirement {
    /// Every view the register environment marks allocatable.
    AllEnvironmentAllocatableViews,
    /// Only views whose units the target convention leaves caller-saved, so a
    /// leaf needs no callee-saved preservation.
    FramelessLeafCallerSavedViews,
    /// The two fixed views the active-resident rematerialization rule reasons about.
    ActiveResidentImmediateU64MultiUseRematerialization,
}

/// Materialize the allocator availability policy for `requirement` against
/// `environment` once per session so streaming functions do not recompute it.
pub fn materialize_availability_for_environment(
    environment: &ValidatedTargetRegisterEnvironment,
    requirement: AllocatorAvailabilityRequirement,
    has_fixed_activations: bool,
) -> Result<ValidatedAllocatorAvailability, OptimizedAllocationLegalityCustodyError> {
    match requirement {
        AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews => {
            policies::all_environment_allocatable_views_for_environment(
                environment,
                has_fixed_activations,
            )
        }
        AllocatorAvailabilityRequirement::FramelessLeafCallerSavedViews => {
            policies::frameless_leaf_caller_saved_views_for_environment(environment)
        }
        AllocatorAvailabilityRequirement::ActiveResidentImmediateU64MultiUseRematerialization => {
            policies::active_resident_immediate_u64_multi_use_rematerialization_v1_for_environment(
                environment,
            )
        }
    }
}

fn materialize_availability(
    ranges: &StagedOptimizedLiveRanges,
    requirement: AllocatorAvailabilityRequirement,
) -> Result<ValidatedAllocatorAvailability, OptimizedAllocationLegalityCustodyError> {
    match requirement {
        AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews => {
            policies::all_environment_allocatable_views(ranges)
        }
        AllocatorAvailabilityRequirement::FramelessLeafCallerSavedViews => {
            policies::frameless_leaf_caller_saved_views(ranges)
        }
        AllocatorAvailabilityRequirement::ActiveResidentImmediateU64MultiUseRematerialization => {
            policies::active_resident_immediate_u64_multi_use_rematerialization_v1(ranges)
        }
    }
}

pub fn stage_optimized_allocation_legality(
    ranges: StagedOptimizedLiveRanges,
    requirement: AllocatorAvailabilityRequirement,
) -> Result<StagedOptimizedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
    let availability = materialize_availability(&ranges, requirement)?;
    stage_optimized_allocation_legality_with_availability(ranges, availability)
}

pub fn stage_optimized_allocation_legality_for_recovery<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    ranges: StagedOptimizedLiveRanges,
    requirement: AllocatorAvailabilityRequirement,
) -> Result<PreparedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
    stage_optimized_allocation_legality_before_recovery::<Workers>(
        ranges,
        requirement,
        only_missing_views,
    )
}

/// Stage allocation legality for recovery using a pre-materialized
/// `ValidatedAllocatorAvailability` (avoiding per-function availability hashing).
pub fn stage_optimized_allocation_legality_for_recovery_with_availability<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    ranges: StagedOptimizedLiveRanges,
    availability: ValidatedAllocatorAvailability,
) -> Result<PreparedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
    compute::compute_allocation_legality_for_recovery::<Workers>(
        ranges,
        availability,
        only_missing_views,
    )
}

/// Same as `stage_optimized_allocation_legality_for_recovery`, but also stops
/// when `needs_recovery` names one of the leading functions.
pub(crate) fn stage_optimized_allocation_legality_before_recovery<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    ranges: StagedOptimizedLiveRanges,
    requirement: AllocatorAvailabilityRequirement,
    needs_recovery: impl Fn(AnalyzedFunction<'_>) -> bool + Sync,
) -> Result<PreparedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
    let availability = materialize_availability(&ranges, requirement)?;
    compute::compute_allocation_legality_for_recovery::<Workers>(
        ranges,
        availability,
        needs_recovery,
    )
}

/// Stage a legality analysis a rewrite already validated for `ranges`' program.
/// Nothing is recomputed; the analysis must name the program these live ranges
/// describe, this register environment and this allocator availability.
pub fn admit_optimized_allocation_legality(
    ranges: StagedOptimizedLiveRanges,
    availability: ValidatedAllocatorAvailability,
    legality: ValidatedAllocationLegality,
) -> Result<StagedOptimizedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
    let receipt = legality.receipt();
    if receipt.register_environment() != ranges.register_environment().identity()
        || receipt.allocator_availability() != availability.receipt().identity()
        || availability.receipt().register_environment() != ranges.register_environment().identity()
        || (!std::sync::Arc::ptr_eq(&legality.plan().selected, &ranges.ranges().plan().selected)
            && legality.plan().selected != ranges.ranges().plan().selected)
    {
        return Err(OptimizedAllocationLegalityCustodyError::AnalysisMismatch);
    }
    let custody = custody::custody_receipt(ranges.custody(), availability.receipt().identity());
    Ok(StagedOptimizedAllocationLegality {
        ranges,
        availability,
        legality,
        custody,
    })
}

pub(crate) fn stage_optimized_allocation_legality_with_availability(
    ranges: StagedOptimizedLiveRanges,
    availability: ValidatedAllocatorAvailability,
) -> Result<StagedOptimizedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
    compute::compute_allocation_legality(ranges, availability)
}

#[derive(Debug)]
pub enum PreparedAllocationLegality {
    Ready(StagedOptimizedAllocationLegality),
    /// A function has no candidate views, or a leading function failed the
    /// caller's recovery test.
    NoCandidateViews {
        ranges: StagedOptimizedLiveRanges,
        availability: ValidatedAllocatorAvailability,
        /// Legality of the leading functions, up to where the need for recovery
        /// was observed. Recovery reuses the unchanged ones and computes the
        /// rest; an absent row means only that nothing was computed for it.
        cached_legality: Vec<Option<std::sync::Arc<register_homes::FunctionAllocationLegality>>>,
    },
}

#[derive(Debug)]
pub struct StagedOptimizedAllocationLegality {
    ranges: StagedOptimizedLiveRanges, // Upstream staged live ranges this legality was derived from.
    availability: ValidatedAllocatorAvailability, // Materialized physical-view policy active for `legality`.
    legality: ValidatedAllocationLegality, // Validated per-point candidate spans matching `ranges` and `availability`.
    custody: StagedOptimizedAllocationLegalityCustodyReceipt, // Combined receipt binding `ranges.custody()` and `availability`.
}

impl StagedOptimizedAllocationLegality {
    /// Drop retained legality, live ranges, and upstream liveness in parallel.
    pub fn parallel_drop(self) {
        let Self {
            ranges, legality, ..
        } = self;
        legality.parallel_drop();
        ranges.parallel_drop();
    }

    pub(crate) fn into_parts(
        self,
    ) -> (
        StagedOptimizedLiveRanges,
        ValidatedAllocatorAvailability,
        ValidatedAllocationLegality,
    ) {
        (self.ranges, self.availability, self.legality)
    }
    pub(crate) fn from_published(
        ranges: StagedOptimizedLiveRanges,
        availability: ValidatedAllocatorAvailability,
        legality: ValidatedAllocationLegality,
    ) -> Self {
        let custody = custody::custody_receipt(ranges.custody(), availability.receipt().identity());
        Self {
            ranges,
            availability,
            legality,
            custody,
        }
    }
    staged_producer_accessors!(
        ranges; ranges, liveness, selected, record, register_environment, selections, budget_per_pass
    );

    /// Reuse legality only for the same available views. A later consumer may
    /// require a different set; derive that analysis from the unchanged live
    /// ranges rather than letting an earlier rewrite constrain allocation.
    pub fn for_availability(
        self,
        requirement: AllocatorAvailabilityRequirement,
    ) -> Result<Self, OptimizedAllocationLegalityCustodyError> {
        let required = materialize_availability(&self.ranges, requirement)?;
        if required.receipt().identity() == self.availability.receipt().identity() {
            return Ok(self);
        }
        stage_optimized_allocation_legality_with_availability(self.ranges, required)
    }

    pub fn for_availability_for_recovery(
        self,
        requirement: AllocatorAvailabilityRequirement,
    ) -> Result<PreparedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
        self.for_availability_before_recovery::<optimization_core::function_ranges::SingleRange>(
            requirement,
            only_missing_views,
        )
    }

    /// Same as `for_availability_for_recovery`, but a new derivation also stops
    /// when `needs_recovery` names one of the leading functions.
    pub(crate) fn for_availability_before_recovery<
        Workers: optimization_core::function_ranges::FunctionRanges,
    >(
        self,
        requirement: AllocatorAvailabilityRequirement,
        needs_recovery: impl Fn(AnalyzedFunction<'_>) -> bool + Sync,
    ) -> Result<PreparedAllocationLegality, OptimizedAllocationLegalityCustodyError> {
        let required = materialize_availability(&self.ranges, requirement)?;
        if required.receipt().identity() == self.availability.receipt().identity() {
            return Ok(PreparedAllocationLegality::Ready(self));
        }
        compute::compute_allocation_legality_for_recovery::<Workers>(
            self.ranges,
            required,
            needs_recovery,
        )
    }

    pub const fn legality(&self) -> &ValidatedAllocationLegality {
        &self.legality
    }
    pub const fn allocator_availability(&self) -> &ValidatedAllocatorAvailability {
        &self.availability
    }
    receipt_accessor_rows!(ref StagedOptimizedAllocationLegality {
        custody: StagedOptimizedAllocationLegalityCustodyReceipt,
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedAllocationLegalityCustodyReceipt {
    core: StagedOptimizedCustodyCore, // Upstream program, selection, and live-range custody identity.
    allocator_availability: AllocatorAvailabilityIdentity, // Content-addressed identity of the materialized availability plan.
}

impl StagedOptimizedAllocationLegalityCustodyReceipt {
    selected_instructions::staging_custody_core_accessors!();

    receipt_accessor_rows!(StagedOptimizedAllocationLegalityCustodyReceipt {
        allocator_availability: AllocatorAvailabilityIdentity,
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedAllocationLegalityCustodyError {
    Availability(AllocatorAvailabilityError),
    Analysis(AllocationLegalityError),
    UnsupportedFramelessLeafConvention,
    MissingFixedActivationOwnerRegister,
    MissingRequiredActiveResidentRematerializationView(&'static str),
    /// An admitted analysis names another program, registers or availability.
    AnalysisMismatch,
}

failed_display!(
    OptimizedAllocationLegalityCustodyError,
    "optimized allocation-legality staging failed"
);
