// We materialize explicit `CopyI64` instructions across authenticated
// fixed-view segment boundaries so that transition-free register home
// assignment can run on the resulting CFG. `materialize_fixed_view_copies`
// validates input roots, derives the canonical boundary list from split
// requirements and segment homes, inserts copies under the requested
// `FixedViewCopyPolicy` within the work budget, and seals a
// `FixedViewCopyReceipt`.

// Scope boundary: this module rewrites the selected CFG to eliminate fixed-view
// entry transitions and returns `MaterializedFixedViewCopies`. It does not
// re-analyze liveness or legality on the transformed program (that belongs to
// `reanalysis`) and it only materializes 64-bit integer register copies
// (`CopyI64`).

use crate::allocation::ValidatedAllocationLegality;
use crate::allocation::ValidatedFixedPrecoloredSegmentHomes;

use crate::allocation::ValidatedLiveRanges;
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};

use selected_instructions::SelectedProgram;

#[path = "compute/compute.rs"]
pub(crate) mod compute;
pub(crate) mod emission;
pub(crate) mod evidence;
pub(crate) mod receipt;
pub(crate) mod work;

use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use register_homes::AllocatorAvailabilityIdentity;
pub use register_homes::{
    FixedViewCopy, FixedViewCopyDestination, FixedViewCopyPlan, FixedViewCopyPolicy,
};

use crate::allocation::ValidatedFixedPrecoloredSplitRequirements;

pub(crate) fn materialize_fixed_view_copies(
    selected: &SelectedProgram,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    requirements: &ValidatedFixedPrecoloredSplitRequirements,
    homes: &ValidatedFixedPrecoloredSegmentHomes,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    policy: FixedViewCopyPolicy,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<MaterializedFixedViewCopies, FixedViewCopyError> {
    let plan = compute::compute_terminal_fixed_view_copies(
        selected,
        ranges,
        legality,
        requirements,
        homes,
        register_environment,
        physical,
        constraints,
        reservations,
        selected_keys,
        policy,
        budget,
    )?;
    Ok(receipt::seal_copies(selected, plan))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedViewCopyReceipt {
    pub(crate) register_environment: TargetRegisterEnvironmentIdentity,
    pub(crate) allocator_availability: AllocatorAvailabilityIdentity,
    pub(crate) optimization_unit: optimization_core::OptimizationUnitIdentity,
    pub(crate) work_schedule: semantic_vocabulary::WorkScheduleIdentity,
    pub(crate) policy: FixedViewCopyPolicy,
    pub(crate) usage: OptimizationWorkUsage, // Combined evidence-derivation and copy-materialization work charged against the pass budget.
    pub(crate) function_count: usize,
    pub(crate) copy_count: usize,
}

impl FixedViewCopyReceipt {
    receipt_accessor_rows!(FixedViewCopyReceipt {
        optimization_unit: optimization_core::OptimizationUnitIdentity,
        work_schedule: semantic_vocabulary::WorkScheduleIdentity,
        policy: FixedViewCopyPolicy,
        usage: OptimizationWorkUsage,
        function_count: usize,
        copy_count: usize,
    });
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaterializedFixedViewCopies {
    pub(crate) plan: FixedViewCopyPlan,
    pub(crate) receipt: FixedViewCopyReceipt,
}

impl MaterializedFixedViewCopies {
    pub const fn plan(&self) -> &FixedViewCopyPlan {
        &self.plan
    }
    receipt_accessor_rows!(ref MaterializedFixedViewCopies {
        receipt: FixedViewCopyReceipt,
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FixedViewCopyError {
    RootMismatch,
    WorkOverflow,
    BudgetExceeded {
        required: OptimizationWorkUsage,
        budget: OptimizationWorkBudget,
    },
    FunctionMismatch {
        function: usize,
    },
    UnsupportedPolicy,
    SegmentEvidenceMismatch,
    UnsupportedTransitionSite {
        function: usize,
        register: u32,
    },
    UnsupportedSourceRegister {
        function: usize,
        register: u32,
    },
    MissingDestination {
        function: usize,
        instruction: u32,
    },
    NonLeafDestination {
        function: usize,
        instruction: u32,
    },
    UnsupportedSharedTransitionSet {
        function: usize,
    },
    InvalidInsertionSite {
        function: usize,
        instruction: u32,
    },
    CopyConstraintMismatch,
    IdentifierOverflow {
        function: usize,
    },
    NonCanonicalCopies,
    ReceiptMismatch,
}

failed_display!(
    FixedViewCopyError,
    "Terminal fixed-view copy materialization failed"
);

pub(crate) fn bump_identifier(
    value: &mut u32,
    function: usize,
) -> Result<(), super::FixedViewCopyError> {
    *value = value
        .checked_add(1)
        .ok_or(super::FixedViewCopyError::IdentifierOverflow { function })?;
    Ok(())
}
