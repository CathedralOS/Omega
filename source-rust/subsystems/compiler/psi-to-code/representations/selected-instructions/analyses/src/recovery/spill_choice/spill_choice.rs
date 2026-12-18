// Deterministic, work-budgeted spill-victim selection for register-pressure recovery
// (`choose_spill_victims`, `ValidatedSpillChoices`). Given validated allocation legality,
// live ranges, and the target register environment, we run the linear-scan pressure
// simulation in `compute` to identify at most one spill point per function and seal the
// resulting `SpillChoicePlan` with a `SpillChoiceValidationReceipt` that binds the target
// environment, allocator availability, policy, and recorded work usage.
//
// Scope boundary: only `SpillChoicePolicy::SingleBlockFarthestEndThenHighestVregV1` is
// implemented here. Functions with tied operands, early-clobber pressure points, unresolved
// entry transitions, or multi-block pressure shapes fail closed with an explicit
// `SpillChoiceError` rather than emitting an approximate victim.

use crate::{ValidatedAllocationLegality, ValidatedLiveRanges};
use register_homes::SpillChoicePolicy;
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};

pub mod compute;

use optimization_core::OptimizationWorkUsage;
use register_homes::{AllocatorAvailabilityIdentity, SpillChoicePlan};

use crate::WorkDefect;

pub fn choose_spill_victims(
    legality: &ValidatedAllocationLegality,
    ranges: &ValidatedLiveRanges,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    policy: SpillChoicePolicy,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<ValidatedSpillChoices, SpillChoiceError> {
    let plan = compute::compute_terminal_spill_choices(
        legality,
        ranges,
        register_environment,
        physical,
        constraints,
        reservations,
        selected_keys,
        policy,
        budget,
    )?;
    seal_spill_choices(plan)
}

seal_plan!(
    seal_spill_choices(SpillChoicePlan)
        -> ValidatedSpillChoices: SpillChoiceValidationReceipt, SpillChoiceError
    {
        register_environment,
        allocator_availability,
        policy,
        usage
    }
);

copy_receipt! {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct SpillChoiceValidationReceipt {
        pub(crate) register_environment: TargetRegisterEnvironmentIdentity, // Target register model the choices were computed against.
        pub(crate) allocator_availability: AllocatorAvailabilityIdentity,   // Reservation/availability slice inherited from allocation legality.
        pub(crate) policy: SpillChoicePolicy,                               // Policy rule used to rank contenders at the pressure point.
        pub(crate) usage: OptimizationWorkUsage,                            // Actual rule evaluations, candidates, commits, and validation steps spent.
    }
}

validated_plan_carrier!(ValidatedSpillChoices: SpillChoicePlan, SpillChoiceValidationReceipt);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpillChoiceError {
    RootMismatch,
    UnsupportedPolicy,
    UnsupportedTiedOperands {
        function: usize,
    },
    UnsupportedEarlyClobber {
        function: usize,
    },
    Work(WorkDefect),
    FunctionMismatch {
        function: usize,
    },
    VirtualRegisterMismatch {
        function: usize,
        register: u32,
    },
    UnresolvedEntryTransitions {
        function: usize,
        register: u32,
    },
    NoLivePoints {
        function: usize,
        register: u32,
    },
    IntervalOverflow {
        function: usize,
        register: u32,
    },
    NoCommonCandidate {
        function: usize,
        register: u32,
    },
    UnknownOrIncompatibleView {
        function: usize,
        register: u32,
        view: u16,
    },
    UnsupportedPressureShape {
        function: usize,
        register: u32,
    },
    ChoiceMismatch {
        function: usize,
    },
    UsageMismatch,
}

failed_display!(SpillChoiceError, "Terminal recovery-victim choice failed");
