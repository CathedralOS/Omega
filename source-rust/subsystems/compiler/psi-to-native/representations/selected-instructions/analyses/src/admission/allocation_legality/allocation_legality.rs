/*
  Exact physical-view allocation legality analysis (`analyze_allocation_legality`,
  `ValidatedAllocationLegality`, `AllocationLegalityValidationReceipt`).

  Compresses physical register view availability across each virtual live-range
  fragment into constant candidate spans while retaining every fixed-view,
  early-clobber, tied-operand, and architectural-unit constraint boundary.
*/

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

pub use selected_analysis_facts::AllocationLegalityValidationReceipt;

shared_plan_carrier!(
    ValidatedAllocationLegality: AllocationLegalityPlan, AllocationLegalityValidationReceipt {
        pub(crate) function_counts: std::sync::Arc<[validate::FunctionCounts]>,
    }
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AllocationLegalityError {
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
    pub fn shared_plan(&self) -> std::sync::Arc<AllocationLegalityPlan> {
        std::sync::Arc::clone(&self.plan)
    }
}
