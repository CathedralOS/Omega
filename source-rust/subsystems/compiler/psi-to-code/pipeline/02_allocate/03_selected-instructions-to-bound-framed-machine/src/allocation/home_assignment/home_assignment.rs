// Transition-free, spill-free virtual-to-physical register home assignment.
//
// We solve register-home assignment over validated live ranges, allocation
// legality, tied-operand components, directional early clobbers, and target
// register-unit interference via `compute::compute_terminal_register_homes`.
// `assign_register_homes_reusing` then seals the `RegisterHomePlan` with a
// `RegisterHomeReceipt` binding the register environment, allocator
// availability, function count, and assignment count so downstream stages can
// verify which inputs produced an `AssignedRegisterHomes` without re-running
// the solver.

// Scope boundary: this module only solves spill-free home assignment and marks
// recoverable pressure failures via `RegisterHomeError::admits_runtime_recovery`
// (`NoCompatibleHome`, `NoCommonCandidate`, `UnresolvedEntryTransitions`).
// Rewriting selected instructions to relieve pressure (splits, spills, and
// rematerializations) lives in `assignment/runtime_spill/`.

use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::{ValidatedAllocationLegality, ValidatedLiveRanges};
#[path = "compute/compute.rs"]
pub(crate) mod compute;
pub(crate) mod physical_requirement;
pub(crate) mod receipt;

use register_homes::AllocatorAvailabilityIdentity;
pub use register_homes::{FunctionRegisterHomes, RegisterHomePlan, VirtualRegisterHome};
use register_model::TargetRegisterEnvironmentIdentity;

pub(crate) fn assign_register_homes(
    legality: &ValidatedAllocationLegality,
    ranges: &ValidatedLiveRanges,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<AssignedRegisterHomes, RegisterHomeError> {
    assign_register_homes_reusing(legality, ranges, environment, None)
}

pub(crate) fn assign_register_homes_reusing(
    legality: &ValidatedAllocationLegality,
    ranges: &ValidatedLiveRanges,
    environment: &ValidatedTargetRegisterEnvironment,
    reuse: Option<&mut compute::FunctionHomeReuse>,
) -> Result<AssignedRegisterHomes, RegisterHomeError> {
    let plan = compute::compute_terminal_register_homes(legality, ranges, environment, reuse)?;
    let receipt = receipt::build(&plan);
    Ok(AssignedRegisterHomes {
        plan: plan.into(),
        receipt,
    })
}

pub(crate) fn assign_register_homes_taking(
    legality: &ValidatedAllocationLegality,
    ranges: &ValidatedLiveRanges,
    environment: &ValidatedTargetRegisterEnvironment,
    reuse: &mut compute::FunctionHomeReuse,
) -> Result<AssignedRegisterHomes, RegisterHomeError> {
    let plan =
        compute::compute_terminal_register_homes_taking(legality, ranges, environment, reuse)?;
    let receipt = receipt::build(&plan);
    Ok(AssignedRegisterHomes {
        plan: plan.into(),
        receipt,
    })
}

copy_receipt! {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct RegisterHomeReceipt {
        pub(crate) register_environment: TargetRegisterEnvironmentIdentity,
        pub(crate) allocator_availability: AllocatorAvailabilityIdentity,
        pub(crate) function_count: usize,
        pub(crate) assignment_count: usize,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssignedRegisterHomes {
    pub(crate) plan: std::sync::Arc<RegisterHomePlan>,
    pub(crate) receipt: RegisterHomeReceipt,
}

impl AssignedRegisterHomes {
    /// Drop the underlying per-function home assignments in parallel when this
    /// handle is the sole owner and multiple workers are available.
    pub(crate) fn parallel_drop(self) {
        if worker_budget::current_workers() > 1
            && let Ok(plan) = std::sync::Arc::try_unwrap(self.plan)
        {
            use worker_budget::prelude::*;
            plan.functions.into_par_iter().for_each(drop);
        }
    }

    pub fn shared_plan(&self) -> std::sync::Arc<RegisterHomePlan> {
        std::sync::Arc::clone(&self.plan)
    }

    pub fn plan(&self) -> &RegisterHomePlan {
        &self.plan
    }

    /// The shared plan itself, for records that keep and compare it.
    pub fn plan_handle(&self) -> &std::sync::Arc<RegisterHomePlan> {
        &self.plan
    }
    receipt_accessor_rows!(ref AssignedRegisterHomes {
        receipt: RegisterHomeReceipt,
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegisterHomeError {
    RootMismatch,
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
        count: usize,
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
    NoCompatibleHome {
        function: usize,
        register: u32,
    },
    UnsupportedTiedTopology {
        function: usize,
        instruction: u32,
    },
    UnsupportedEdgeTransfer {
        function: usize,
        edge: u64,
    },
    TiedRegistersInterfere {
        function: usize,
        lower: u32,
        higher: u32,
    },
    NoCommonTiedComponent {
        function: usize,
        leader: u32,
        member_count: usize,
    },
}

impl RegisterHomeError {
    pub(crate) const fn admits_runtime_recovery(&self) -> bool {
        matches!(
            self,
            Self::NoCompatibleHome { .. }
                | Self::NoCommonCandidate { .. }
                | Self::UnresolvedEntryTransitions { .. }
        )
    }
}

failed_display!(
    RegisterHomeError,
    "Terminal register-home assignment failed"
);
