// PreparedAllocationSession allocates and frames each optimized function.
// After workers join, the session publishes the physical program and any
// retained allocation and machine evidence needed for independent audits.

//! Internal frame planning and physical projection modules are private:
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::frame_protocol::PlannedTargetFrameProtocols;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::boundary_settlements;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::call_origins;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::foreign_call_plans;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::image_origins;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::instruction_roster;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::internal_call_plans;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::physical_facts;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::stack_demand;
//! ```

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "src/register_mask.rs"]
mod register_mask;

#[macro_use]
extern crate selected_instruction_analyses;

#[path = "src/spill_cost.rs"]
mod spill_cost;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameRecipeOrigin(());

#[path = "src/allocation/mod.rs"]
mod allocation;
#[path = "src/frame_planning/assembly_returns.rs"]
mod assembly_returns;
#[path = "src/frame_planning/body_cpu.rs"]
pub mod body_cpu;
#[path = "src/frame_planning/origins/boundary_settlements/boundary_settlements.rs"]
mod boundary_settlements;
#[path = "src/frame_planning/origins/call_origins/call_origins.rs"]
mod call_origins;
#[path = "src/frame_planning/foreign_call_plans/foreign_call_plans.rs"]
mod foreign_call_plans;
#[path = "src/frame_planning/frame_layout/frame_layout.rs"]
mod frame_layout;
#[path = "src/frame_planning/frame_protocol/frame_protocol.rs"]
mod frame_protocol;
#[path = "src/frame_planning/origins/image_origins.rs"]
mod image_origins;
#[path = "src/frame_planning/instruction_roster/mod.rs"]
mod instruction_roster;
#[path = "src/frame_planning/internal_call_plans/internal_call_plans.rs"]
mod internal_call_plans;
#[path = "src/frame_planning/physical_facts.rs"]
mod physical_facts;
#[path = "src/post_allocation/mod.rs"]
mod post_allocation;
#[path = "src/frame_planning/stack_demand/mod.rs"]
mod stack_demand;
#[path = "src/streaming.rs"]
pub mod streaming;

pub use allocation::{
    PostAllocationInvariantError, RetainedAllocation, verify_frame_layout_disjointness,
    verify_post_allocation_invariants, verify_spill_reload_not_clobbered,
};
pub use allocation::{ScalarHome, assign_scalar_homes, assign_scalar_homes_for_class};
pub use frame_layout::{Riscv64Frame, ScalarFrame, plan_riscv64_frame_extended, plan_scalar_frame};
pub use instruction_roster::SelectedInstructionRoster;
pub use post_allocation::{
    OptimizedPostAllocationMachinePipelineError, RetainedPostAllocationMachine,
};
pub use selected_instruction_analyses::live_ranges::compute::scalar::{
    ScalarBlock, ScalarInstruction,
};

use crate::allocation::{
    OptimizedFixedPrecoloredSegmentHomeCustodyError, OptimizedFixedViewCopyCustodyError,
    OptimizedRegisterHomeCustodyError, OptimizedSelectedReanalysisError,
};
use allocation::AllocationAdmissionError;

use frame_admission::frame_layout::{
    NonAuthoritativeCalleeSaveStorageError, TargetFrameLayoutError,
};
use frame_admission::frame_protocol::TargetFrameProtocolEncodingError;

use post_allocation_machine::PostAllocationMachineProgram;
use selected_instruction_analyses::{
    AllocationRecoveryRuleCatalogError, OptimizedAllocationLegalityCustodyError,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PhysicalFrameError {
    CalleeSaveStorage(NonAuthoritativeCalleeSaveStorageError),
    FrameLayout(TargetFrameLayoutError),
    FrameProtocol(TargetFrameProtocolEncodingError),
}
diagnostics::failed_display!(PhysicalFrameError, "physical frame planning failed");
impl std::error::Error for PhysicalFrameError {}

pub type PhysicalFrameProgram =
    physical_recipes::frame_protocol::PhysicalFrameProgram<FrameRecipeOrigin>;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AllocationTrafficMetrics {
    pub spill_stores: u32,
    pub spill_reloads: u32,
    pub register_copies: u32,
    pub total_instructions: u32,
}

impl AllocationTrafficMetrics {
    pub const fn total_spills(self) -> u32 {
        self.spill_stores.saturating_add(self.spill_reloads)
    }
}

/// Derive the physical-instruction emission facts committed for a framed body
/// before encoding.
pub struct PhysicalEmissionFactsCapture<'a> {
    pub frame: &'a PhysicalFrameProgram,
    pub installations: &'a installation_admission::PlannedInstallationResources,
    pub semantic: &'a target_vocabulary::publication::EmissionProgramFacts,
}

impl PhysicalEmissionFactsCapture<'_> {
    pub fn capture(self) -> Result<physical_program::PhysicalEmissionFacts, &'static str> {
        physical_facts::for_emission(self.frame, self.installations, self.semantic)
    }
}

/// Reconstruct and compare physical-instruction projections against retained
/// emission facts and published object records during explicit replay audits.
pub struct PhysicalEmissionFactsAudit<'a> {
    pub program: &'a PostAllocationMachineProgram,
    pub layout: &'a machine_code::TargetFrameLayoutPlan,
    pub semantic: &'a target_vocabulary::publication::EmissionProgramFacts,
    pub physical: &'a physical_program::PhysicalEmissionFacts,
    pub artifact_calls: &'a machine_code::call_origins::PhysicalCallOrigins,
    pub artifact_foreign: &'a machine_code::foreign_call_plans::PhysicalForeignCallPlans,
}

impl PhysicalEmissionFactsAudit<'_> {
    pub fn verify(self) -> Result<(), &'static str> {
        physical_facts::verify_emission_facts(
            self.program,
            self.layout,
            self.semantic,
            self.physical,
            self.artifact_calls,
            self.artifact_foreign,
        )
    }
}

/// Project physical call-graph stack demand rooted at an independent entry machine.
pub struct EntryStackProgramPlanning<'a> {
    pub frame: &'a PhysicalFrameProgram,
    pub entry: semantic_vocabulary::MachineId,
}

impl EntryStackProgramPlanning<'_> {
    pub fn plan(self) -> Result<machine_code::physical_stack::PhysicalStackProgram, &'static str> {
        stack_demand::plan_physical_stack_program_for_entry(self.frame, self.entry)
    }
}

/// Physical projection helpers exposed only for downstream emission unit tests.
#[cfg(feature = "test-support")]
pub mod test_support {
    pub use crate::image_origins::capture as capture_image_origins;
    pub use crate::physical_facts::port_writes_for_function;
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegisterAllocationError {
    RecoveryCatalog(AllocationRecoveryRuleCatalogError),
    FixedSegments(OptimizedFixedPrecoloredSegmentHomeCustodyError),
    FixedViewCopies(OptimizedFixedViewCopyCustodyError),
    FixedViewHomes(crate::allocation::OptimizedPostCopyRegisterHomeCustodyError),
    Reanalysis(OptimizedSelectedReanalysisError),
    Rematerialization(crate::allocation::OptimizedActiveResidentRematerializationError),
    RuntimeSpill(crate::allocation::RuntimeSpillAllocationError),
    Legality(OptimizedAllocationLegalityCustodyError),
    Homes(OptimizedRegisterHomeCustodyError),
    Admission(AllocationAdmissionError),
    PostAllocationMachine(OptimizedPostAllocationMachinePipelineError),
    Frame(PhysicalFrameError),
}

impl RegisterAllocationError {
    /// The selected optimization that this target has no implementation of, when that is
    /// why staging failed.
    pub fn unimplemented_optimization(&self) -> Option<optimization_core::Optimization> {
        match self {
            Self::PostAllocationMachine(error) => error.unimplemented_optimization(),
            Self::RecoveryCatalog(_)
            | Self::FixedSegments(_)
            | Self::FixedViewCopies(_)
            | Self::FixedViewHomes(_)
            | Self::Reanalysis(_)
            | Self::Rematerialization(_)
            | Self::RuntimeSpill(_)
            | Self::Legality(_)
            | Self::Homes(_)
            | Self::Admission(_)
            | Self::Frame(_) => None,
        }
    }
}

failed_display!(RegisterAllocationError, "register allocation failed");

/// Release thread-local register-allocation caches retained on this thread.
pub fn purge_thread_local_scratch() {
    allocation::purge_thread_local_scratch();
}
