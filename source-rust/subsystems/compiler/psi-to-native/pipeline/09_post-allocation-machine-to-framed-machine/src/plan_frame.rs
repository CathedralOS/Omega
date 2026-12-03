//! Plan callee-save storage, stack layout, and entry/exit protocols for
//! allocated machine instructions through [`plan_function_frame`].
//!
//! [`plan_function_frame`] is the single frame-planning entry point for stage 09.
//! Explicit projection requests ([`PhysicalEmissionFactsCapture`],
//! [`PhysicalEmissionFactsAudit`], and [`EntryStackProgramPlanning`]) expose the
//! physical-program facts consumed by stage 09's nested `entry-planning` crate
//! and independent published-object replay without exposing internal modules.
//!
//! Internal frame planning and physical projection modules are private:
//! ```compile_fail,E0603
//! use post_allocation_machine_to_framed_machine::frame_protocol::PlannedTargetFrameProtocols;
//! ```
//! ```compile_fail,E0603
//! use post_allocation_machine_to_framed_machine::boundary_settlements;
//! ```
//! ```compile_fail,E0603
//! use post_allocation_machine_to_framed_machine::call_origins;
//! ```
//! ```compile_fail,E0603
//! use post_allocation_machine_to_framed_machine::foreign_call_plans;
//! ```
//! ```compile_fail,E0603
//! use post_allocation_machine_to_framed_machine::image_origins;
//! ```
//! ```compile_fail,E0603
//! use post_allocation_machine_to_framed_machine::instruction_roster;
//! ```
//! ```compile_fail,E0603
//! use post_allocation_machine_to_framed_machine::internal_call_plans;
//! ```
//! ```compile_fail,E0603
//! use post_allocation_machine_to_framed_machine::physical_facts;
//! ```
//! ```compile_fail,E0603
//! use post_allocation_machine_to_framed_machine::stack_demand;
//! ```
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameRecipeOrigin(());

mod assembly_returns;
#[path = "origins/boundary_settlements/boundary_settlements.rs"]
mod boundary_settlements;
#[path = "origins/call_origins/call_origins.rs"]
mod call_origins;
#[path = "foreign_call_plans/foreign_call_plans.rs"]
mod foreign_call_plans;
#[path = "frame_layout/frame_layout.rs"]
mod frame_layout;
#[path = "frame_protocol/frame_protocol.rs"]
mod frame_protocol;
#[path = "origins/image_origins.rs"]
mod image_origins;
mod instruction_roster;
#[path = "internal_call_plans/internal_call_plans.rs"]
mod internal_call_plans;
mod physical_facts;
mod stack_demand;

pub use instruction_roster::SelectedInstructionRoster;

use frame_admission::frame_layout::{
    NonAuthoritativeCalleeSaveStorageError, NonAuthoritativeCalleeSaveStoragePolicy,
    TargetFrameLayoutError, TargetFrameLayoutPolicy,
};
use frame_admission::frame_protocol::TargetFrameProtocolEncodingError;
use frame_layout::{stage_non_authoritative_callee_save_storage, stage_target_frame_layout};
use frame_protocol::plan_target_frame_protocols;
use machine_code::TargetFrameProtocolEncodingPolicy;
use post_allocation_machine::PostAllocationMachineProgram;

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

pub struct FramedNativeBody {
    frame: PhysicalFrameProgram,
    facts: std::sync::Arc<physical_program::NativeBodyFacts>,
}

impl FramedNativeBody {
    pub fn into_frame_parts(
        self,
    ) -> (
        PhysicalFrameProgram,
        std::sync::Arc<physical_program::NativeBodyFacts>,
    ) {
        (self.frame, self.facts)
    }
}

/// Frame planning takes the machine body issued by post-allocation lowering.
///
/// ```compile_fail,E0308
/// fn bypass(bare: post_allocation_machine::PostAllocationMachineProgram) {
///     let _ = post_allocation_machine_to_framed_machine::plan_function_frame(bare);
/// }
/// ```
///
/// ```compile_fail,E0308
/// fn bypass_parts(parts: machine_body::MachineBodyParts) {
///     let _ = post_allocation_machine_to_framed_machine::plan_function_frame(parts);
/// }
/// ```
pub fn plan_function_frame(
    machine: machine_body::MachineBody,
) -> Result<FramedNativeBody, PhysicalFrameError> {
    let machine_body::MachineBodyParts { body, current } = machine.into_parts();
    let audit = body.retains_stage_inputs();
    let frame = frame_instructions(current, audit)?;
    Ok(FramedNativeBody { frame, facts: body })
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

/// `audit` is set when the body retains its stage inputs; only then does frame
/// admission replay the storage and layout derivations.
fn frame_instructions(
    program: PostAllocationMachineProgram,
    audit: bool,
) -> Result<PhysicalFrameProgram, PhysicalFrameError> {
    let environment = &program.environment;
    let requirements = &program.preservation;
    let budget = requirements.budget;
    let storage = stage_non_authoritative_callee_save_storage(
        requirements,
        environment,
        NonAuthoritativeCalleeSaveStoragePolicy::CanonicalTargetPreservationGroupsV1,
        budget,
        audit,
    )
    .map_err(PhysicalFrameError::CalleeSaveStorage)?;
    let layout = stage_target_frame_layout(
        &program.machine,
        requirements,
        &storage,
        environment,
        TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
        audit,
    )
    .map_err(PhysicalFrameError::FrameLayout)?;
    let protocols = plan_target_frame_protocols(
        &layout,
        environment,
        TargetFrameProtocolEncodingPolicy::CanonicalFixedFrameV1,
    )
    .map_err(PhysicalFrameError::FrameProtocol)?;
    Ok(PhysicalFrameProgram {
        instructions: program,
        storage: storage.into_plan(),
        frame: layout,
        protocols,
    })
}

/// Physical projection helpers exposed only for downstream emission unit tests.
#[cfg(feature = "test-support")]
pub mod test_support {
    pub use crate::image_origins::capture as capture_image_origins;
    pub use crate::physical_facts::port_writes_for_function;
}
