//! Plan callee-save storage, stack layout, and entry/exit protocols for
//! allocated machine instructions through [`plan_function_frame`].
//!
//! [`plan_function_frame`] is the single frame-planning entry point for stage 09.
//! The remaining public projection modules (`boundary_settlements`,
//! `call_origins`, `foreign_call_plans`, `image_origins`, `instruction_roster`,
//! `internal_call_plans`, `physical_facts`, and `stack_demand`) capture
//! physical-program facts consumed by stage 09's nested `entry-planning` crate
//! and independent published-object replay.
//!
//! Internal frame planning modules are not part of stage 09's public surface:
//! ```compile_fail,E0603
//! use post_allocation_machine_to_framed_machine::frame_protocol::PlannedTargetFrameProtocols;
//! ```
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameRecipeOrigin(());

mod assembly_returns;
mod frame_layout;
mod frame_protocol;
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

pub mod boundary_settlements;
pub mod call_origins;
pub mod foreign_call_plans;
pub mod image_origins;
pub mod instruction_roster;
pub mod internal_call_plans;
pub mod physical_facts;
pub mod stack_demand;
