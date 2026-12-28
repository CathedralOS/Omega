// We join a function's exit contract against the layout, frame plan, frame
// protocol, and post-allocation publication that placement consumes.
// `checked_exits` produces the `WholeFunctionExitContract` for an
// `OptimizedMachineLayout`, validates its optimization receipts, and checks
// that every root identity (post-allocation manifest, phase selections,
// baseline roots, frame layout, and protocol) agrees before placement proceeds.
//
// During audit (`verify_frame_requirements`), we reconstruct and validate
// callee-saved storage and target frame geometry from independently derived
// `AllocatedCalleeSavedRequirements`, then re-validate the exit contract
// against the current layout.

use std::sync::Arc;

use machine_code::OptimizedMachineLayout;

use optimization_core::OptimizationExecutionPhase;
use register_homes::AllocatedCalleeSavedRequirements;

use crate::exit_contract::{
    WholeFunctionExitContract, WholeFunctionExitContractError, check_exits,
    validate_exit_record_for_current_layout,
};
use frame_admission::frame_layout::{
    TargetFrameLayoutPolicy, ValidatedTargetFrameLayout,
    validate_non_authoritative_callee_save_storage, validate_target_frame_demands,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FunctionRelativeOptimizationRealizationError {
    ExitContract(WholeFunctionExitContractError),
    CalleeSaveStorage(frame_admission::frame_layout::NonAuthoritativeCalleeSaveStorageError),
    FrameLayout(frame_admission::frame_layout::TargetFrameLayoutError),
    FrameProtocol(frame_admission::frame_protocol::TargetFrameProtocolEncodingError),
    RootMismatch,
}

diagnostics::failed_display!(
    FunctionRelativeOptimizationRealizationError,
    "function-relative optimization realization failed"
);

impl std::error::Error for FunctionRelativeOptimizationRealizationError {}

fn validate_frame_geometry(
    program: &machine_code::ResolvedMachineProgram,
    requirements: &AllocatedCalleeSavedRequirements,
) -> Result<ValidatedTargetFrameLayout, FunctionRelativeOptimizationRealizationError> {
    let environment = &program.context.environment;
    if program.frame.policy != TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1 {
        return Err(FunctionRelativeOptimizationRealizationError::RootMismatch);
    }
    let storage = validate_non_authoritative_callee_save_storage(
        requirements,
        environment,
        (*program.storage).clone(),
    )
    .map_err(FunctionRelativeOptimizationRealizationError::CalleeSaveStorage)?;
    let frame = validate_target_frame_demands(
        Arc::clone(&program.frame_demands),
        requirements,
        &storage,
        environment,
        (*program.frame).clone(),
    )
    .map_err(FunctionRelativeOptimizationRealizationError::FrameLayout)?;
    // Audit encoding checked each byte against this frame. Rejoin that plan
    // to the protocol placed here and the independently reconstructed layout.
    let protocol = &program.protocol;
    if !frame.has_plan(&program.frame)
        || !(Arc::ptr_eq(&protocol.frame_layout, &program.frame)
            || protocol.frame_layout == program.frame)
        || protocol.target != environment.target()
        || protocol.register_environment != environment.identity()
        || protocol.physical_register_model != environment.physical().identity()
    {
        return Err(FunctionRelativeOptimizationRealizationError::RootMismatch);
    }
    Ok(frame)
}

/// The exit record must describe the same frame and instructions that placement will write.
pub(super) fn checked_exits(
    layout: &OptimizedMachineLayout,
    retain: bool,
) -> Result<Option<WholeFunctionExitContract>, FunctionRelativeOptimizationRealizationError> {
    let function_exits = crate::exit_contract::function_exits(layout);
    let layout_custody = function_exits.custody;
    let exit_contract = check_exits(&function_exits, retain)
        .map_err(FunctionRelativeOptimizationRealizationError::ExitContract)?;
    let program = &layout.program;
    let machine = &program.context.machine;
    let encoding_machine = program.encoding.machine();
    let pre_layout_handle = machine_code::SelectedFormEncodingHandle::of(&program.encoding);
    let baseline_roots = &layout.baseline;
    let frame = &program.frame;
    let protocol = &program.protocol;
    let facts = &program.context.publication;
    let selections = facts.selections();
    layout
        .validate_receipts()
        .map_err(|_| FunctionRelativeOptimizationRealizationError::RootMismatch)?;
    let layout = layout.layout();
    let post_allocation = selections.for_phase(OptimizationExecutionPhase::PostAllocationMachine);
    let post = facts.record();
    let selected = &machine.selected;
    let post_allocation_run = program.context.phase;
    let (frame_matches, contract_roots_match) = match (retain, exit_contract.as_ref()) {
        (true, Some(contract)) => (
            matches!(
                &contract.frame,
                machine_code::WholeFunctionFrameDisposition::CanonicalFixedFrameV1 {
                    layout: exit_layout,
                    protocol: exit_protocol,
                } if (Arc::ptr_eq(exit_layout, frame) || exit_layout == frame)
                    && (Arc::ptr_eq(exit_protocol, protocol) || exit_protocol == protocol)
            ),
            contract.post_allocation_machine == machine.plan
                && contract.pre_layout == pre_layout_handle
                && Arc::ptr_eq(&contract.resolved_layout, &program.layout)
                && contract.layout_custody == layout_custody,
        ),
        (false, None) => (true, true),
        (true, None) | (false, Some(_)) => {
            return Err(FunctionRelativeOptimizationRealizationError::RootMismatch);
        }
    };
    if post_allocation_run.complete_selection() != selections.identity()
        || post_allocation_run.phase_selections() != post_allocation.identity()
        || post.selected != *selected
        || machine.post_allocation_manifest != *post
        || *encoding_machine != machine.plan
        || baseline_roots.machine != machine.plan
        || baseline_roots.pre_layout != pre_layout_handle
        || *layout.machine() != machine.plan
        || *layout.pre_layout() != pre_layout_handle
        || frame.post_allocation_machine != machine.plan
        || !(Arc::ptr_eq(&protocol.frame_layout, frame) || protocol.frame_layout == *frame)
        || !contract_roots_match
        || !frame_matches
    {
        return Err(FunctionRelativeOptimizationRealizationError::RootMismatch);
    }

    Ok(exit_contract)
}

pub(super) fn verify_frame_requirements(
    layout: &OptimizedMachineLayout,
    exits: &WholeFunctionExitContract,
    requirements: &AllocatedCalleeSavedRequirements,
) -> Result<(), FunctionRelativeOptimizationRealizationError> {
    let program = &layout.program;
    let frame = validate_frame_geometry(program, requirements)?;
    validate_exit_record_for_current_layout(
        crate::exit_contract::function_exits(layout),
        Some((&frame, &program.protocol)),
        exits,
    )
    .map_err(FunctionRelativeOptimizationRealizationError::ExitContract)
}
