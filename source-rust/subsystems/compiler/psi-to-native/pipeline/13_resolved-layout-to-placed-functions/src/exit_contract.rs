/*
We construct whole-function exit contracts from the current machine layout, checking ABI preservation, stack disposition and exit effects while recording their evidence. The producer joins exact input identities and computes the contract once; it does not replay layout stages or the record it just produced.

Artifact validation calls `validate_exit_record_for_current_layout` after separately validating the layout and optimization. That path checks the stored contract independently, including callee-saved and link-register effects, returns, process exits and authored crashes. Original-input correspondence is checked separately from these current-output obligations.
*/

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use machine_code::FunctionFragmentControlProvenance as Control;
pub(crate) use machine_code::WholeFunctionExitContract;
use machine_code::exit_requirements::{
    EncodedExitRequirements, ExitInstructionDisposition, ExitInstructionEncoding,
    ExitInstructionForm, ExitRowRequirements, ExitSourceRequirements, NonReturnRequirements,
    ProcessExitRequirements, TrapRequirements,
};
use machine_code::fragment_origins::FragmentOrigins;
use machine_code::{ResolvedMachineLayout, ResolvedSelectedFormRow};
use machine_code::{
    WholeFunctionEntryAssumption, WholeFunctionExitEvidence, WholeFunctionExitLayoutCustody,
    WholeFunctionExitPolicy, WholeFunctionFrameDisposition, WholeFunctionHardeningPolicy,
    WholeFunctionReturnEvidence, WholeFunctionReturnMechanism,
};

use register_environment::{FrameAbiPreservationConvention, TargetExitAbi};
use register_model::{
    PreservationConvention, RegisterUnitId, RegisterViewId, ValidatedPhysicalRegisterModel,
};
use selected_instructions::{
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, SelectedBlockId, SelectedCallTarget,
    SelectedInstructionId,
};
use semantic_vocabulary::{EdgeId, MachineId};
use target::{Architecture, NativeTarget};

use frame_admission::frame_layout::{
    FunctionTargetFrameLayout, ReturnAddressFrameCustody, ValidatedTargetFrameLayout,
};
use machine_code::TargetFrameProtocolEncodingPlan;

pub(crate) use machine_code::exit_requirements::WholeFunctionExitContractError;
#[derive(Clone, Copy)]
enum EntryAssumptionKind {
    ActivationStack,
    LinkRegister,
}

struct ValidationInputs<'a> {
    selected: &'a FragmentOrigins,
    machine: &'a machine_code::frame_demands::MachineFrameDemands,
    exits: &'a EncodedExitRequirements,
    physical: &'a ValidatedPhysicalRegisterModel,
    layout: &'a Arc<ResolvedMachineLayout>,
    frame: Option<(
        &'a ValidatedTargetFrameLayout,
        &'a Arc<TargetFrameProtocolEncodingPlan>,
    )>,
    contract: &'a WholeFunctionExitContract,
}

struct ValidationContext {
    stack_pointer: RegisterViewId,
    link_register: Option<RegisterViewId>,
    stack_units: BTreeSet<RegisterUnitId>,
    link_units: BTreeSet<RegisterUnitId>,
    callee_saved: BTreeSet<RegisterUnitId>,
}

/// The ABI exit checks read the admitted obligations, frame and resolved offsets.
pub(super) struct FunctionExitLayout<'a> {
    pub exit_requirements: &'a machine_code::exit_requirements::EncodedExitRequirements,
    pub fragment_origins: &'a machine_code::fragment_origins::FragmentOrigins,
    pub frame_demands: &'a machine_code::frame_demands::MachineFrameDemands,
    pub physical: &'a register_model::ValidatedPhysicalRegisterModel,
    pub layout: &'a std::sync::Arc<machine_code::ResolvedMachineLayout>,
    pub frame: &'a std::sync::Arc<machine_code::TargetFrameLayoutPlan>,
    pub protocol: &'a std::sync::Arc<machine_code::TargetFrameProtocolEncodingPlan>,
    pub custody: machine_code::WholeFunctionExitLayoutCustody,
}

pub(super) fn function_exits(
    layout: &machine_code::OptimizedMachineLayout,
) -> FunctionExitLayout<'_> {
    let program = &layout.program;
    let custody = match layout.relaxation.as_deref().map(|issued| issued.policy()) {
        Some(
            machine_code::layout::X86BranchRelaxationPolicy::X86RelaxConditionalBranchesToRel8V1,
        ) => WholeFunctionExitLayoutCustody::X86RelaxConditionalBranchesToRel8V1,
        None => machine_code::WholeFunctionExitLayoutCustody::BaselineNearLayoutV1,
    };
    FunctionExitLayout {
        exit_requirements: &program.exit_requirements,
        fragment_origins: &program.fragment_origins,
        frame_demands: &program.frame_demands,
        physical: program.context.physical(),
        layout: &program.layout,
        frame: &program.frame,
        protocol: &program.protocol,
        custody,
    }
}

pub(crate) fn validate_exit_record_for_current_layout(
    program: FunctionExitLayout<'_>,
    frame: Option<(
        &ValidatedTargetFrameLayout,
        &Arc<TargetFrameProtocolEncodingPlan>,
    )>,
    contract: &WholeFunctionExitContract,
) -> Result<(), WholeFunctionExitContractError> {
    let custody = program.custody;
    let inputs = ValidationInputs {
        selected: program.fragment_origins,
        machine: program.frame_demands,
        exits: program.exit_requirements,
        physical: program.physical,
        layout: program.layout,
        frame,
        contract,
    };
    let context = check_validation_context(&inputs, custody)?;
    check_ordinary_exit_roster(&inputs, &context)
}

mod instructions;
mod produce;
mod validate;

pub(crate) use produce::check_exits;
use validate::{check_ordinary_exit_roster, check_validation_context};

#[cfg(test)]
mod tests;
