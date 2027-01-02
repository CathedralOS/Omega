// We apply target frame prologues and epilogues as instruction rows are emitted
// (`writer::FrameWriter`), then align x86-64 loop headers and widen displaced
// conditional branches to a fixed point before patching branch bytes
// (`branch_patching::patch_branches`).
//
// Independent validation (`validate_function_fragment_frame_application`)
// re-checks callee-saved frame requirements and resolved fragments, replays any
// active PGO block layout and post-allocation peephole passes on the unframed
// rows, verifies branch widths, fallthroughs, shifted fixups, and prologue/epilogue
// byte spans, and confirms the captured `PlacedBodyEvidence` matches bit-for-bit.

// Unit tests live in `tests.rs` (plus data-structure tests in `branch_patching.rs`).

use crate::fragment_emission::ResolvedFragmentEmissionError as FunctionFragmentEmissionError;
use crate::fragment_emission::validate_resolved_function_fragments;
use crate::function_realization::{self, FunctionRelativeOptimizationRealizationError};
use crate::relative_branches::{
    self, FrameBranchOrigin, FunctionFrameBranchOrigins, RelativeBranchError, validate_branch_row,
};
use machine_code::{
    EncodedControlIndex, FunctionFragment, FunctionFragmentControlProvenance,
    FunctionFragmentEmissionPlan, FunctionFragmentInstructionSpan,
    FunctionFragmentInternalMachineFixup, ResolvedBranchEvidence,
    ResolvedConditionalBranchEvidence,
};
use machine_code::{
    FunctionAppliedFrameEpilogue, FunctionAppliedFrameProtocol, FunctionFragmentFrameApplication,
};
use machine_code::{FunctionTargetFrameProtocolEncoding, TargetFrameProtocolEncodingPlan};
use published_object::placed_body::issuer::PLACER;
use published_object::placed_body::{PlacedBodyEvidence, RetainedFrameApplication};
use selected_instructions::{MachineAlternativeKey, SelectedBlockId, SelectedInstructionId};
use semantic_vocabulary::MachineId;
use std::sync::Arc;
use target::Architecture;

/// The text section check already verified the issued requirements. Compare
/// the same layout and exits with the auditor's independently derived set.
pub fn verify_reconstructed_frame_requirements(
    retained: &RetainedFrameApplication,
    requirements: &register_homes::AllocatedCalleeSavedRequirements,
) -> Result<(), FunctionRelativeOptimizationRealizationError> {
    function_realization::verify_frame_requirements(
        retained.relaxed_layout(),
        retained.exits(),
        requirements,
    )
}

pub(crate) fn validate_function_fragment_frame_application(
    staged: &RetainedFrameApplication,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    use FunctionFragmentFrameApplicationError::{ArtifactMismatch, Realization, Source};
    let program = staged.program();
    function_realization::verify_frame_requirements(
        staged.relaxed_layout(),
        staged.exits(),
        &program.context.preservation,
    )
    .map_err(Realization)?;
    validate_resolved_function_fragments(program, staged.unframed()).map_err(Source)?;
    let selections = program.context.publication.selections();
    let run_pgo_layout = selections.contains(optimization_core::Optimization::PgoBlockLayout);
    let run_post_alloc_peephole =
        selections.contains(optimization_core::Optimization::PostAllocPeephole);
    let run_ipra =
        selections.contains(optimization_core::Optimization::InterproceduralRegisterAllocation);
    let mut secret_machines: Vec<semantic_vocabulary::MachineId> = program
        .source
        .selected
        .functions
        .iter()
        .filter(|function| {
            function.payloads.has_secret_registers() || function.has_explicit_aarch64_timing_ops()
        })
        .map(|function| function.machine)
        .collect();
    secret_machines.sort_unstable();
    // Use the replayed rows for installed branch checks too. Post-allocation
    // can change both the physical destination and the width of a jump.
    let branches = validate_frame_protocol_application(
        staged.unframed(),
        &program.protocol,
        &program.control_alternatives,
        FrameProtocolValidationOptions {
            frame_plan: Some(&program.frame),
            contracts: Some(&program.context.contracts),
            secret_machines: &secret_machines,
            run_pgo_layout,
            run_post_alloc_peephole,
            run_ipra,
            adjacent_tails: crate::text_placement::allows_adjacent_tails(program),
        },
        staged.application(),
    )?;
    let expected = prepare_placed_body_evidence(program)(
        &staged.placed_body().code().frame_application,
        &branches,
        staged.placed_body().has_installed_branch_checks(),
    );
    if *staged.placed_body().as_ref() != expected {
        return Err(ArtifactMismatch);
    }
    Ok(())
}

/// Project the readback before consuming the selected roster. The returned
/// finisher owns only evidence required by publication.
pub(super) fn prepare_placed_body_evidence(
    program: &machine_code::ResolvedMachineProgram,
) -> impl FnOnce(
    &Arc<FunctionFragmentFrameApplication>,
    &[FunctionFrameBranchOrigins],
    bool,
) -> PlacedBodyEvidence
+ use<> {
    let bindings = program.bindings.clone();
    let environment = program.context.environment.clone();
    let instruction_effects = machine_code::placed_body::PlacedInstructionEffectsTable::from_source(
        &program.encoding,
        &program.source.functions,
    );
    let layout = Arc::clone(&program.layout);
    let frame = Arc::clone(&program.frame);
    let protocol = Arc::clone(&program.protocol);
    let allocation = Arc::clone(&program.context.publication);
    move |application, branches, check_installed_branches| {
        let installed_branches = check_installed_branches.then(|| {
            relative_branches::validate_all_published_relative_branches(
                &application.fragments,
                branches,
            )
        });
        PlacedBodyEvidence::from_placement(
            PLACER,
            bindings,
            Arc::new(machine_code::placed_body::NativeBodyReadback {
                environment,
                instruction_effects,
                layout,
                frame,
                protocol,
                frame_application: Arc::clone(application),
                allocation,
            }),
            installed_branches,
        )
    }
}

#[cfg(test)]
pub(super) fn prepare_branch_origins(
    fragments: &FunctionFragmentEmissionPlan,
    controls: &[EncodedControlIndex],
    run_pgo_layout: bool,
) -> Result<Vec<FunctionFrameBranchOrigins>, FunctionFragmentFrameApplicationError> {
    if fragments.functions.len() != controls.len() {
        return Err(FunctionFragmentFrameApplicationError::FunctionRosterMismatch);
    }
    let pgo_profile = crate::pgo_layout::PgoProfile::empty();
    fragments
        .functions
        .iter()
        .zip(controls)
        .map(|(function, controls)| {
            if run_pgo_layout {
                let (reordered, resolved_controls) = crate::pgo_layout::replay_reordered_source(
                    function,
                    fragments.target.architecture,
                    controls,
                    &pgo_profile,
                )?;
                Ok(branch_origins(&reordered, &resolved_controls))
            } else {
                let resolved_controls = crate::pgo_layout::ResolvedControls::unchanged(controls);
                Ok(branch_origins(function, &resolved_controls))
            }
        })
        .collect()
}

pub(super) fn branch_origins(
    function: &FunctionFragment,
    controls: &crate::pgo_layout::ResolvedControls<'_>,
) -> FunctionFrameBranchOrigins {
    FunctionFrameBranchOrigins {
        machine: function.machine,
        controls: controls.to_owned_clone(),
        branches: function
            .instructions()
            .filter_map(|row| {
                row.branch.as_deref().map(|branch| FrameBranchOrigin {
                    instruction: row.instruction,
                    branch: branch.clone(),
                    elided: row.bytes.is_empty(),
                })
            })
            .collect(),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FunctionFragmentFrameApplicationError {
    Source(FunctionFragmentEmissionError),
    Realization(FunctionRelativeOptimizationRealizationError),
    RootMismatch,
    FunctionRosterMismatch,
    MissingFunction(MachineId),
    InvalidProtocolSpan(MachineId),
    UnsupportedFramedControl(MachineId),
    MissingFinalReturn(MachineId),
    SourceShapeMismatch(MachineId),
    MissingTargetBlock(SelectedBlockId),
    BranchFallthroughMismatch(SelectedInstructionId),
    BranchEffectsMismatch(SelectedInstructionId),
    BranchEncoding(SelectedInstructionId, machine_code::BranchPatchError),
    BranchBytes(SelectedInstructionId),
    OffsetOverflow,
    ArtifactMismatch,
}

diagnostics::failed_display!(
    FunctionFragmentFrameApplicationError,
    "function-fragment frame application failed"
);

impl std::error::Error for FunctionFragmentFrameApplicationError {}

impl From<RelativeBranchError> for FunctionFragmentFrameApplicationError {
    fn from(error: RelativeBranchError) -> Self {
        use RelativeBranchError as Source;
        match error {
            Source::MissingFunction(machine) => Self::MissingFunction(machine),
            Source::SourceShapeMismatch(machine) => Self::SourceShapeMismatch(machine),
            Source::MissingTargetBlock(block) => Self::MissingTargetBlock(block),
            Source::BranchFallthroughMismatch(instruction) => {
                Self::BranchFallthroughMismatch(instruction)
            }
            Source::BranchEffectsMismatch(instruction) => Self::BranchEffectsMismatch(instruction),
            Source::BranchBytes(instruction) => Self::BranchBytes(instruction),
            Source::OffsetOverflow => Self::OffsetOverflow,
            Source::ArtifactMismatch => Self::ArtifactMismatch,
        }
    }
}

mod branch_patching;
mod validate;
mod writer;

use branch_patching::required_widening;
pub(crate) use branch_patching::{BranchPatchScratch, patch_branches, patch_branches_with_scratch};
use validate::advance;
#[cfg(test)]
pub(crate) use validate::unique_protocol;
pub(crate) use validate::{FrameProtocolValidationOptions, validate_frame_protocol_application};
pub(crate) use writer::{Aarch64DitForeignCallWrap, FrameWriter};
use writer::{shift_fixup, shift_foreign_fixup, shift_row_fixups};

#[cfg(test)]
mod tests;
