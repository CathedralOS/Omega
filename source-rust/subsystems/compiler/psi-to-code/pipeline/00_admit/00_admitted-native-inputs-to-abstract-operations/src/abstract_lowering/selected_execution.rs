//! Lower the selected root or callable to abstract operations.

// Support module for `abstract_lowering`: thin orchestration wrappers that build a checked `NativeExecutionSelection` from a `TerminalNativeRealizationProposal`, prepare and lower the scope, and bind selected provider coordinates.

use diagnostics::Diagnostic;
use target_bound_program::{BoundNativeCallable, PreparedNativeExecution};
use target_bound_proposal::TerminalNativeRealizationProposal;

/// Lower one independently bound callable to abstract operations.
pub(crate) fn lower_native_callable(
    callable: BoundNativeCallable<'_, TerminalNativeRealizationProposal>,
    scalar_applications: Option<crate::abstract_lowering::NativeScalarApplications<'_>>,
) -> Result<
    (
        crate::abstract_lowering::VerifiedNativeArtifactInput,
        boundary_applications::TerminalBoundaryApplicationCoverage,
    ),
    Vec<Diagnostic>,
> {
    let (proposal, execution, artifact, entry, checked_scope, coverage) = callable.into_parts();
    let post_terminal = proposal
        .post_terminal_optimizations()
        .selections()
        .selections();
    let fuse_loops = post_terminal.contains(optimization_core::Optimization::LoopFusion);
    let hoist_loop_lengths =
        post_terminal.contains(optimization_core::Optimization::LoopLengthHoisting);
    let selection = crate::abstract_lowering::NativeExecutionSelection::checked(
        &checked_scope,
        &proposal.providers().selection,
        proposal.providers().x86_features,
        proposal.providers().x86_disabled_features,
        proposal.providers().aarch64_features,
        proposal.providers().aarch64_disabled_features,
        fuse_loops,
        hoist_loop_lengths,
        scalar_applications,
    );
    let scope = crate::abstract_lowering::selected_input::NativeScopePreparation::prepare(
        execution.authorization(),
        proposal.target_profile(),
        entry,
        &selection,
    )
    .map_err(crate::abstract_lowering::admit_providers::artifact_lowering_error)?;
    let input = scope
        .lower::<optimization_core::function_ranges::SingleRange>(
            &[],
            checked_scope.local_adapters(),
            execution.authorization().artifact().encoded_evidence(),
        )
        .map_err(crate::abstract_lowering::admit_providers::artifact_lowering_error)?;
    let input = input
        .bind_selected_provider_coordinates(artifact, execution.selection())
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
            ]
        })?;
    Ok((input, coverage))
}

/// Lower one prepared native execution to the abstract program in a single
/// pass. The execution scope, its provider demand and the scalar values it
/// reads are all settled before Omega 00 starts, so this stage runs once,
/// front to back, with no caller work between preparing and lowering.
pub fn lower_native_execution<Workers: optimization_core::function_ranges::FunctionRanges>(
    proposal: &TerminalNativeRealizationProposal,
    execution: &PreparedNativeExecution,
    private_entry_ram: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
    scalar_applications: Option<crate::abstract_lowering::NativeScalarApplications<'_>>,
) -> Result<crate::abstract_lowering::VerifiedNativeArtifactInput, Vec<Diagnostic>> {
    let authorization = execution.authorization();
    let artifact = authorization.artifact();
    let checked = execution.scope();
    checked.require_source(proposal.scope_source())?;
    let post_terminal = proposal
        .post_terminal_optimizations()
        .selections()
        .selections();
    let fuse_loops = post_terminal.contains(optimization_core::Optimization::LoopFusion);
    let hoist_loop_lengths =
        post_terminal.contains(optimization_core::Optimization::LoopLengthHoisting);
    let selection = crate::abstract_lowering::NativeExecutionSelection::checked(
        checked,
        &proposal.providers().selection,
        proposal.providers().x86_features,
        proposal.providers().x86_disabled_features,
        proposal.providers().aarch64_features,
        proposal.providers().aarch64_disabled_features,
        fuse_loops,
        hoist_loop_lengths,
        scalar_applications,
    );
    let scope = crate::abstract_lowering::selected_input::NativeScopePreparation::prepare(
        authorization,
        proposal.target_profile(),
        terminal_psi::TargetMachineCallable::Machine(checked.reach().entry()),
        &selection,
    )
    .map_err(crate::abstract_lowering::admit_providers::artifact_lowering_error)?;
    let input = scope
        .lower_with_private_entry_ram::<Workers>(
            private_entry_ram,
            execution.local_adapters(),
            execution.authorization().artifact().encoded_evidence(),
        )
        .map_err(crate::abstract_lowering::admit_providers::artifact_lowering_error)?;
    input
        .bind_selected_provider_coordinates(artifact, execution.selection())
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
            ]
        })
}
