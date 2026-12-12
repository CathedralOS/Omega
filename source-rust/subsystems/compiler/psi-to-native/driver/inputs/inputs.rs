//! Gather the inputs needed by the body and runtime drivers. Stage 01 selects
//! the root execution. Entry memory, requested installation assumptions
//! and completed scalar values are checked against the retained publication and target.

pub(crate) mod components;
pub(crate) mod published_application;
pub(crate) mod scalars;

use super::request::NativeCompileRequest;
use diagnostics::Diagnostic;
use installation_conditions::InstallationEnvironmentAssumption;
use target_bound_program::PreparedNativeExecution;
use target_bound_proposal::{RetainedTerminalArtifact, TerminalNativeRealizationProposal};

pub(crate) struct PreparedNativeCompilation<'input> {
    pub(crate) retained: &'input RetainedTerminalArtifact,
    pub(crate) request: NativeCompileRequest<'input>,
    pub(crate) execution: PreparedNativeExecution,
    pub(crate) private_entry_ram: Vec<psi_entry_memory::CheckedPrivateEntryRamRecipe>,
    pub(crate) scalars: Option<psi_scalar_applications::AdmittedScalarApplications>,
}

pub(crate) struct CheckedTargetInputs {
    execution: PreparedNativeExecution,
    scalars: Option<psi_scalar_applications::AdmittedScalarApplications>,
}

/// A selected entry determines which providers and layout-dependent constants it uses.
pub(crate) fn check_target_inputs(
    retained: &RetainedTerminalArtifact,
    receipts: &mut Vec<provider_realization::scalar_applications::EvaluationReceipt>,
) -> Result<CheckedTargetInputs, Vec<Diagnostic>> {
    let proposal = retained.native_realization_proposal();
    let execution =
        provider_realization::bind(provider_realization::ProgramExecutionPreparation {
            proposal,
            authorization: retained.authorization(),
        })?;
    let scalars = scalars::complete(
        retained.shared_artifact(),
        proposal,
        execution.scope().reach().scalar_application_demand(),
        receipts,
    )?;
    Ok(CheckedTargetInputs { execution, scalars })
}

pub(crate) fn prepare<'input>(
    retained: &'input RetainedTerminalArtifact,
    request: NativeCompileRequest<'input>,
) -> Result<PreparedNativeCompilation<'input>, Vec<Diagnostic>> {
    let artifact = retained.shared_artifact();
    let proposal = retained.native_realization_proposal();
    validate_installation_environment_inputs(artifact, proposal, request.installation_assumptions)?;
    let CheckedTargetInputs { execution, scalars } =
        check_target_inputs(retained, request.scalar_receipts)?;
    let entry = proposal.scope_source().root().semantic_entry();
    let mut recipes = Vec::with_capacity(request.private_entry_ram.len());
    for initializer in request.private_entry_ram {
        let row = artifact
            .semantic_module()
            .access
            .access_view_inputs
            .iter()
            .find(|row| row.machine == entry && row.position == initializer.position)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "private entry RAM initializer answers no declared entry position",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PrivateEntryRamInvalid),
                ]
            })?;
        let recipe = psi_entry_memory::admit_private_entry_ram(
            artifact.view(),
            execution.scope().reach().layouts(),
            entry,
            &psi_entry_memory::PrivateEntryRamRecipe {
                input: row.clone(),
                contents: initializer.contents.clone(),
            },
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PrivateEntryRamInvalid),
            ]
        })?;
        recipes.push(recipe);
    }
    Ok(PreparedNativeCompilation {
        retained,
        request,
        execution,
        private_entry_ram: recipes,
        scalars,
    })
}

fn validate_installation_environment_inputs(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    proposal: &TerminalNativeRealizationProposal,
    assumptions: &[InstallationEnvironmentAssumption],
) -> Result<(), Vec<Diagnostic>> {
    if assumptions.is_empty() {
        return Ok(());
    }
    let fail = |reason: &str| {
        vec![
            Diagnostic::error(format!("installation environment assumption: {reason}"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::InstallationAssumptionInvalid),
        ]
    };
    let artifact_identity = artifact.view().identity();
    let target_profile = proposal.target_profile();
    let entry = proposal.scope_source().root().semantic_entry();
    let callbacks = &proposal.occurrences().callbacks;
    let interrupt_registrations = &artifact
        .semantic_module()
        .interfaces
        .installed_interrupt_registrations;
    let mut bootstrap: Vec<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
    )> = Vec::new();
    let mut delivery: Vec<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
    )> = Vec::new();
    for assumption in assumptions {
        assumption.validate_description().map_err(fail)?;
        if assumption.psi() != artifact_identity || assumption.profile() != target_profile {
            return Err(fail("program or target differs from the reviewed interval"));
        }
        if assumption.entry() != entry
            && !callbacks
                .iter()
                .any(|row| row.callback_thunk_artifact().entry() == assumption.entry())
        {
            return Err(fail(
                "entry is neither the selected program entry nor an advertised private entry",
            ));
        }
        if !interrupt_registrations
            .iter()
            .any(|row| row.operation == assumption.installation())
        {
            return Err(fail("interval names no retained interrupt installation"));
        }
        let operations = match assumption {
            InstallationEnvironmentAssumption::Bootstrap(_) => &mut bootstrap,
            InstallationEnvironmentAssumption::InterruptDelivery(_) => &mut delivery,
        };
        let key = (assumption.entry(), assumption.installation());
        match operations.binary_search(&key) {
            Ok(_) => {
                return Err(fail("installation repeats one kind of platform assumption"));
            }
            Err(pos) => operations.insert(pos, key),
        }
    }
    Ok(())
}
