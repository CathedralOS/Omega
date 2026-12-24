// Support module for `driver`: defines the per-invocation compile request,
// baseline optimizer work budget, and image-emission request settlement.

use diagnostics::Diagnostic;
use optimization_core::OptimizationWorkBudget;
use provider_admission::{TerminalAuthorityPermissionPolicy, TerminalAuthorityPolicy};
use target::ExecutableImageEmissionRequest;
use target_bound_proposal::TerminalNativeRealizationProposal;

/// Per-pass traversal and validation ceilings for the reference extent (2^16 units).
pub(crate) fn native_optimization_budget() -> OptimizationWorkBudget {
    OptimizationWorkBudget::new(1_000_000, 100_000, 64_000_000, 100_000, 1_000_000)
        .expect("compiler baseline optimizer ceilings are nonzero")
}

pub(crate) struct NativeCompileRequest<'request> {
    pub(crate) policy_source: super::inputs::published_application::ProductPolicySource, // Gates unsafe native-borrow emission on saved Psi.
    pub(crate) suppliers: &'request super::inputs::components::VerifiedSuppliers, // Sorted by `PackageKeyIdentity` for binary search.
    /// Retain original stage inputs for explicitly requested correspondence audits.
    pub retain_native_stage_inputs: bool,
    pub private_entry_ram: &'request [psi_entry_memory::PrivateEntryRamInitialization],
    pub installation_assumptions:
        &'request [installation_conditions::InstallationEnvironmentAssumption],
    pub isolated_execution_grant: Option<&'request provider_admission::IsolatedExecutionGrant>,
    pub terminal_authority_policy: TerminalAuthorityPolicy,
    pub accepted_package_terminal_authority_permission_policy: TerminalAuthorityPermissionPolicy,
    pub terminal_authority_permission_policy: Option<TerminalAuthorityPermissionPolicy>,
    pub image_request: ExecutableImageEmissionRequest,
    pub scalar_receipts:
        &'request mut Vec<provider_realization::scalar_applications::EvaluationReceipt>, // Accumulates scalar evaluation receipts across root and components.
}

pub(crate) fn image_request(
    proposal: &TerminalNativeRealizationProposal,
) -> Result<ExecutableImageEmissionRequest, Vec<Diagnostic>> {
    let application = proposal.application();
    if let Some(shared) = application.foreign_shared_library.as_ref() {
        return Ok(ExecutableImageEmissionRequest::foreign_shared_library(
            shared.clone(),
        ));
    }
    let mut image = ExecutableImageEmissionRequest::direct(application.subsystem);
    image
        .settle_application_metadata(
            proposal.native_target(),
            application.intent,
            application.subsystem,
            application.identifier.as_ref(),
        )
        .map_err(|error| {
            use target::ImageApplicationMetadataError;
            diagnostics::error_in_context(
                "Terminal native proposal",
                match error {
                    ImageApplicationMetadataError::SubsystemMismatch =>
                        "image request subsystem differs from the retained build subsystem",
                    ImageApplicationMetadataError::IdentifierMismatch =>
                        "image request code signature identifier differs from the retained build identifier",
                    ImageApplicationMetadataError::MissingGuiIdentifier =>
                        "signed macOS GUI image emission requires the retained build identifier",
                },
            )
        })?;
    if proposal
        .target_profile()
        .macho_platform()
        .is_some_and(target::MachoPlatform::is_ios)
        && image.code_signature_identifier().is_none()
    {
        return Err(diagnostics::error_in_context(
            "Terminal native proposal",
            "iOS application emission requires a code signature identifier",
        ));
    }
    Ok(image)
}
