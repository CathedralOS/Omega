//! Complete the scalar applications read by the target execution selected in stage 01.
// Support module for `driver::inputs`: delegates target-dependent scalar
// evaluation and condition checking to `provider_realization::scalar_applications`.

use diagnostics::Diagnostic;
use provider_realization::scalar_applications::EvaluationReceipt;
use psi_scalar_applications::AdmittedScalarApplications;
use target_bound_proposal::TerminalNativeRealizationProposal;

pub(crate) fn complete(
    artifact: &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    proposal: &TerminalNativeRealizationProposal,
    demand: &[semantic_vocabulary::ScalarApplicationId],
    receipts: &mut Vec<EvaluationReceipt>,
) -> Result<Option<AdmittedScalarApplications>, Vec<Diagnostic>> {
    // Scalar conditions must be discharged even when no reachable code reads a scalar.
    let conditions = &artifact
        .semantic_module()
        .scalars
        .scalar_applications
        .conditions;
    if demand.is_empty() && conditions.is_empty() {
        return Ok(None);
    }
    provider_realization::scalar_applications::complete(
        artifact,
        proposal.target_profile().target_name(),
        demand,
        proposal.target_provider_proposals(),
        proposal.x86_scalar_fma(),
        receipts,
    )
    .map(Some)
    .map_err(|reason| {
        vec![
            Diagnostic::error(format!("constant checking: {reason}"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ScalarApplicationFailed),
        ]
    })
}
