// Seals closed target provider demand against the accepted Stage 07 summary's published artifact for the `provider_supply` module.

use super::{PublishedTargetProviders, SourceProviderDemand};
use crate::AcceptedTerminalSummary;
use diagnostics::{Diagnostic, PublicationRefusalKind};
use terminal_codec::CanonicalTerminalArtifact;

impl AcceptedTerminalSummary {
    /// Seal `demand` for `target` to `artifact` after verifying that `artifact`
    /// carries the same canonical semantic module identity as this accepted summary.
    pub fn publish_target_providers(
        &self,
        artifact: &CanonicalTerminalArtifact,
        target: &str,
        demand: SourceProviderDemand,
    ) -> Result<PublishedTargetProviders, Vec<Diagnostic>> {
        let expected_identity =
            terminal_codec::terminal_psi_identity(self.module()).map_err(|error| {
                vec![
                    Diagnostic::error(format!(
                        "accepted summary lost its canonical identity: {error:?}"
                    ))
                    .with_refusal_kind(PublicationRefusalKind::ForeignProviderDemand),
                ]
            })?;
        // Refuse to seal demand onto an artifact whose canonical `PSITERM\0`
        // identity differs from this summary's checked module.
        if artifact.view().identity() != expected_identity {
            return Err(vec![
                Diagnostic::error(
                    "closed provider demand belongs to another source judgment or deployment",
                )
                .with_refusal_kind(PublicationRefusalKind::ForeignProviderDemand),
            ]);
        }
        Ok(source_provider_publication::issue_target_provider_demand(
            artifact, target, demand,
        ))
    }
}
