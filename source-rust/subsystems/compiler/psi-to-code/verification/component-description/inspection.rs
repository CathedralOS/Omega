// Read-only inspection of explicit, closed provider exports. The component
// inventory also covers entry points and internal candidates for composition.
// Neither belongs in a generic tool's list of selectable operations.

use crate::VerifiedComponent;
use std::sync::Arc;
use terminal_codec::{CanonicalTerminalArtifact, CanonicalTerminalArtifactError, PsiLoadLimits};
use terminal_psi::{TerminalModule, TerminalProviderExport};

/// A host can describe a supplier without authorizing its producer. Keep the
/// received artifact private: inspection has no route to an executable handle.
pub struct InspectedComponent {
    artifact: Arc<CanonicalTerminalArtifact>,
}

pub fn inspect_component(
    bytes: &[u8],
    limits: PsiLoadLimits,
) -> Result<InspectedComponent, CanonicalTerminalArtifactError> {
    let artifact = CanonicalTerminalArtifact::from_bytes_within(bytes, limits)?;
    Ok(InspectedComponent { artifact: Arc::new(artifact) })
}

impl VerifiedComponent {
    /// Reuse the exact artifact already checked against the component description.
    pub fn inspect_component(&self) -> InspectedComponent {
        InspectedComponent { artifact: Arc::clone(self.shared_artifact()) }
    }
}

impl InspectedComponent {
    pub fn export_count(&self) -> usize {
        self.artifact.semantic_module().interfaces.provider_exports.len()
    }

    pub fn export_at(&self, position: usize) -> Option<ProviderExport<'_>> {
        let module = self.artifact.semantic_module();
        let record = module.interfaces.provider_exports.get(position)?;
        Some(ProviderExport { module, record, position })
    }

    /// A consumer must match one whole closed requirement. Ambiguous exports
    /// are not resolved by provider order or by a friendly name.
    pub fn unique_export(
        &self,
        declaration: &str,
        application: &str,
    ) -> Option<ProviderExport<'_>> {
        let mut matches = (0..self.export_count()).filter_map(|position| {
            self.export_at(position).filter(|export| {
                export.declaration() == declaration && export.application() == application
            })
        });
        let first = matches.next()?;
        matches.next().is_none().then_some(first)
    }
}

pub struct ProviderExport<'component> {
    module: &'component TerminalModule,
    record: &'component TerminalProviderExport,
    position: usize,
}

impl<'component> ProviderExport<'component> {
    /// Index in this artifact's explicit export table, never a machine index.
    pub fn position(&self) -> usize {
        self.position
    }

    pub fn declaration(&self) -> &'component str {
        self.module.identities.text(self.record.schema_declaration)
            .expect("verified export schema declaration")
    }

    pub fn application(&self) -> &'component str {
        self.module.identities.text(self.record.schema_application)
            .expect("verified export schema application")
    }

    pub fn provider(&self) -> &'component str {
        self.module.identities.text(self.record.provider_identity)
            .expect("verified provider identity")
    }

    pub fn provider_declaration(&self) -> &'component str {
        self.module.identities.text(self.record.provider_declaration)
            .expect("verified provider declaration")
    }
}
