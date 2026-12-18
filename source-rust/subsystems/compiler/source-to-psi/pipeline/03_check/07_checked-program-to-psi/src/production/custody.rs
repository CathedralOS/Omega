// Owns `ProducedTerminalProgram` and `Section6InterfaceBundle`, sealing portable publications and emitting modular `.psi` artifacts for the `production` module.

use crate::{TerminalBuildBindings, TerminalBuildFilesystem, TerminalBuildRequests};
use psi_authorization::selection_questions::ProductSchemaCustody;
use std::sync::Arc;
use terminal_codec::{CanonicalTerminalArtifact, CanonicalTerminalArtifactError};

#[derive(Debug, PartialEq, Eq)]
#[must_use = "Terminal production retains the published code and its Build companions"]
pub struct ProducedTerminalProgram {
    pub(crate) program: terminal_codec::TerminalProgramProduct,
    pub(crate) evidence: Option<Arc<terminal_codec::EvidenceSeals>>, // Present for checked publications; sealed into `PSIOEVD\0`.
    pub(crate) semantic_facts: Option<Arc<checked_program::CheckedSemanticFacts>>, // Populated only when opt-in Stage 06->07 accounting is enabled.
    pub(crate) build_bindings: TerminalBuildBindings,
    pub(crate) build_requests: TerminalBuildRequests,
    pub(crate) build_filesystem: TerminalBuildFilesystem,
    pub(crate) provenance: psi_publication_records::TerminalMachineProvenance,
    pub(crate) calling_locations: Vec<(
        terminal_psi::TerminalIdentityIndex,
        psi_publication_records::CallingRelationshipLocation,
    )>,
    pub(crate) exported_data: Vec<psi_publication_records::ExportedDataObject>,
    pub(crate) exported_machines: Vec<psi_publication_records::ExportedMachine>,
    pub(crate) source_selections: Option<Arc<crate::TerminalSourceSelections>>, // Authenticated against `program`'s custody identity before sealing entry metadata.
}

impl ProducedTerminalProgram {
    pub const fn evidence(&self) -> Option<&Arc<terminal_codec::EvidenceSeals>> {
        self.evidence.as_ref()
    }
    pub const fn semantic_facts(&self) -> Option<&Arc<checked_program::CheckedSemanticFacts>> {
        self.semantic_facts.as_ref()
    }
    pub fn source_selections(&self) -> Option<&Arc<crate::TerminalSourceSelections>> {
        self.source_selections.as_ref()
    }
    pub fn with_exported_machine(
        mut self,
        target: &str,
        declaration_path: &str,
        machine: semantic_vocabulary::MachineId,
    ) -> Self {
        self.exported_machines
            .push(psi_publication_records::ExportedMachine {
                target: target.to_owned(),
                declaration_path: declaration_path.to_owned(),
                machine,
            });
        self
    }
    pub fn with_exported_data(
        mut self,
        exported_data: Vec<psi_publication_records::ExportedDataObject>,
    ) -> Self {
        self.exported_data = exported_data;
        self
    }
    /// Seal source publication metadata and `PSIOEVD\0` evidence seals into the artifact.
    pub fn into_portable_publication(
        self,
    ) -> Result<CanonicalTerminalArtifact, CanonicalTerminalArtifactError> {
        let artifact = self.program.into_portable()?;
        let view = artifact.view().into();
        let owners = self.source_selections.as_deref().map(|selections| {
            selections
                .questions_for(view)
                .map(|questions| ProductSchemaCustody::from_selections(view, questions))
                .ok_or_else(|| {
                    "source declaration custody belongs to another program or invocation".to_owned()
                })
        });
        let entry_metadata = crate::source::entry::issue(
            &artifact,
            owners.as_ref(),
            self.provenance,
            self.calling_locations,
        )
        .with_exported_data(self.exported_data)
        .with_exported_machines(self.exported_machines);
        artifact.with_publication(Arc::new(entry_metadata), self.evidence)
    }

    /// Opt-in Stage 06 -> Stage 07 boundary accounting against an actually
    /// published `CanonicalTerminalArtifact`.
    pub fn account_publication_boundary(
        &self,
        published: &CanonicalTerminalArtifact,
    ) -> Result<
        Vec<checked_program::MachineBoundaryAccounting>,
        Vec<semantic_vocabulary::FactTransportValidationError>,
    > {
        match self.semantic_facts.as_deref() {
            Some(facts) => facts.account_publication_boundary(published),
            None => checked_program::CheckedSemanticFacts::default()
                .account_publication_boundary(published),
        }
    }
    pub const fn build_filesystem(&self) -> &TerminalBuildFilesystem {
        &self.build_filesystem
    }
    pub const fn build_requests(&self) -> &TerminalBuildRequests {
        &self.build_requests
    }
    pub const fn build_bindings(&self) -> &TerminalBuildBindings {
        &self.build_bindings
    }
    pub fn view(&self) -> terminal_codec::TerminalExecutionView<'_> {
        self.program.view()
    }

    pub fn retain_code(&self) -> terminal_codec::RetainedTerminalCode {
        self.program.retain_code()
    }

    pub fn artifact(&self) -> Result<&CanonicalTerminalArtifact, CanonicalTerminalArtifactError> {
        self.program.portable()
    }

    /// Derives the canonical Section 6 [`terminal_codec::InterfaceSummarySection`] directly from
    /// this produced Terminal Psi module without re-reading source text.
    pub fn derive_interface_summary(
        &self,
    ) -> Result<terminal_codec::InterfaceSummarySection, terminal_codec::InterfaceSummaryError>
    {
        terminal_codec::derive_interface_summary(self.view().module())
    }

    /// Emits a modular `.psi` (`PSIMOD\0\0`) container carrying the Section 6 interface summary
    /// ahead of the canonical `PSITERM\0` semantic module bytes, reusing the already-encoded
    /// portable semantic bytes when available (source-free).
    pub fn emit_modular_psi_with_summary(
        &self,
    ) -> Result<
        (Vec<u8>, terminal_codec::InterfaceSummarySection),
        terminal_codec::InterfaceSummaryError,
    > {
        let summary = self.derive_interface_summary()?;
        let summary_bytes = terminal_codec::encode_interface_summary(&summary)?;
        // Reuse already-encoded `PSITERM\0` bytes on portable artifacts so we
        // don't re-serialize the whole module just to prepend the summary.
        let modular_bytes = match self.program.portable() {
            Ok(artifact) => terminal_codec::pack_modular_psi_bytes(
                Some(&summary_bytes),
                artifact.semantic_bytes(),
            ),
            Err(_) => terminal_codec::encode_modular_psi(self.view().module(), Some(&summary))?,
        };
        Ok((modular_bytes, summary))
    }

    /// Emits the complete Section 6 interface bundle (`PSISUM\0\0` + naturally 64-byte-aligned
    /// `PSIALN\0\0` 64-byte `MachineSummary` table + canonical `abi_hash` and `content_sha256`)
    /// directly from this produced Terminal Psi program without re-reading source text.
    pub fn emit_section6_interface_bundle(
        &self,
    ) -> Result<Section6InterfaceBundle, terminal_codec::InterfaceSummaryError> {
        Section6InterfaceBundle::from_terminal_module(self.view().module())
    }

    /// Emits both the modular `.psi` (`PSIMOD\0\0`) container and the full Section 6 interface
    /// bundle (`PSISUM\0\0` + `PSIALN\0\0`) in one pass without re-reading source text.
    pub fn emit_modular_psi_with_section6_bundle(
        &self,
    ) -> Result<(Vec<u8>, Section6InterfaceBundle), terminal_codec::InterfaceSummaryError> {
        let bundle = self.emit_section6_interface_bundle()?;
        // Reuse already-encoded `PSITERM\0` bytes on portable artifacts so we
        // don't re-serialize the whole module just to prepend the summary.
        let modular_bytes = match self.program.portable() {
            Ok(artifact) => terminal_codec::pack_modular_psi_bytes(
                Some(&bundle.section6_bytes),
                artifact.semantic_bytes(),
            ),
            Err(_) => {
                terminal_codec::encode_modular_psi(self.view().module(), Some(&bundle.summary))?
            }
        };
        Ok((modular_bytes, bundle))
    }
}

/// Complete Stage 07 Section 6 interface artifact (`PSISUM\0\0` + 64-byte-aligned `PSIALN\0\0`)
/// carrying canonical `abi_hash` and `content_sha256` commitments for O(interface size) upstream
/// loading without re-lexing, re-parsing, or re-checking upstream bodies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Section6InterfaceBundle {
    pub summary: terminal_codec::InterfaceSummarySection,
    pub section6_bytes: Vec<u8>, // Canonical `PSISUM\0\0` encoding of `summary`.
    pub aligned_summaries: terminal_codec::AlignedMachineSummaryBuffer, // 64-byte-aligned `PSIALN\0\0` table for zero-copy upstream reads.
}

impl Section6InterfaceBundle {
    /// Derives and encodes both `PSISUM\0\0` and 64-byte-aligned `PSIALN\0\0` directly from a
    /// verified [`terminal_psi::TerminalModule`].
    pub fn from_terminal_module(
        module: &terminal_psi::TerminalModule,
    ) -> Result<Self, terminal_codec::InterfaceSummaryError> {
        let summary = terminal_codec::derive_interface_summary(module)?;
        let section6_bytes = terminal_codec::encode_interface_summary(&summary)?;
        let aligned_summaries = terminal_codec::encode_aligned_machine_summaries(&summary)?;
        Ok(Self {
            summary,
            section6_bytes,
            aligned_summaries,
        })
    }

    /// Exact host trust commitment for the `PSISUM\0\0` interface summary.
    pub const fn trust_artifact(&self) -> terminal_codec::TrustedInterfaceArtifact {
        terminal_codec::TrustedInterfaceArtifact {
            semantic: self.summary.semantic,
            expected_abi_hash: self.summary.abi_hash,
            expected_content_sha256: self.summary.content_sha256,
        }
    }

    /// Exact host trust commitment for the 64-byte-aligned `PSIALN\0\0` machine summary view.
    pub const fn aligned_trust_artifact(&self) -> terminal_codec::TrustedInterfaceArtifact {
        self.aligned_summaries.trusted_artifact()
    }

    /// Opens a zero-copy 64-byte-aligned read-only view over `PSIALN\0\0` under `policy`.
    pub fn open_aligned_view(
        &self,
        policy: &terminal_codec::InterfaceSummaryTrustPolicy,
    ) -> Result<terminal_codec::AlignedMachineSummaryView<'_>, terminal_codec::InterfaceSummaryError>
    {
        terminal_codec::AlignedMachineSummaryView::open(self.aligned_summaries.as_bytes(), policy)
    }
}

/// Derives a canonical Section 6 [`terminal_codec::InterfaceSummarySection`] directly from a
/// Stage 06 [`checked_program::CheckedProgram`] without reading source text.
pub fn derive_interface_summary_from_checked_program(
    program: &checked_program::CheckedProgram,
) -> Result<terminal_codec::InterfaceSummarySection, terminal_codec::InterfaceSummaryError> {
    terminal_codec::derive_interface_summary(&program.elaboration().module)
}

/// Emits a modular `.psi` (`PSIMOD\0\0`) container carrying the canonical Section 6 interface
/// summary ahead of the `PSITERM\0` module bytes directly from a Stage 06
/// [`checked_program::CheckedProgram`] (source-free).
pub fn emit_modular_psi_from_checked_program(
    program: &checked_program::CheckedProgram,
) -> Result<(Vec<u8>, terminal_codec::InterfaceSummarySection), terminal_codec::InterfaceSummaryError>
{
    let module = &program.elaboration().module;
    let summary = terminal_codec::derive_interface_summary(module)?;
    let bytes = terminal_codec::encode_modular_psi(module, Some(&summary))?;
    Ok((bytes, summary))
}

/// Emits the complete Stage 07 [`Section6InterfaceBundle`] (`PSISUM\0\0` + `PSIALN\0\0`)
/// directly from a Stage 06 [`checked_program::CheckedProgram`] (source-free).
pub fn emit_section6_interface_bundle_from_checked_program(
    program: &checked_program::CheckedProgram,
) -> Result<Section6InterfaceBundle, terminal_codec::InterfaceSummaryError> {
    Section6InterfaceBundle::from_terminal_module(&program.elaboration().module)
}

#[derive(Clone, Copy, Default)]
pub struct TerminalProductionCustody<'a> {
    /// Captured anonymous Build source may be used only in this invocation.
    pub invocation_sources: Option<&'a dyn crate::source_inputs::InvocationSourceConsent>,
}
