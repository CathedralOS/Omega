// Owns `ProducedTerminalProgram` and `Section6InterfaceBundle`, sealing portable publications and emitting modular `.psi` artifacts for the `production` module.

use crate::{TerminalBuildBindings, TerminalBuildFilesystem, TerminalBuildRequests};
use psi_authorization::selection_questions::ProductSchemaCustody;
use std::sync::Arc;
use terminal_codec::{CanonicalTerminalArtifact, CanonicalTerminalArtifactError};

#[derive(Debug, PartialEq, Eq)]
#[must_use = "Terminal production retains the published code and its Build companions"]
pub struct ProducedTerminalProgram {
    pub(crate) program: terminal_codec::TerminalProgramProduct,
    pub(crate) evidence: Option<terminal_codec::DeferredEvidence>,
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
    /// Reconstructs a Build-stage [`ProducedTerminalProgram`] from a
    /// cryptographically verified shipped stdlib Build `.psi` artifact, binding
    /// every Build companion table to the freshly opened invocation's exact
    /// custody identity.
    #[allow(clippy::too_many_arguments)]
    pub fn from_verified_stdlib_build(
        program: terminal_codec::TerminalProgramProduct,
        bindings_calls: Vec<crate::TerminalBuildBindingCall>,
        bindings_declarations: Vec<
            Arc<source_declarations::declaration_selection::ProductDeclarationRequest>,
        >,
        bindings_queries: Vec<crate::TerminalBuildQueryCall>,
        bindings_native_formations: Vec<
            source_declarations::declaration_selection::NativeBindingFormation,
        >,
        build_requests: Vec<crate::TerminalBuildRequestCall>,
        build_filesystem: Vec<crate::TerminalBuildFilesystemCall>,
        provenance: psi_publication_records::TerminalMachineProvenance,
    ) -> Self {
        let view = program.view();
        let build_bindings = TerminalBuildBindings::new(
            view,
            bindings_calls,
            bindings_declarations,
            bindings_queries,
            bindings_native_formations,
        );
        let build_requests = TerminalBuildRequests::new(view, build_requests);
        let build_filesystem = TerminalBuildFilesystem::new(view, build_filesystem);
        Self {
            program,
            evidence: None,
            semantic_facts: None,
            build_bindings,
            build_requests,
            build_filesystem,
            provenance,
            calling_locations: Vec::new(),
            exported_data: Vec::new(),
            exported_machines: Vec::new(),
            source_selections: None,
        }
    }

    pub fn provenance(&self) -> &psi_publication_records::TerminalMachineProvenance {
        &self.provenance
    }

    pub fn evidence(&self) -> Option<&Arc<terminal_codec::EvidenceSeals>> {
        self.evidence
            .as_ref()
            .map(terminal_codec::DeferredEvidence::bound)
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
                target: target.into(),
                declaration_path: declaration_path.into(),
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
        let evidence = self.evidence.as_ref().map(|rows| Arc::clone(rows.bound()));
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
        artifact.with_publication(Arc::new(entry_metadata), evidence)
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
    /// Package a sealed portable program with its own interface. The modular
    /// container embeds the accepted semantic bytes without a second encoding.
    pub fn emit_modular_psi(
        artifact: &CanonicalTerminalArtifact,
    ) -> Result<(Vec<u8>, Self), terminal_codec::InterfaceSummaryError> {
        let summary = terminal_codec::derive_interface_summary_from_encoded(
            artifact.semantic_module(),
            artifact.view().identity(),
            artifact.semantic_bytes(),
        )?;
        let section6_bytes = terminal_codec::encode_interface_summary(&summary)?;
        let aligned_summaries = terminal_codec::encode_aligned_machine_summaries(&summary)?;
        let bundle = Self {
            summary,
            section6_bytes,
            aligned_summaries,
        };
        let bytes = terminal_codec::pack_modular_psi_bytes(
            &bundle.section6_bytes,
            artifact.semantic_bytes(),
        );
        Ok((bytes, bundle))
    }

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

/// Emits the complete Stage 07 [`Section6InterfaceBundle`] (`PSISUM\0\0` + `PSIALN\0\0`)
/// directly from a Stage 06 [`checked_program::CheckedProgram`] (source-free).
pub fn emit_section6_interface_bundle_from_checked_program(
    program: &checked_program::CheckedProgram,
) -> Result<Section6InterfaceBundle, terminal_codec::InterfaceSummaryError> {
    Section6InterfaceBundle::from_terminal_module(&program.elaboration().module)
}
