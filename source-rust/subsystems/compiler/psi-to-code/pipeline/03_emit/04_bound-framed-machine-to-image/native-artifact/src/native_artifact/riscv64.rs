// Seals and validates static Linux RISC-V 64 (LP64D) ELF executables emitted from a single fixed-up `.text` block without linked components.

use super::{FinishedNativeImage, NativeImageProviders, RequestedNativeArtifact};
use crate::{TerminalRuntimeProvisions, native_artifact_error};
use diagnostics::{Diagnostic, NativeRefusalKind};
use std::sync::Arc;
use target_vocabulary::publication::SemanticEmissionFacts;
use terminal_codec::CanonicalTerminalArtifact;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Riscv64ExecutableIdentity([u8; 32]);

impl std::fmt::Display for Riscv64ExecutableIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for byte in self.0 {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    }
}

pub struct Riscv64Executable {
    psi: Arc<CanonicalTerminalArtifact>,
    providers: NativeImageProviders, // Must match `TargetProfile::LinuxRiscv64` and `psi.view().identity()`.
    output: Arc<image::ExecutableImageOutput>,
    publication: Option<Arc<SemanticEmissionFacts>>,
    identity: Riscv64ExecutableIdentity, // Domain-separated BLAKE3 over `psi` manifest identity, entry ID, provider closure, and ELF bytes.
}

impl std::fmt::Debug for Riscv64Executable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Riscv64Executable")
            .field("identity", &self.identity)
            .field("byte_count", &self.bytes().len())
            .finish_non_exhaustive()
    }
}

impl FinishedNativeImage {
    pub fn from_riscv64(
        psi: Arc<CanonicalTerminalArtifact>,
        text: Vec<u8>,
        providers: NativeImageProviders,
        runtime: Option<TerminalRuntimeProvisions>,
        publication: Option<Arc<SemanticEmissionFacts>>,
    ) -> Result<Self, Vec<Diagnostic>> {
        if providers.profile != target::TargetProfile::LinuxRiscv64
            || providers.psi != psi.view().identity()
            || runtime.as_ref().is_some_and(|provisions| {
                !provisions.component_products().is_empty()
                    || !provisions.matches_image(
                        &psi,
                        providers.entry,
                        providers.profile,
                        providers.selected_provider_closure_digest.as_bytes(),
                    )
            })
        {
            return Err(native_artifact_error(
                "RISC-V admission",
                "static executable requires matching Psi, entry and providers without linked components",
            ));
        }
        let output = image_emission::image_elf::emit_riscv64_executable(text)
            .map_err(|diagnostic| vec![diagnostic])?;
        let identity = executable_identity(&psi, &providers, &output.bytes);
        let executable = Riscv64Executable {
            psi,
            providers,
            output: Arc::new(output),
            publication,
            identity,
        };
        Ok(Self {
            artifact: RequestedNativeArtifact::Riscv64(executable),
            runtime,
        })
    }
}

fn executable_identity(
    psi: &CanonicalTerminalArtifact,
    providers: &NativeImageProviders,
    bytes: &[u8],
) -> Riscv64ExecutableIdentity {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
        b"omega.linux-riscv64-static-elf.blake3.v1\0",
    );
    digest.raw(psi.manifest().identity().as_bytes());
    digest.raw(&providers.entry.get().to_le_bytes());
    digest.raw(providers.selected_provider_closure_digest.as_bytes());
    digest.bytes(bytes);
    Riscv64ExecutableIdentity(digest.finish())
}

impl Riscv64Executable {
    pub fn audit_publication(&self) -> Option<&SemanticEmissionFacts> {
        self.publication.as_deref()
    }

    pub fn validate(&self) -> Result<(), Diagnostic> {
        let summary = image::verify_elf64_image(self.bytes()).map_err(|error| {
            Diagnostic::error(format!("invalid RISC-V executable: {error}"))
                .with_refusal_kind(NativeRefusalKind::ElfImageEmissionFailed)
        })?;
        if summary.architecture != target::Architecture::Riscv64
            || summary.entry_point != self.output.final_image_layout.text_address
            || self.identity != executable_identity(&self.psi, &self.providers, self.bytes())
        {
            return Err(
                Diagnostic::error("RISC-V executable differs from its admitted image")
                    .with_refusal_kind(NativeRefusalKind::ElfImageEmissionFailed),
            );
        }
        image::validate_placed_executable_region_inventory(
            &self.output.executable_regions,
            &self.output.final_text_bytes,
        )
    }

    pub fn bytes(&self) -> &image::ImageBytes {
        &self.output.bytes
    }

    pub fn file_name(&self) -> &str {
        &self.output.file_name
    }

    pub fn entry(&self) -> semantic_vocabulary::MachineId {
        self.providers.entry
    }

    pub fn psi_artifact(&self) -> &CanonicalTerminalArtifact {
        &self.psi
    }

    pub fn psi_arc(&self) -> Arc<CanonicalTerminalArtifact> {
        Arc::clone(&self.psi)
    }

    pub const fn identity(&self) -> Riscv64ExecutableIdentity {
        self.identity
    }
}
