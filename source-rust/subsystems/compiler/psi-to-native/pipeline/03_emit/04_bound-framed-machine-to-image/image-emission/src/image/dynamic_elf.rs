use diagnostics::Diagnostic;
use image::{EmittedImageOutput, final_image_symbol_digest};
use crate::image_elf::{
    ElfDynamicExecutableEmissionError, ValidatedElfDynamicExecutable, emit_elf_dynamic_executable,
};
use target::{Architecture, NormalizedElfInterpreterPlan, ObjectFormat};

use crate::ObjectArtifact;
use crate::image::final_image_validation::validate_terminal_image;

#[derive(Debug)]
pub struct RequestedDynamicElfImage {
    pub(crate) artifact: ObjectArtifact,
    pub(crate) emission: DynamicElfImageEmission,
}

impl RequestedDynamicElfImage {
    pub const fn artifact(&self) -> &ObjectArtifact {
        &self.artifact
    }

    pub const fn emission(&self) -> &DynamicElfImageEmission {
        &self.emission
    }

    pub const fn output(&self) -> &EmittedImageOutput {
        self.emission.output()
    }

    /// Instruction ranges that implement explicit process exits inside this image.
    pub fn linux_x64_process_exit_sites(&self) -> impl Iterator<Item = std::ops::Range<u64>> + '_ {
        crate::image::image_output::linux_x64_process_exit_sites(
            self.artifact.target(),
            self.artifact.boundary_settlements(),
            self.output(),
        )
    }

    /// Return addresses of this image's never-returning foreign calls; see
    /// [`linux_x64_foreign_exit_returns`](crate::image::image_output::linux_x64_foreign_exit_returns).
    pub fn linux_x64_process_exit_returns(&self) -> Vec<u64> {
        crate::image::image_output::linux_x64_foreign_exit_returns(
            self.artifact.target(),
            self.artifact.foreign_calls(),
            self.output(),
        )
    }
}

pub fn validate_requested_dynamic_elf_image(
    artifact: &ObjectArtifact,
    image: &RequestedDynamicElfImage,
) -> Result<(), Diagnostic> {
    if artifact.target().object_format != ObjectFormat::Elf
        || artifact.object().layout.normalized_imports.is_empty()
    {
        return Err(Diagnostic::error(
            "dynamic ELF image custody requires exact normalized ELF imports",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    if image.artifact != *artifact {
        return Err(Diagnostic::error(
            "dynamic ELF image custody does not retain the exact source object artifact",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    validate_dynamic_elf_image_emission(artifact, &image.emission)
}

/// Exact admitted dynamic ELF bytes after production-emitter reconciliation.
///
/// This is intentionally not [`crate::ExecutableImage`]. Dynamic ELF byte
/// custody cannot substitute for direct-image custody; neither grants
/// receiver-side installation or execution authority.
///
/// ```compile_fail
/// use image_emission::{RequestedDynamicElfImage, ExecutableImage};
///
/// fn requires_direct_image(_: &ExecutableImage) {}
/// fn cannot_substitute(image: &RequestedDynamicElfImage) {
///     requires_direct_image(image.emission());
/// }
/// ```
#[derive(Debug)]
#[must_use = "dynamic ELF production emission retains admitted byte custody"]
pub struct DynamicElfImageEmission {
    admitted: ValidatedElfDynamicExecutable<EmittedImageOutput>,
}

impl DynamicElfImageEmission {
    pub const fn admitted(&self) -> &ValidatedElfDynamicExecutable<EmittedImageOutput> {
        &self.admitted
    }

    pub const fn output(&self) -> &EmittedImageOutput {
        self.admitted.output()
    }
}

#[derive(Debug)]
#[must_use = "dynamic ELF emission rejection retains admitted byte custody"]
pub struct DynamicElfImageEmissionError {
    diagnostic: Diagnostic,
}

impl DynamicElfImageEmissionError {
    pub const fn diagnostic(&self) -> &Diagnostic {
        &self.diagnostic
    }
}

diagnostics::diagnostic_display!(DynamicElfImageEmissionError);

impl std::error::Error for DynamicElfImageEmissionError {}

#[derive(Debug)]
#[must_use = "dynamic ELF orchestration failure retains the exact failing owner"]
pub enum DynamicElfOrchestrationError {
    HostedEntryPreparation(Diagnostic),
    Elf(Box<ElfDynamicExecutableEmissionError>),
    ProductionBridge(Box<DynamicElfImageEmissionError>),
}

impl DynamicElfOrchestrationError {
    pub const fn stage(&self) -> &'static str {
        match self {
            Self::HostedEntryPreparation(_) => "hosted-entry-preparation",
            Self::Elf(error) => error.stage(),
            Self::ProductionBridge(_) => "production-bridge",
        }
    }

    pub const fn diagnostic(&self) -> &Diagnostic {
        match self {
            Self::HostedEntryPreparation(diagnostic) => diagnostic,
            Self::Elf(error) => error.diagnostic(),
            Self::ProductionBridge(error) => error.diagnostic(),
        }
    }
}

impl std::fmt::Display for DynamicElfOrchestrationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "dynamic ELF {}: {}",
            self.stage(),
            self.diagnostic()
        )
    }
}

impl std::error::Error for DynamicElfOrchestrationError {}

pub(crate) fn emit_dynamic_elf_image(
    artifact: &ObjectArtifact,
    interpreter: NormalizedElfInterpreterPlan,
) -> Result<DynamicElfImageEmission, Box<DynamicElfOrchestrationError>> {
    super::require_ordinary_image_root(artifact).map_err(|diagnostic| {
        Box::new(DynamicElfOrchestrationError::ProductionBridge(Box::new(
            DynamicElfImageEmissionError { diagnostic },
        )))
    })?;
    let prepared_entry =
        crate::entries::hosted_unit_entry::prepare(artifact).map_err(|diagnostic| {
            Box::new(DynamicElfOrchestrationError::HostedEntryPreparation(
                diagnostic,
            ))
        })?;
    let prepared =
        crate::entries::hosted_unit_entry::prepared_parts(artifact, prepared_entry.as_ref());
    let image = super::build_entry_image(artifact, &prepared).map_err(|diagnostic| {
        Box::new(DynamicElfOrchestrationError::HostedEntryPreparation(
            diagnostic,
        ))
    })?;
    let admitted = emit_elf_dynamic_executable(image, interpreter)
        .map_err(|error| Box::new(DynamicElfOrchestrationError::Elf(error)))?;
    validate_target(artifact, admitted.image()).map_err(|diagnostic| {
        Box::new(DynamicElfOrchestrationError::ProductionBridge(Box::new(
            DynamicElfImageEmissionError { diagnostic },
        )))
    })?;
    Ok(DynamicElfImageEmission {
        admitted: admitted.into_emitted(),
    })
}

fn validate_target(artifact: &ObjectArtifact, image: &image::FinalImage) -> Result<(), Diagnostic> {
    let target = artifact.target();
    if target != image.target
        || target.object_format != ObjectFormat::Elf
        || !matches!(
            target.architecture,
            Architecture::Aarch64 | Architecture::X86_64
        )
    {
        return Err(Diagnostic::error(
            "admitted dynamic ELF target does not match the exact Linux object artifact",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    Ok(())
}

pub(crate) fn validate_dynamic_elf_image_emission(
    artifact: &ObjectArtifact,
    emission: &DynamicElfImageEmission,
) -> Result<(), Diagnostic> {
    crate::function_fragments::replay::validate(artifact)?;
    let admitted = emission.admitted();
    let prepared_entry = crate::entries::hosted_unit_entry::prepare(artifact)?;
    let prepared =
        crate::entries::hosted_unit_entry::prepared_parts(artifact, prepared_entry.as_ref());
    validate_target(artifact, admitted.image())?;
    let output = admitted.output();
    validate_terminal_image(artifact, &prepared, output)?;
    let mut replayed_image = super::build_entry_image(artifact, &prepared)?;
    let symbol_digest = final_image_symbol_digest(&replayed_image);
    replayed_image.memory.text = output.final_text_bytes.to_vec();
    replayed_image.memory.data = output.final_data_bytes.to_vec();
    if replayed_image != *admitted.image()
        || symbol_digest != final_image_symbol_digest(admitted.image())
    {
        return Err(Diagnostic::error(
            "admitted dynamic ELF final image does not replay from the exact object artifact",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    Ok(())
}
