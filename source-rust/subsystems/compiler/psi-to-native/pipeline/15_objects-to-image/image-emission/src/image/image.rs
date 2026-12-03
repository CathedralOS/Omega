/*
We emit executable container images (`emit_executable_image`) over a sealed
`ObjectArtifact` via the direct ELF/PE/Mach-O writers or the dynamic ELF lane
(`dynamic_elf`), attach entry-shim footprint effects, and replay terminal image
custody (`final_image_validation`) for retained-artifact verifiers.
*/

fn require_ordinary_image_root(
    artifact: &crate::ObjectArtifact,
) -> Result<(), diagnostics::Diagnostic> {
    if artifact.installed_entry_execution().is_some() {
        return Err(diagnostics::Diagnostic::error(
            "an installed private body cannot be emitted as an ordinary image root",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
    }
    Ok(())
}

fn build_entry_image(
    artifact: &crate::ObjectArtifact,
    prepared: &crate::entries::hosted_unit_entry::PreparedParts<'_>,
) -> Result<image::FinalImage, diagnostics::Diagnostic> {
    let mut image = image::build_final_image(image::FinalImageInput {
        target: artifact.target(),
        import_program: &artifact.imports,
        object: prepared.object,
        relocations: prepared.relocations,
        text_bytes: prepared.text_bytes,
        data_bytes: artifact.data_bytes(),
    });
    entry_effects::attach(artifact, &mut image, prepared.entry_shim)?;
    Ok(image)
}

pub(crate) mod dynamic_elf;
pub(crate) mod entry_effects;
#[path = "final_image_validation/final_image_validation.rs"]
pub(crate) mod final_image_validation;
#[path = "../../emit_executable_image.rs"]
pub(crate) mod image_output;
