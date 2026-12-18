// We emit executable container images (`image_output::emit_executable_image`)
// over a sealed `ObjectArtifact` via the direct ELF/PE/Mach-O writers or the
// dynamic ELF lane (`dynamic_elf`). Before handing the `FinalImage` to a
// container writer, `build_entry_image` attaches entry-shim footprint effects
// (`entry_effects::attach`), and after emission `final_image_validation`
// replays the finished bytes against the object plan and relocation tables.
//
// Scope boundary: this module handles ordinary executable roots only.
// Installed private bodies (such as interrupt handlers) are refused by
// `require_ordinary_image_root`, and shared-library / component containers
// live in `crate::object::component_shared_image`.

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
