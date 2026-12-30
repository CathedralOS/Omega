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
    let text_bytes = if std::ptr::eq(prepared.text_bytes, artifact.text_bytes()) {
        artifact.text_bytes.clone()
    } else {
        std::sync::Arc::new(prepared.text_bytes.to_owned())
    };
    assemble_entry_image(artifact, prepared, text_bytes)
}

fn prepare_entry_image(
    artifact: &crate::ObjectArtifact,
) -> Result<image::FinalImage, diagnostics::Diagnostic> {
    use crate::entries::hosted_unit_entry::{prepare, prepared_parts};
    let mut entry = prepare(artifact)?;
    let text_bytes = match &mut entry {
        None => artifact.text_bytes.clone(),
        Some(prepared) => std::sync::Arc::new(std::mem::take(&mut prepared.text)),
    };
    let parts = prepared_parts(artifact, entry.as_ref());
    assemble_entry_image(artifact, &parts, text_bytes)
}

fn assemble_entry_image(
    artifact: &crate::ObjectArtifact,
    prepared: &crate::entries::hosted_unit_entry::PreparedParts<'_>,
    text_bytes: std::sync::Arc<Vec<u8>>,
) -> Result<image::FinalImage, diagnostics::Diagnostic> {
    let mut image = image::FinalImageInput {
        target: artifact.target(),
        import_program: artifact.imports.as_ref().clone(),
        object: prepared.object,
        relocations: prepared.relocations,
        text_bytes,
        data_bytes: artifact.data_bytes.clone(),
    }
    .into_shared_image();
    entry_effects::attach(artifact, &mut image, prepared.entry_shim)?;
    Ok(image)
}

pub(crate) mod dynamic_elf;
pub(crate) mod entry_effects;
#[path = "final_image_validation/final_image_validation.rs"]
pub(crate) mod final_image_validation;
#[path = "../../emit_executable_image.rs"]
pub(crate) mod image_output;

#[cfg(test)]
#[test]
fn shared_sections_match_owned_images_with_and_without_literal_tail() {
    use native_object::{
        ObjectPlan, RelocationPlan, SectionKind, SectionPlan, SymbolKind, SymbolPlan, SymbolSection,
    };
    use std::sync::Arc;
    use target::NativeTarget;
    for (target, emit) in [
        (
            NativeTarget::linux_x64(),
            crate::image_elf::emit_elf_executable
                as fn(
                    image::FinalImage,
                )
                    -> Result<image::ExecutableImageOutput, diagnostics::Diagnostic>,
        ),
        (NativeTarget::windows_x64(), |image| {
            image_pe::emit_pe_executable(image, 3, target::WINDOWS_LOADER_STACK_RESERVE_BYTES)
        }),
        (NativeTarget::macos_x64(), |image| {
            image_macho::emit_macho_program_for_platform(
                image,
                None,
                0,
                target::MachoPlatform::Macos,
            )
        }),
    ] {
        for tail in [&[][..], b"literal!"] {
            let mut text = vec![0xc3; 16];
            text.extend_from_slice(tail);
            let text = Arc::new(text);
            let data = Arc::new(vec![7; 16]);
            let mut object = ObjectPlan::with_capacity(target, 2, 1);
            for (kind, size) in [
                (SectionKind::Text, text.len()),
                (SectionKind::Data, data.len()),
            ] {
                object.layout.sections.insert(SectionPlan {
                    kind,
                    size,
                    alignment: 16,
                });
            }
            object.layout.entry_symbol = object.layout.symbols.insert(SymbolPlan {
                name: "entry".into(),
                section: SymbolSection::Section(SectionKind::Text),
                offset: 0,
                size: 16,
                kind: SymbolKind::Function,
            });
            let relocations = RelocationPlan::with_target(target);
            let imports = machine_code::import_code::EncodedImportProgram::empty(target);
            let owned = image::build_final_image(image::FinalImageInput {
                target,
                object: &object,
                relocations: &relocations,
                import_program: &imports,
                text_bytes: &text,
                data_bytes: &data,
            });
            let shared = image::FinalImageInput {
                target,
                object: &object,
                relocations: &relocations,
                import_program: imports,
                text_bytes: text.clone(),
                data_bytes: data.clone(),
            }
            .into_shared_image();
            assert_eq!(shared.memory.text.as_ptr(), text.as_ptr());
            assert_eq!(shared.memory.data.as_ptr(), data.as_ptr());
            assert_eq!(emit(owned).unwrap().bytes, emit(shared).unwrap().bytes);
        }
    }
}
