/*
We emit position-independent (PIE), ad-hoc code-signed, dyld-linked Mach-O
`MH_EXECUTE` executables (`emit_macho_executable`, `emit_macho_executable_signed`)
and `MH_DYLIB` shared components (`emit_macho_shared_component`) for macOS
AArch64 and x86-64. Executables map a 4 GiB unmapped `__PAGEZERO` segment below
`IMAGE_BASE = 0x1_0000_0000`, align loader segments to the ISA page size
(16 KiB on AArch64, 4 KiB on x86-64), bind all imported symbols eagerly at load
time through `__DATA,__got` pointer slots, and embed a SHA-256 `CodeDirectory`
superblob at the end of `__LINKEDIT`.

Emission proceeds in a strict transaction order: we preflight the referenced
dylib roster (capped at 15 dylibs by the 4-bit dyld bind ordinal immediate,
with `libSystem.B.dylib` anchored at ordinal 1) before mutating `FinalImage`,
install import thunks and pointer slots, encode the dyld bind and PIE rebase
opcode streams, plan all container offsets in a single pass, apply relocations
and re-verify rebased pointers and thunk opcodes, serialize the Mach-O header,
load commands, segments, and `__LINKEDIT` payloads, sign the completed prefix,
and replay the container mapping and loader fixups against the finished bytes.
*/

/*
We emit only referenced imports into the dylib roster, bind stream, and GOT so
programs do not pull in unused macOS frameworks at load time. Because
`LC_CODE_SIGNATURE` and `__LINKEDIT` sizes are written before the file bytes
exist to be hashed, `CodeSignatureLayout` derives both the planned signature
extent and the final superblob layout from a single calculation over the code
limit and signing identifier, preventing any drift between the load commands
and the trailing signature blob.
*/

/*
`image` supplies `FinalImage`, `apply_relocations`, and region placement;
`file_layout.rs` owns the container offset plan; `dyld_linking.rs` owns import
thunks, rebase/bind streams, load commands, and loader replay verifiers;
`code_signature.rs` owns ad-hoc signing; and `shared_component/shared_component.rs` owns
`MH_DYLIB` export tries and component emission.
*/

pub(crate) use ::wire::codec_bytes;

use diagnostics::Diagnostic;
use image::{
    ExecutableImageOutput, FinalImage, PlacedDataRegionInventory, place_data_regions,
    place_executable_regions,
};

#[path = "shared_component/shared_component.rs"]
mod shared_component;
pub use shared_component::{
    MachoComponentExport, MachoForeignSharedLibraryEmissionError, MachoForeignSharedLibraryImage,
    MachoSharedComponentEmissionError, MachoSharedComponentImage,
    emit_macho_foreign_shared_library, emit_macho_shared_component,
};
mod code_signature;
pub use code_signature::code_signature_identifier;
mod dyld_linking;
mod file_layout;
mod isa;

#[cfg(test)]
mod test_support;

#[cfg(test)]
mod tests;

pub use dyld_linking::imports::validate_macho_import_binding_pairing;
use dyld_linking::imports::{
    bind_info_size, install_import_thunks, patch_import_thunks, validate_import_thunk_footprints,
    write_macho_bind_info_for_segment,
};
use dyld_linking::load_commands::{
    write_macho_code_signature_command, write_macho_dyld_info_command, write_macho_dylib_header,
    write_macho_dysymtab_command, write_macho_executable_build_version_command,
    write_macho_executable_data_segment, write_macho_executable_header,
    write_macho_executable_text_segment, write_macho_exports_trie_command,
    write_macho_id_dylib_command, write_macho_linkedit_segment, write_macho_load_dylib_command,
    write_macho_load_dylinker_command, write_macho_main_command, write_macho_pagezero_segment,
    write_macho_symtab_command, write_macho_uuid_command,
};
pub use dyld_linking::loader_fixups::{
    MachoImportPointer, MachoRebasePointer, validate_macho_object_fixups,
};
pub use dyld_linking::loader_mapping::validate_macho_loader_mapping;
use dyld_linking::rebases::macho_rebase_info_for_segment;
use isa::MachoIsa;

const OMEGA_EXECUTABLE_LEAF: &str = "omega-program";

pub fn emit_macho_executable(image: FinalImage) -> Result<ExecutableImageOutput, Diagnostic> {
    emit_macho_executable_signed(image, OMEGA_EXECUTABLE_LEAF)
}

pub fn emit_macho_executable_signed(
    image: FinalImage,
    code_signature_identifier: &str,
) -> Result<ExecutableImageOutput, Diagnostic> {
    let isa = isa::macho_isa_for(image.target)?;
    emit_macho_container_contents(image, code_signature_identifier, isa, None, &[])
}

fn build_macho_symtab(
    image: &FinalImage,
    layout: &image::FinalImageLayout,
) -> (Vec<u8>, Vec<u8>, usize) {
    let symbol_count = image.symbol_table.symbols.len();
    if symbol_count == 0 {
        return (Vec::new(), Vec::new(), 0);
    }
    let mut nlists = Vec::with_capacity(symbol_count * 16);
    let mut strtab = Vec::with_capacity(symbol_count * 16 + 1);
    strtab.push(0u8); // Mach-O string table begins with NUL at offset 0.
    let mut nsyms = 0usize;
    let has_data = !image.memory.data.is_empty();
    let bss_sect: u8 = if has_data { 3 } else { 2 };
    for (_, sym) in image.symbol_table.symbols.iter() {
        if sym.name.is_empty() {
            continue;
        }
        let (n_sect, n_value) = match sym.section {
            image::FinalImageSection::Text => (1u8, layout.text_address + sym.offset as u64),
            image::FinalImageSection::Data => (2u8, layout.data_address + sym.offset as u64),
            image::FinalImageSection::Bss => (bss_sect, layout.bss_address + sym.offset as u64),
            image::FinalImageSection::None => continue,
        };
        let strx = u32::try_from(strtab.len()).expect("Mach-O strtab overflow");
        if !sym.name.starts_with('_') {
            strtab.push(b'_');
        }
        strtab.extend_from_slice(sym.name.as_bytes());
        strtab.push(0);
        // nlist_64: n_strx (u32), n_type (u8 = N_SECT 0x0e), n_sect (u8), n_desc (u16), n_value (u64)
        let mut entry = [0u8; 16];
        entry[0..4].copy_from_slice(&strx.to_le_bytes());
        entry[4] = 0x0e;
        entry[5] = n_sect;
        entry[8..16].copy_from_slice(&n_value.to_le_bytes());
        nlists.extend_from_slice(&entry);
        nsyms += 1;
    }
    if nsyms == 0 {
        return (Vec::new(), Vec::new(), 0);
    }
    let aligned_strtab = file_layout::layout::align_to(strtab.len(), 8);
    strtab.resize(aligned_strtab, 0);
    (nlists, strtab, nsyms)
}

fn emit_macho_container_contents(
    mut image: FinalImage,
    code_signature_identifier: &str,
    isa: MachoIsa,
    identity: Option<&dyld_linking::load_commands::MachoDylib>,
    exports: &[image::SharedLibraryExport],
) -> Result<ExecutableImageOutput, Diagnostic> {
    if identity.is_some() != !exports.is_empty() {
        return Err(Diagnostic::error(
            "Mach-O container kind differs from its exact export roster",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
    }
    if code_signature_identifier.is_empty() || code_signature_identifier.as_bytes().contains(&0) {
        return Err(Diagnostic::error(
            "Mach-O code signature identifier must be non-empty and free of NUL bytes",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
    }
    if !image.memory.bss_alignment.is_power_of_two() {
        return Err(
            Diagnostic::error("Mach-O BSS alignment must be a nonzero power of two")
                .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed),
        );
    }
    if MachoIsa::from_format(image.target.object_format, image.target.architecture) != Some(isa) {
        return Err(Diagnostic::error(format!(
            "Mach-O {} emission cannot supply an image whose target is {:?}",
            isa.format_name(),
            image.target,
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
    }
    let imports = install_import_thunks(&mut image, isa)?;
    let import_thunks = imports.thunks;
    let dylibs = imports.dylibs;
    let data_segment = file_layout::plan::macho_data_segment_index(&image, identity.is_some());
    let segment = data_segment.unwrap_or(0);
    let rebase_info = macho_rebase_info_for_segment(&image, segment)?;
    let mut dyld_bytes =
        Vec::with_capacity(rebase_info.encoded_capacity() + bind_info_size(&import_thunks));
    rebase_info.write_to(&mut dyld_bytes);
    let bind_start = dyld_bytes.len();
    write_macho_bind_info_for_segment(&mut dyld_bytes, &import_thunks, segment)?;
    // File alignment belongs to the layout plan, outside both opcode streams.
    let (rebase_bytes, bind_info) = dyld_bytes.split_at(bind_start);
    let mut plan = file_layout::plan::plan_macho_container(
        &image,
        import_thunks.len(),
        rebase_bytes.len(),
        bind_info.len(),
        &dylibs,
        code_signature_identifier,
        isa,
        identity,
        0,
        0,
        0,
    );
    let export_bytes =
        shared_component::export_trie(&image, exports, plan.text_offset, plan.data_offset)?;
    let initial_layout = plan.final_image_layout();
    let (symtab_bytes, strtab_bytes, nsyms) = if identity.is_none() {
        build_macho_symtab(&image, &initial_layout)
    } else {
        (Vec::new(), Vec::new(), 0)
    };
    if identity.is_some() || nsyms > 0 {
        let text_offset = plan.text_offset;
        let data_offset = plan.data_offset;
        plan = file_layout::plan::plan_macho_container(
            &image,
            import_thunks.len(),
            rebase_bytes.len(),
            bind_info.len(),
            &dylibs,
            code_signature_identifier,
            isa,
            identity,
            export_bytes.len(),
            symtab_bytes.len(),
            strtab_bytes.len(),
        );
        if plan.text_offset != text_offset
            || plan.data_offset != data_offset
            || plan.data_segment_index != data_segment
        {
            return Err(Diagnostic::error(
                "Mach-O linkedit layout changed its admitted segment geometry",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
    }
    let entry_offset = if identity.is_none() {
        Some(plan.text_offset + image::final_image_entry_symbol(&image, "Mach-O")?.offset)
    } else {
        None
    };
    let layout = plan.final_image_layout();

    patch_import_thunks(&mut image, &layout, &import_thunks)?;
    image::apply_relocations(&mut image, &layout, "Mach-O direct executable")?;
    let rebase_pointers = rebase_info.validate_patched_preferred_pointers(&image, &layout)?;
    validate_import_thunk_footprints(&image, &import_thunks)?;
    let executable_regions = place_executable_regions(&image, layout)?;
    let data_regions = place_data_regions(&image, layout)?;

    let file_size = plan.code_signature_offset + plan.code_signature_size;
    let mut bytes = Vec::with_capacity(file_size);
    if identity.is_some() {
        write_macho_dylib_header(&mut bytes, plan.command_count, plan.sizeofcmds, isa);
    } else {
        write_macho_executable_header(&mut bytes, plan.command_count, plan.sizeofcmds, isa);
        write_macho_pagezero_segment(&mut bytes);
    }
    write_macho_executable_text_segment(
        &mut bytes,
        plan.text_offset,
        image.memory.text.len(),
        plan.text_file_size,
        isa.page_size(),
    );
    if plan.has_data_segment {
        write_macho_executable_data_segment(
            &mut bytes,
            plan.data_offset,
            image.memory.data.len(),
            plan.bss_address,
            image.memory.bss_size,
            plan.data_vm_size,
            image.memory.bss_alignment,
        );
    }
    if identity.is_none() {
        write_macho_load_dylinker_command(&mut bytes);
    }
    write_macho_uuid_command(&mut bytes);
    write_macho_executable_build_version_command(&mut bytes);
    if let Some(entry_offset) = entry_offset {
        write_macho_main_command(&mut bytes, entry_offset);
    }
    if let Some(identity) = identity {
        write_macho_id_dylib_command(&mut bytes, identity);
    }
    for dylib in &dylibs {
        write_macho_load_dylib_command(&mut bytes, dylib);
    }
    if plan.has_dyld_info {
        write_macho_dyld_info_command(
            &mut bytes,
            plan.rebase_offset,
            rebase_bytes.len(),
            plan.bind_offset,
            bind_info.len(),
        );
    }
    if identity.is_some() {
        write_macho_exports_trie_command(&mut bytes, plan.export_offset, export_bytes.len());
    }
    write_macho_linkedit_segment(
        &mut bytes,
        plan.linkedit_vmaddr,
        plan.linkedit_offset,
        plan.linkedit_filesize,
        plan.linkedit_vmsize,
    );
    write_macho_symtab_command(
        &mut bytes,
        plan.symtab_offset,
        nsyms,
        plan.strtab_offset,
        strtab_bytes.len(),
    );
    write_macho_dysymtab_command(&mut bytes, nsyms);
    write_macho_code_signature_command(
        &mut bytes,
        plan.code_signature_offset,
        plan.code_signature_size,
    );
    let text = plan.text_offset..plan.text_offset + image.memory.text.len();
    let data = plan.data_offset..plan.data_offset + image.memory.data.len();
    bytes.resize(plan.text_offset, 0);
    bytes.extend_from_slice(&image.memory.text);
    if plan.has_data_segment {
        bytes.resize(plan.data_offset, 0);
        bytes.extend(&image.memory.data);
    }
    bytes.resize(plan.rebase_offset, 0);
    bytes.extend_from_slice(rebase_bytes);
    bytes.resize(plan.bind_offset, 0);
    bytes.extend_from_slice(bind_info);
    bytes.resize(plan.export_offset, 0);
    bytes.extend(&export_bytes);
    if nsyms > 0 {
        bytes.resize(plan.symtab_offset, 0);
        bytes.extend(&symtab_bytes);
        bytes.resize(plan.strtab_offset, 0);
        bytes.extend(&strtab_bytes);
    }
    bytes.resize(plan.code_signature_offset, 0);
    let code_signature = code_signature::macho_ad_hoc_code_signature_for_container(
        &bytes,
        plan.text_file_size,
        code_signature_identifier,
        isa,
        identity.is_none(),
    );
    bytes.extend(code_signature);

    // Default compilation does not reparse its own container. This crate's
    // tests reparse every container they emit; retained-artifact validation
    // replays the loader mapping and object fixups independently
    // (`validate_macho_loader_mapping`, `validate_macho_object_fixups`).
    if cfg!(test) {
        dyld_linking::loader_mapping::validate_macho_container_mapping(
            &bytes,
            layout,
            &image.memory.text,
            &image.memory.data,
            image.memory.bss_size,
            isa,
            identity,
        )?;
        let import_pointers: Vec<_> = import_thunks
            .iter()
            .map(|thunk| MachoImportPointer {
                data_offset: thunk.data_offset,
                install_name: &thunk.library,
                symbol: &thunk.bind_symbol,
            })
            .collect();
        dyld_linking::loader_fixups::validate_macho_loader_fixups_for_segment(
            &bytes,
            &image.memory.data,
            &rebase_pointers,
            &import_pointers,
            data_segment.unwrap_or(0),
        )?;
        if identity.is_some() {
            shared_component::validate_export_trie(
                &bytes,
                &image,
                exports,
                plan.text_offset,
                plan.data_offset,
            )?;
        }
    }

    let bytes = image::ImageBytes::from(bytes);
    let text_bytes = text.len();
    let data_bytes = data.len();
    Ok(ExecutableImageOutput {
        final_image_layout: layout,
        final_text_bytes: bytes.slice(text),
        final_data_bytes: bytes.slice(data),
        final_import_data_bytes: Vec::new(),
        bytes,
        file_name: OMEGA_EXECUTABLE_LEAF.to_owned(),
        format: isa.format_name().to_owned(),
        text_bytes,
        data_bytes,
        bss_bytes: image.memory.bss_size,
        symbols: image.symbol_table.symbols.len(),
        imports: image.symbol_table.imports.len(),
        relocations: image.relocation_table.relocations.len(),
        executable_regions,
        data_regions,
        import_data_regions: PlacedDataRegionInventory::empty(),
    })
}
