// We emit position-independent (PIE), ad-hoc code-signed, dyld-linked Mach-O
// `MH_EXECUTE` executables (`emit_macho_executable`, `emit_macho_executable_signed`)
// and `MH_DYLIB` shared components (`emit_macho_shared_component`,
// `emit_macho_foreign_shared_library`) for macOS AArch64 and x86-64.
// Executables map a 4 GiB unmapped `__PAGEZERO` segment below
// `MACHO_EXECUTABLE_BASE = 0x1_0000_0000`, align loader segments to the ISA
// page size (16 KiB on AArch64, 4 KiB on x86-64), bind all imported symbols
// eagerly at load time through `__DATA` pointer slots, and embed a SHA-256
// `CodeDirectory` superblob at the end of `__LINKEDIT`.
//
// Emission proceeds in a strict transaction order: we validate the target,
// signing identifier, and BSS alignment; preflight the referenced dylib roster
// (capped at 15 dylibs by the 4-bit dyld bind ordinal immediate, with
// `libSystem.B.dylib` anchored at ordinal 1) before mutating `FinalImage`;
// install import thunks and pointer slots; encode the dyld rebase and bind
// opcode streams; plan all container offsets (re-planning once when an export
// trie or symtab is present and asserting segment geometry did not shift);
// patch import thunks and apply relocations; re-verify rebased pointers and
// thunk opcodes; serialize the header, load commands, segments, and
// `__LINKEDIT` payloads; and sign the completed prefix. Under `cfg!(test)`, we
// also replay the container mapping, loader fixups, and export trie against
// the finished bytes.

// We emit only referenced imports into the dylib roster, bind stream, and
// pointer slots so programs do not pull in unused macOS frameworks at load
// time. Because `LC_CODE_SIGNATURE` and `__LINKEDIT` sizes are written before
// the file bytes exist to be hashed, `code_signature_size` and
// `macho_ad_hoc_code_signature_for_container` derive both the planned extent
// and the final superblob from the same calculation over the code limit and
// signing identifier, preventing drift between load commands and the trailing
// signature blob.

// `image` supplies `FinalImage`, `OutputBuffer`, relocation application, and
// region placement; `file_layout.rs` owns `MachOImagePlan`; `dyld_linking.rs`
// owns import thunks, rebase/bind streams, load commands, and loader replay
// verifiers; `code_signature.rs` owns ad-hoc signing; and
// `shared_component/shared_component.rs` owns `MH_DYLIB` export tries and
// component emission. End-to-end tests live in `tests.rs`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub(crate) use ::wire::codec_bytes;

use diagnostics::Diagnostic;
use image::{
    ExecutableImageOutput, FinalImage, OutputBuffer, PlacedDataRegionInventory, place_data_extent,
    place_executable_extent,
};

#[path = "shared_component/shared_component.rs"]
mod shared_component;
pub use shared_component::{
    MachoComponentExport, MachoForeignSharedLibraryEmissionError, MachoForeignSharedLibraryImage,
    MachoSharedComponentEmissionError, MachoSharedComponentImage,
    emit_macho_foreign_shared_library, emit_macho_foreign_shared_library_for_platform,
    emit_macho_shared_component, emit_macho_shared_component_for_platform,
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
    bind_info_size, install_import_thunks, patch_import_thunks,
    validate_import_thunk_footprints_in_bytes, write_macho_bind_info_for_segment,
};
use dyld_linking::load_commands::{
    derive_macho_uuid, write_macho_code_signature_command, write_macho_dyld_info_command,
    write_macho_dylib_header, write_macho_dysymtab_command,
    write_macho_executable_build_version_command, write_macho_executable_data_segment,
    write_macho_executable_header, write_macho_executable_text_segment,
    write_macho_exports_trie_command, write_macho_id_dylib_command, write_macho_linkedit_segment,
    write_macho_load_dylib_command, write_macho_load_dylinker_command, write_macho_main_command,
    write_macho_pagezero_segment, write_macho_symtab_command, write_macho_uuid_command,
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
    emit_macho_program(image, Some(code_signature_identifier), 0)
}

/// Finalize the stack request before hashing the load commands.
pub fn emit_macho_program(
    image: FinalImage,
    identifier: Option<&str>,
    stack_size: u64,
) -> Result<ExecutableImageOutput, Diagnostic> {
    emit_macho_program_for_platform(image, identifier, stack_size, target::MachoPlatform::Macos)
}

/// Finalize the stack request and emit a Mach-O executable for `platform`.
pub fn emit_macho_program_for_platform(
    image: FinalImage,
    identifier: Option<&str>,
    stack_size: u64,
    platform: target::MachoPlatform,
) -> Result<ExecutableImageOutput, Diagnostic> {
    let isa = isa::macho_isa_for(image.target)?;
    emit_macho_container_contents(
        image,
        identifier.unwrap_or(OMEGA_EXECUTABLE_LEAF),
        isa,
        platform,
        Container::Executable { stack_size },
        &[],
    )
}

#[derive(Clone, Copy)]
enum Container<'a> {
    Executable { stack_size: u64 },
    Dylib(&'a dyld_linking::load_commands::MachoDylib),
}

impl<'a> Container<'a> {
    fn identity(self) -> Option<&'a dyld_linking::load_commands::MachoDylib> {
        match self {
            Self::Executable { .. } => None,
            Self::Dylib(identity) => Some(identity),
        }
    }
    fn stack_size(self) -> u64 {
        match self {
            Self::Executable { stack_size } => stack_size,
            Self::Dylib(_) => 0,
        }
    }
}

fn macho_emission_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

fn validate_macho_symtab_symbol(
    image: &FinalImage,
    symbol: &image::FinalImageSymbol,
) -> Result<(), Diagnostic> {
    if symbol.name.as_bytes().contains(&0) {
        return Err(macho_emission_error(format!(
            "Mach-O symbol `{}` contains an interior NUL byte",
            symbol.name.escape_default()
        )));
    }
    match symbol.section {
        image::FinalImageSection::Text => {
            if symbol.offset > image.memory.text.len() {
                return Err(macho_emission_error(format!(
                    "Mach-O symbol `{}` offset {} exceeds .text length {}",
                    symbol.name,
                    symbol.offset,
                    image.memory.text.len()
                )));
            }
        }
        image::FinalImageSection::Data => {
            if image.memory.data.is_empty() {
                return Err(macho_emission_error(format!(
                    "Mach-O symbol `{}` targets .data when no __data section is emitted",
                    symbol.name
                )));
            }
            if symbol.offset > image.memory.data.len() {
                return Err(macho_emission_error(format!(
                    "Mach-O symbol `{}` offset {} exceeds .data length {}",
                    symbol.name,
                    symbol.offset,
                    image.memory.data.len()
                )));
            }
        }
        image::FinalImageSection::Bss => {
            if image.memory.bss_size == 0 {
                return Err(macho_emission_error(format!(
                    "Mach-O symbol `{}` targets .bss when no __bss section is emitted",
                    symbol.name
                )));
            }
            if symbol.offset > image.memory.bss_size {
                return Err(macho_emission_error(format!(
                    "Mach-O symbol `{}` offset {} exceeds .bss size {}",
                    symbol.name, symbol.offset, image.memory.bss_size
                )));
            }
        }
        image::FinalImageSection::None => {}
    }
    Ok(())
}

fn measure_macho_symtab(image: &FinalImage) -> Result<(usize, usize, usize), Diagnostic> {
    if image.symbol_table.symbols.is_empty() {
        return Ok((0, 0, 0));
    }
    let mut strtab_len = 1usize; // Mach-O string table begins with NUL at offset 0.
    let mut symbol_count = 0usize;
    for (_, symbol) in image.symbol_table.symbols.iter() {
        if symbol.name.is_empty() || symbol.section == image::FinalImageSection::None {
            continue;
        }
        validate_macho_symtab_symbol(image, symbol)?;
        let prefix_len = usize::from(!symbol.name.starts_with('_'));
        strtab_len = strtab_len
            .checked_add(prefix_len)
            .and_then(|value| value.checked_add(symbol.name.len()))
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| macho_emission_error("Mach-O string table length overflows usize"))?;
        symbol_count = symbol_count
            .checked_add(1)
            .ok_or_else(|| macho_emission_error("Mach-O symbol count overflows usize"))?;
    }
    if symbol_count == 0 {
        return Ok((0, 0, 0));
    }
    let aligned_strtab_len = file_layout::layout::checked_align_to(strtab_len, 8)
        .ok_or_else(|| macho_emission_error("Mach-O string table alignment overflows usize"))?;
    let symtab_bytes = symbol_count
        .checked_mul(16)
        .ok_or_else(|| macho_emission_error("Mach-O symbol table size overflows usize"))?;
    if u32::try_from(aligned_strtab_len).is_err() || u32::try_from(symbol_count).is_err() {
        return Err(macho_emission_error(
            "Mach-O symbol or string table exceeds 32-bit header bounds",
        ));
    }
    Ok((symtab_bytes, aligned_strtab_len, symbol_count))
}

fn write_macho_symtab_into(
    output: &mut OutputBuffer,
    image: &FinalImage,
    layout: &image::FinalImageLayout,
    symtab_offset: usize,
    strtab_offset: usize,
    strtab_len: usize,
) -> Result<(), Diagnostic> {
    // Mach-O section indices are 1-based across all segments: 1 = `__text`,
    // 2 = `__data` (when present) or `__bss`, 3 = `__bss` when `__data` exists.
    let has_data = !image.memory.data.is_empty();
    let bss_section: u8 = if has_data { 3 } else { 2 };

    output.pad_to(symtab_offset);
    let mut string_offset = 1usize;
    for (_, symbol) in image.symbol_table.symbols.iter() {
        if symbol.name.is_empty() || symbol.section == image::FinalImageSection::None {
            continue;
        }
        validate_macho_symtab_symbol(image, symbol)?;
        let offset_u64 = u64::try_from(symbol.offset).map_err(|_| {
            macho_emission_error(format!(
                "Mach-O symbol `{}` offset overflows u64",
                symbol.name
            ))
        })?;
        let (section_index, symbol_value) = match symbol.section {
            image::FinalImageSection::Text => (
                1u8,
                layout.text_address.checked_add(offset_u64).ok_or_else(|| {
                    macho_emission_error(format!(
                        "Mach-O symbol `{}` virtual address overflows u64",
                        symbol.name
                    ))
                })?,
            ),
            image::FinalImageSection::Data => (
                2u8,
                layout.data_address.checked_add(offset_u64).ok_or_else(|| {
                    macho_emission_error(format!(
                        "Mach-O symbol `{}` virtual address overflows u64",
                        symbol.name
                    ))
                })?,
            ),
            image::FinalImageSection::Bss => (
                bss_section,
                layout.bss_address.checked_add(offset_u64).ok_or_else(|| {
                    macho_emission_error(format!(
                        "Mach-O symbol `{}` virtual address overflows u64",
                        symbol.name
                    ))
                })?,
            ),
            image::FinalImageSection::None => continue,
        };
        let strx = u32::try_from(string_offset)
            .map_err(|_| macho_emission_error("Mach-O string table offset overflows u32"))?;
        // nlist_64: n_strx (u32), n_type (u8 = N_SECT 0x0e), n_sect (u8), n_desc (u16), n_value (u64)
        output.write_u32_le(strx);
        output.write_u8(0x0e);
        output.write_u8(section_index);
        output.write_u16_le(0);
        output.write_u64_le(symbol_value);

        let prefix_len = usize::from(!symbol.name.starts_with('_'));
        string_offset = string_offset
            .checked_add(prefix_len)
            .and_then(|value| value.checked_add(symbol.name.len()))
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| macho_emission_error("Mach-O string table offset overflows usize"))?;
    }

    let strtab_end = strtab_offset
        .checked_add(strtab_len)
        .ok_or_else(|| macho_emission_error("Mach-O string table end offset overflows usize"))?;
    output.pad_to(strtab_offset);
    output.write_u8(0);
    for (_, symbol) in image.symbol_table.symbols.iter() {
        if symbol.name.is_empty() || symbol.section == image::FinalImageSection::None {
            continue;
        }
        if !symbol.name.starts_with('_') {
            output.write_u8(b'_');
        }
        output.write_bytes(symbol.name.as_bytes());
        output.write_u8(0);
    }
    output.pad_to(strtab_end);
    Ok(())
}

fn emit_macho_container_contents(
    mut image: FinalImage,
    code_signature_identifier: &str,
    isa: MachoIsa,
    platform: target::MachoPlatform,
    container: Container<'_>,
    exports: &[image::SharedLibraryExport],
) -> Result<ExecutableImageOutput, Diagnostic> {
    let identity = container.identity();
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
    let stack_size = container.stack_size();
    if !stack_size.is_multiple_of(target::LOADER_STACK_HEADROOM_BYTES)
        || stack_size > i64::MAX as u64
    {
        return Err(macho_emission_error(format!(
            "Mach-O LC_MAIN stack size {stack_size} is not aligned to {} bytes or exceeds i64::MAX",
            target::LOADER_STACK_HEADROOM_BYTES
        )));
    }
    if MachoIsa::from_format(image.target.object_format, image.target.architecture) != Some(isa) {
        return Err(Diagnostic::error(format!(
            "Mach-O {} emission cannot supply an image whose target is {:?}",
            isa.format_name(),
            image.target,
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
    }
    let imports = install_import_thunks(&mut image, isa, platform)?;
    let import_thunks = imports.thunks;
    let dylibs = imports.dylibs;
    let data_segment = file_layout::plan::macho_data_segment_index(&image, identity.is_some());
    let segment = data_segment.unwrap_or(0);
    let rebase_info = macho_rebase_info_for_segment(&image, segment)?;
    let mut dyld_bytes =
        Vec::with_capacity(rebase_info.encoded_capacity() + bind_info_size(&import_thunks) + 16);
    rebase_info.write_to(&mut dyld_bytes);
    // Apple `ld64` and `bitcode_strip` require `__LINKEDIT` tables to be
    // contiguous with zero unattributed gaps before `LC_SYMTAB.symoff`; pad
    // non-empty opcode streams to 8 bytes with trailing `0x00` (`DONE`).
    while !dyld_bytes.is_empty() && !dyld_bytes.len().is_multiple_of(8) {
        dyld_bytes.push(0);
    }
    let bind_start = dyld_bytes.len();
    write_macho_bind_info_for_segment(&mut dyld_bytes, &import_thunks, segment)?;
    while dyld_bytes.len() > bind_start && !(dyld_bytes.len() - bind_start).is_multiple_of(8) {
        dyld_bytes.push(0);
    }
    let (rebase_bytes, bind_info) = dyld_bytes.split_at(bind_start);
    if data_segment.is_none() && (!rebase_bytes.is_empty() || !bind_info.is_empty()) {
        return Err(macho_emission_error(
            "Mach-O dyld rebase or bind opcodes require an emitted __DATA segment",
        ));
    }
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
    )?;
    let export_bytes =
        shared_component::export_trie(&image, exports, plan.text_offset, plan.data_offset)?;
    let (symtab_len, strtab_len, nsyms) = if identity.is_none() {
        measure_macho_symtab(&image)?
    } else {
        (0, 0, 0)
    };
    // Export tries depend on `plan.text_offset` and `plan.data_offset`, so we
    // plan once with zero export/symtab sizes, encode those payloads, and
    // re-plan. Because both live in `__LINKEDIT` after `__TEXT` and `__DATA`,
    // re-planning must leave earlier segment geometry unchanged.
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
            symtab_len,
            strtab_len,
        )?;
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
        let entry_symbol = image::final_image_entry_symbol(&image, "Mach-O")?;
        let entry_align = isa.entry_alignment() as usize;
        if !entry_symbol.offset.is_multiple_of(entry_align) {
            return Err(macho_emission_error(format!(
                "Mach-O entry symbol offset {} is not aligned to {entry_align} bytes",
                entry_symbol.offset
            )));
        }
        if entry_symbol
            .offset
            .checked_add(entry_align)
            .is_none_or(|end| end > image.memory.text.len())
        {
            return Err(macho_emission_error(format!(
                "Mach-O entry symbol offset {} exceeds .text length {}",
                entry_symbol.offset,
                image.memory.text.len()
            )));
        }
        Some(
            plan.text_offset
                .checked_add(entry_symbol.offset)
                .ok_or_else(|| macho_emission_error("Mach-O entry file offset overflows usize"))?,
        )
    } else {
        None
    };
    let layout = plan.final_image_layout();

    patch_import_thunks(&mut image, &layout, &import_thunks)?;

    let file_size = plan
        .code_signature_offset
        .checked_add(plan.code_signature_size)
        .ok_or_else(|| macho_emission_error("Mach-O output file size overflows usize"))?;
    let mut output =
        OutputBuffer::with_capacity(file_size, image.relocation_table.relocations.len());
    if identity.is_some() {
        write_macho_dylib_header(&mut output, plan.command_count, plan.sizeofcmds, isa)?;
    } else {
        write_macho_executable_header(&mut output, plan.command_count, plan.sizeofcmds, isa)?;
        write_macho_pagezero_segment(&mut output);
    }
    write_macho_executable_text_segment(
        &mut output,
        plan.text_offset,
        image.memory.text.len(),
        plan.text_file_size,
        isa.page_size(),
    )?;
    if plan.has_data_segment {
        write_macho_executable_data_segment(
            &mut output,
            plan.data_offset,
            image.memory.data.len(),
            plan.bss_address,
            image.memory.bss_size,
            plan.data_vm_size,
            image.memory.bss_alignment,
        )?;
    }
    if identity.is_none() {
        write_macho_load_dylinker_command(&mut output);
    }
    let uuid_bytes_offset = write_macho_uuid_command(&mut output);
    write_macho_executable_build_version_command(&mut output, platform);
    if let Some(entry_offset) = entry_offset {
        write_macho_main_command(&mut output, entry_offset, container.stack_size())?;
    }
    if let Some(identity) = identity {
        write_macho_id_dylib_command(&mut output, identity)?;
    }
    for dylib in &dylibs {
        write_macho_load_dylib_command(&mut output, dylib)?;
    }
    if plan.has_dyld_info {
        write_macho_dyld_info_command(
            &mut output,
            plan.rebase_offset,
            rebase_bytes.len(),
            plan.bind_offset,
            bind_info.len(),
        )?;
    }
    if identity.is_some() {
        write_macho_exports_trie_command(&mut output, plan.export_offset, export_bytes.len())?;
    }
    write_macho_linkedit_segment(
        &mut output,
        plan.linkedit_vmaddr,
        plan.linkedit_offset,
        plan.linkedit_filesize,
        plan.linkedit_vmsize,
    )?;
    write_macho_symtab_command(
        &mut output,
        plan.symtab_offset,
        nsyms,
        plan.strtab_offset,
        strtab_len,
    )?;
    write_macho_dysymtab_command(&mut output, nsyms)?;
    write_macho_code_signature_command(
        &mut output,
        plan.code_signature_offset,
        plan.code_signature_size,
    )?;
    let text_end = plan
        .text_offset
        .checked_add(image.memory.text.len())
        .ok_or_else(|| macho_emission_error("Mach-O .text range overflows usize"))?;
    let data_end = plan
        .data_offset
        .checked_add(image.memory.data.len())
        .ok_or_else(|| macho_emission_error("Mach-O .data range overflows usize"))?;
    let text = plan.text_offset..text_end;
    let data = plan.data_offset..data_end;
    output.pad_to(plan.text_offset);
    output.write_bytes(&image.memory.text);
    if plan.has_data_segment {
        output.pad_to(plan.data_offset);
        output.write_bytes(&image.memory.data);
    }
    output.record_final_image_relocations(
        &image,
        &layout,
        text.start,
        data.start,
        "Mach-O direct executable",
    )?;
    output.apply_fixups(
        image.target.architecture,
        [0, text.start, data.start],
        [0, layout.text_address, layout.data_address],
        "Mach-O direct executable",
    )?;
    let relocated_data: &[u8] = if plan.has_data_segment {
        &output.as_bytes()[data.clone()]
    } else {
        &[]
    };
    let rebase_pointers =
        rebase_info.validate_patched_preferred_pointers_in_data(&image, relocated_data, &layout)?;
    validate_import_thunk_footprints_in_bytes(
        &image,
        &output.as_bytes()[text.clone()],
        &import_thunks,
    )?;
    output.pad_to(plan.rebase_offset);
    output.write_bytes(rebase_bytes);
    output.pad_to(plan.bind_offset);
    output.write_bytes(bind_info);
    output.pad_to(plan.export_offset);
    output.write_bytes(&export_bytes);
    if nsyms > 0 {
        write_macho_symtab_into(
            &mut output,
            &image,
            &layout,
            plan.symtab_offset,
            plan.strtab_offset,
            strtab_len,
        )?;
    }
    output.pad_to(plan.code_signature_offset);
    let exec_regions = std::mem::take(&mut image.executable_regions);
    let data_regions_input = std::mem::take(&mut image.data_regions);
    let (image_uuid, (executable_regions, data_regions)) =
        if worker_budget::current_workers() > 1 && text.len() >= 64 * 1024 {
            let container_bytes = output.as_bytes();
            let text_bytes = &container_bytes[text.clone()];
            let data_bytes = if plan.has_data_segment {
                &container_bytes[data.clone()]
            } else {
                &[]
            };
            worker_budget::join(
                || derive_macho_uuid(container_bytes),
                || {
                    worker_budget::join(
                        || place_executable_extent(text_bytes, exec_regions, layout.text_address),
                        || {
                            place_data_extent(
                                data_bytes,
                                data_regions_input,
                                layout.data_address,
                                "initialized-data",
                            )
                        },
                    )
                },
            )
        } else {
            let container_bytes = output.as_bytes();
            let image_uuid = derive_macho_uuid(container_bytes);
            let executable_regions = place_executable_extent(
                &container_bytes[text.clone()],
                exec_regions,
                layout.text_address,
            );
            let data_regions = place_data_extent(
                if plan.has_data_segment {
                    &container_bytes[data.clone()]
                } else {
                    &[]
                },
                data_regions_input,
                layout.data_address,
                "initialized-data",
            );
            (image_uuid, (executable_regions, data_regions))
        };
    let executable_regions = executable_regions?;
    let data_regions = data_regions?;
    output
        .write_at(uuid_bytes_offset, &image_uuid)
        .ok_or_else(|| macho_emission_error("Mach-O LC_UUID patch offset out of bounds"))?;
    let code_signature = code_signature::macho_ad_hoc_code_signature_for_container(
        output.as_bytes(),
        plan.text_file_size,
        code_signature_identifier,
        isa,
        identity.is_none(),
    )?;
    output.write_bytes(&code_signature);

    // Default compilation does not reparse its own container. This crate's
    // tests reparse every container they emit; retained-artifact validation
    // replays the loader mapping and object fixups independently
    // (`validate_macho_loader_mapping`, `validate_macho_object_fixups`).
    if cfg!(test) {
        let container_bytes = output.as_bytes();
        let relocated_text = &container_bytes[text.clone()];
        let relocated_data = if plan.has_data_segment {
            &container_bytes[data.clone()]
        } else {
            &[]
        };
        dyld_linking::loader_mapping::validate_macho_container_mapping(
            container_bytes,
            layout,
            relocated_text,
            relocated_data,
            image.memory.bss_size,
            isa,
            container,
            Some(platform),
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
            container_bytes,
            relocated_data,
            &rebase_pointers,
            &import_pointers,
            data_segment.unwrap_or(0),
        )?;
        if identity.is_some() {
            shared_component::validate_export_trie(
                container_bytes,
                &image,
                exports,
                plan.text_offset,
                plan.data_offset,
            )?;
        }
    }

    let bytes = output.into_image_bytes();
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
