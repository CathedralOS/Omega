//! Emit 64-bit PE32+ executables and shared component DLLs from a [`FinalImage`].
//!
//! Internal PE modules stay private:
//! ```compile_fail,E0603
//! use image_pe::unwind_records;
//! ```

// We emit 64-bit PE32+ executables (`emit_pe_executable`), Omega shared
// component DLLs (`emit_pe_shared_component`), and foreign shared library DLLs
// (`emit_pe_foreign_shared_library`) for Windows x86-64 and Windows ARM64 from
// a format-neutral `FinalImage`. PE emission maintains two alignments
// simultaneously (`SECTION_ALIGNMENT = 0x1000` in memory and
// `FILE_ALIGNMENT = 0x200` on disk) over `IMAGE_BASE = 0x1_4000_0000` with
// `.text` anchored at RVA `0x1000` and optional `.rdata`, `.data`, `.reloc`,
// and `.bss` sections emitted only when non-empty.
//
// We execute the eight emission steps in a strict dependency order:
// 1. Install the ISA's encoded import thunks (x86-64 `jmp [rip+disp32]`,
//    AArch64 `adrp`/`ldr`/`br` through x16) at the end of `.text`.
// 2. Compute the `.rdata` RVA immediately after `.text`.
// 3. Build the `.rdata` import directory, lookup tables, and IAT against that
//    RVA, then append the export directory (for DLLs) and the `.xdata`/`.pdata`
//    unwind tables (`unwind`) for every function that moves the stack pointer
//    or saves a preserved register.
// 4. Plan all section RVAs, raw file offsets, and base-relocation (`.reloc`)
//    blocks in a single layout pass.
// 5. Point each import thunk at its IAT slot.
// 6. Record and apply `FinalImage` relocations (plus deferred `.data` export
//    RVAs) across `.text`, `.rdata`, and `.data`.
// 7. Re-verify import thunk instructions and state-footprint evidence after
//    relocation.
// 8. Place executable, initialized-data, and `.rdata` import-slot inventories.

// We place the import directory, export directory, unwind tables, and IAT
// inside `.rdata` and reference them via the PE optional header's data
// directories rather than emitting separate `.idata`/`.edata`/`.pdata`
// sections. That matches modern Windows linker layout and lets a single
// section-planning pass fix every RVA once `.rdata` size is known. Base
// relocations in `.reloc` record only site offsets (`IMAGE_REL_BASED_DIR64`),
// making `.reloc` independent of the relocated values computed in step 6 and
// enabling `IMAGE_DLLCHARACTERISTICS_DYNAMIC_BASE` (ASLR) whenever relocation
// records are present.

// `image` supplies `FinalImage`, `OutputBuffer` relocation fixups, and region
// placement; `image-emission` invokes `emit_pe_executable` for direct Windows
// executables and the shared-component/foreign-library entry points for DLLs.
// The Windows subsystem word (`console`, `gui`, or `efi_application`) is passed
// as a parameter so all PE32+ targets share this container pipeline.

#![cfg_attr(not(test), forbid(unsafe_code))]
#![deny(clippy::wildcard_enum_match_arm)]

mod windows_provider;
pub use windows_provider::emit_windows_internet_provider;

use diagnostics::Diagnostic;
use image::{
    ExecutableImageOutput, FinalDataRegion, FinalDataRegionOrigin, FinalImage, OutputBuffer,
    PlacedDataRegionInventory, place_data_extent, place_executable_extent,
};

mod bytes {
    pub(crate) use ::wire::codec_bytes::write_u32;

    pub(crate) fn write_u16_at(bytes: &mut [u8], offset: usize, value: u16) {
        bytes[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
    }

    pub(crate) fn write_u32_at(bytes: &mut [u8], offset: usize, value: u32) {
        bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }

    pub(crate) fn write_u64_at(bytes: &mut [u8], offset: usize, value: u64) {
        bytes[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
    }
}

mod constants {
    pub(crate) const DOS_HEADER_SIZE: usize = 0x80; // 64-byte DOS header + zeroed stub so PE signature lands at 0x80.
    pub(crate) const COFF_HEADER_SIZE: usize = 20;
    pub(crate) const OPTIONAL_HEADER_SIZE: usize = 240; // PE32+ optional header with 16 data directories.
    pub(crate) const SECTION_HEADER_SIZE: usize = 40;
    pub(crate) const IMAGE_BASE: u64 = 0x1_4000_0000; // Default 64-bit Windows executable preferred base.
    pub(crate) const SECTION_ALIGNMENT: usize = 0x1000; // 4 KiB virtual page alignment.
    pub(crate) const FILE_ALIGNMENT: usize = 0x200; // 512-byte on-disk sector alignment.
    pub(crate) const TEXT_RVA: u32 = 0x1000; // `.text` always begins on the first page after headers.
}

mod headers;
mod imports;
#[path = "sections/sections.rs"]
mod sections;
mod shared_component;
#[path = "unwind/unwind.rs"]
mod unwind;
mod unwind_records;

pub use shared_component::{
    PeComponentExport, PeForeignSharedLibraryEmissionError, PeForeignSharedLibraryImage,
    PeSharedComponentEmissionError, PeSharedComponentImage, emit_pe_foreign_shared_library,
    emit_pe_shared_component,
};
pub use unwind_records::{PeFunctionFrame, read_pe_function_frames};

use constants::{IMAGE_BASE, TEXT_RVA};
use headers::{PeHeaderInput, write_dos_header, write_pe_headers, write_section_header};
use imports::{
    PeIsa, build_import_table, install_import_thunks, patch_import_thunks,
    validate_import_thunk_footprints_in_bytes,
};
use sections::{plan_pe_sections, rdata_rva_after_text};

pub(crate) fn pe_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
}

fn pe_layout_overflow(what: &str) -> Diagnostic {
    pe_error(format!("PE `{what}` layout overflows"))
}

fn checked_align_4(offset: usize, what: &str) -> Result<usize, Diagnostic> {
    offset
        .checked_next_multiple_of(4)
        .ok_or_else(|| pe_layout_overflow(what))
}

fn checked_offset_add(base: usize, delta: usize, what: &str) -> Result<usize, Diagnostic> {
    base.checked_add(delta)
        .ok_or_else(|| pe_layout_overflow(what))
}

pub(crate) enum PeImageKind<'a> {
    Executable {
        stack_reserve: u64,
    },
    SharedComponent {
        exports: &'a [PeComponentExport],
    },
    ForeignSharedLibrary {
        library_name: &'a [u8],
        exports: &'a [image::SharedLibraryExport],
    },
}

/// `stack_reserve` is the initial thread's stack reserve, which hosted entry
/// planning sizes to the checked frames that run on it.
pub fn emit_pe_executable(
    mut image: FinalImage,
    subsystem: u16,
    stack_reserve: u64,
) -> Result<ExecutableImageOutput, Diagnostic> {
    emit_pe(
        &mut image,
        subsystem,
        PeImageKind::Executable { stack_reserve },
    )
}

pub(crate) fn emit_pe(
    image: &mut FinalImage,
    subsystem: u16,
    kind: PeImageKind<'_>,
) -> Result<ExecutableImageOutput, Diagnostic> {
    let isa = PeIsa::of(image.target)?;
    let import_thunks = install_import_thunks(image, subsystem)?;
    let rdata_rva = rdata_rva_after_text(image)?;
    let import_table = build_import_table(&import_thunks, rdata_rva)?;
    let mut rdata_cursor = import_table.bytes.len();
    let mut export_chunk: Option<(usize, Vec<u8>)> = None;
    let mut data_export_patches: Vec<(usize, u32)> = Vec::new();
    let (export_directory_rva, export_directory_size) = match &kind {
        PeImageKind::Executable { .. } => (0, 0),
        PeImageKind::SharedComponent { exports } => {
            let aligned = checked_align_4(rdata_cursor, ".rdata export directory")?;
            let directory_rva = shared_component::directory_rva_of(rdata_rva, aligned)?;
            let export_bytes =
                shared_component::export_directory_bytes(image, exports, directory_rva)?;
            let size = export_bytes.len();
            rdata_cursor = checked_offset_add(aligned, size, ".rdata export directory")?;
            export_chunk = Some((aligned, export_bytes));
            (directory_rva, size)
        }
        PeImageKind::ForeignSharedLibrary {
            library_name,
            exports,
        } => {
            let aligned = checked_align_4(rdata_cursor, ".rdata export directory")?;
            let directory_rva = shared_component::directory_rva_of(rdata_rva, aligned)?;
            let (export_bytes, patches) = shared_component::foreign_export_directory_bytes(
                image,
                library_name,
                exports,
                directory_rva,
            )?;
            data_export_patches.reserve(patches.len());
            for (local_offset, symbol_offset) in patches {
                let patch_offset =
                    checked_offset_add(aligned, local_offset, ".rdata export patch")?;
                data_export_patches.push((patch_offset, symbol_offset));
            }
            let size = export_bytes.len();
            rdata_cursor = checked_offset_add(aligned, size, ".rdata export directory")?;
            export_chunk = Some((aligned, export_bytes));
            (directory_rva, size)
        }
    };
    let unwind_offset = checked_align_4(rdata_cursor, ".rdata unwind directory")?;
    let unwind = unwind::build_unwind_tables(
        image,
        isa,
        shared_component::directory_rva_of(rdata_rva, unwind_offset)?,
    )?;
    let (exception_directory_rva, exception_directory_size) = if unwind.is_empty() {
        (0, 0)
    } else {
        rdata_cursor =
            checked_offset_add(unwind_offset, unwind.bytes.len(), ".rdata unwind tables")?;
        let directory_offset = checked_offset_add(
            unwind_offset,
            unwind.directory_offset,
            ".rdata exception directory",
        )?;
        (
            shared_component::directory_rva_of(rdata_rva, directory_offset)?,
            unwind.directory_size,
        )
    };
    let sections = plan_pe_sections(image, rdata_cursor)?;
    let layout = sections.final_image_layout();

    patch_import_thunks(image, &layout, &import_thunks, &import_table)?;

    let import_data_regions = if import_table.bytes.is_empty() {
        PlacedDataRegionInventory::empty()
    } else {
        let slots = import_thunks
            .iter()
            .zip(import_table.iat_table_offsets.iter().copied())
            .map(|(thunk, table_offset)| FinalDataRegion {
                origin: FinalDataRegionOrigin::ImportBindingSlot,
                section_offset: table_offset,
                byte_count: 8,
                symbol: thunk.symbol.clone(),
            })
            .collect();
        place_data_extent(
            &import_table.bytes,
            slots,
            IMAGE_BASE + u64::from(sections.rdata_rva),
            "import data",
        )?
    };

    let entry_rva = match &kind {
        PeImageKind::Executable { .. } => {
            let entry_symbol = image::final_image_entry_symbol(image, "PE")?;
            let min_width = match isa {
                PeIsa::Aarch64 => 4usize,
                PeIsa::X86_64 => 1usize,
            };
            if isa == PeIsa::Aarch64 && !entry_symbol.offset.is_multiple_of(4) {
                return Err(pe_error(format!(
                    "PE ARM64 entry symbol `{}` offset {} is not 4-byte aligned",
                    entry_symbol.name, entry_symbol.offset
                )));
            }
            if entry_symbol
                .offset
                .checked_add(min_width)
                .is_none_or(|end| end > image.memory.text.len())
            {
                return Err(pe_error(format!(
                    "PE entry symbol `{}` offset {} lies outside .text length {}",
                    entry_symbol.name,
                    entry_symbol.offset,
                    image.memory.text.len()
                )));
            }
            u32::try_from(entry_symbol.offset)
                .ok()
                .and_then(|value| TEXT_RVA.checked_add(value))
                .ok_or_else(|| pe_error("PE entry RVA overflows"))?
        }
        PeImageKind::SharedComponent { .. } | PeImageKind::ForeignSharedLibrary { .. } => 0,
    };
    let file_characteristics = match &kind {
        // IMAGE_FILE_EXECUTABLE_IMAGE | IMAGE_FILE_LARGE_ADDRESS_AWARE
        PeImageKind::Executable { .. } => 0x0022,
        // Above plus IMAGE_FILE_DLL (0x2000).
        PeImageKind::SharedComponent { .. } | PeImageKind::ForeignSharedLibrary { .. } => 0x2022,
    };

    let (reloc_directory_rva, reloc_directory_size) = if sections.has_reloc {
        (sections.reloc_rva, sections.reloc.bytes.len())
    } else {
        (0, 0)
    };

    let file_size = checked_offset_add(sections.reloc_raw, sections.reloc_raw_size, "image file")?;
    let size_of_initialized_data = checked_offset_add(
        sections.rdata_raw_size,
        sections.data_raw_size,
        "initialized data",
    )?;
    let mut output = OutputBuffer::with_ram_capacity(file_size, data_export_patches.len())?;
    write_dos_header(&mut output);
    write_pe_headers(
        &mut output,
        PeHeaderInput {
            isa,
            section_count: sections.section_count,
            entry_rva,
            size_of_code: sections.text_raw_size,
            size_of_initialized_data,
            size_of_image: sections.size_of_image,
            size_of_headers: sections.headers_size,
            import_directory_rva: import_table.import_directory_rva,
            import_directory_size: import_table.import_directory_size,
            iat_rva: import_table.iat_rva,
            iat_size: import_table.iat_size,
            reloc_directory_rva,
            reloc_directory_size,
            has_reloc: sections.has_reloc,
            subsystem,
            file_characteristics,
            stack_reserve: match &kind {
                PeImageKind::Executable { stack_reserve } => *stack_reserve,
                PeImageKind::SharedComponent { .. } | PeImageKind::ForeignSharedLibrary { .. } => {
                    target::WINDOWS_LOADER_STACK_RESERVE_BYTES
                }
            },
            export_directory_rva,
            export_directory_size,
            exception_directory_rva,
            exception_directory_size,
        },
    )?;
    write_section_header(
        &mut output,
        ".text",
        sections.text_virtual_size,
        TEXT_RVA,
        sections.text_raw_size,
        sections.text_raw,
        0x6000_0020,
    )?;
    if sections.has_rdata {
        write_section_header(
            &mut output,
            ".rdata",
            sections.rdata_virtual_size,
            sections.rdata_rva,
            sections.rdata_raw_size,
            sections.rdata_raw,
            0x4000_0040,
        )?;
    }
    if sections.has_data {
        write_section_header(
            &mut output,
            ".data",
            image.memory.data.len(),
            sections.data_rva,
            sections.data_raw_size,
            sections.data_raw,
            0xc000_0040,
        )?;
    }
    if sections.has_reloc {
        write_section_header(
            &mut output,
            ".reloc",
            sections.reloc.bytes.len(),
            sections.reloc_rva,
            sections.reloc_raw_size,
            sections.reloc_raw,
            0x4200_0040,
        )?;
    }
    if sections.has_bss {
        write_section_header(
            &mut output,
            ".bss",
            image.memory.bss_size,
            sections.bss_rva,
            0,
            0,
            0xc000_0080,
        )?;
    }

    output.pad_to(sections.text_raw);
    let text = sections.text_raw..sections.text_raw + image.memory.text.len();
    let data = sections.data_raw..sections.data_raw + image.memory.data.len();
    output.write_bytes(&image.memory.text);
    output.pad_to(sections.text_raw + sections.text_raw_size);
    if sections.has_rdata {
        output.pad_to(sections.rdata_raw);
        output.write_bytes(&import_table.bytes);
        if let Some((export_offset, export_bytes)) = &export_chunk {
            output.pad_to(sections.rdata_raw + export_offset);
            output.write_bytes(export_bytes);
        }
        if !unwind.is_empty() {
            output.pad_to(sections.rdata_raw + unwind_offset);
            output.write_bytes(&unwind.bytes);
        }
        output.pad_to(sections.rdata_raw + sections.rdata_raw_size);
    }
    if sections.has_data {
        output.pad_to(sections.data_raw);
        output.write_bytes(&image.memory.data);
        output.pad_to(sections.data_raw + sections.data_raw_size);
    }
    if sections.has_reloc {
        output.pad_to(sections.reloc_raw);
        output.write_bytes(&sections.reloc.bytes);
        output.pad_to(sections.reloc_raw + sections.reloc_raw_size);
    }

    // Foreign `.data` export RVAs could not be filled during step 3 because
    // `sections.data_rva` depends on the final `.rdata` size; patch them now.
    for (export_patch_offset, export_symbol_offset) in data_export_patches {
        let rva = sections
            .data_rva
            .checked_add(export_symbol_offset)
            .ok_or_else(|| pe_error("PE data export RVA overflows"))?;
        let file_offset = checked_offset_add(
            sections.rdata_raw,
            export_patch_offset,
            ".rdata export patch",
        )?;
        output.record_u32_patch(file_offset, rva)?;
    }
    output.relocate(
        image,
        &layout,
        text.start,
        data.start,
        "PE direct executable",
    )?;
    output.apply_fixups(
        image.target.architecture,
        [0, text.start, data.start],
        [0, layout.text_address, layout.data_address],
        "PE direct executable",
    )?;
    validate_import_thunk_footprints_in_bytes(
        image,
        &output.as_bytes()[text.clone()],
        &import_thunks,
    )?;
    let executable_regions = place_executable_extent(
        &output.as_bytes()[text.clone()],
        std::mem::take(&mut image.executable_regions),
        layout.text_address,
    )?;
    let data_regions = place_data_extent(
        &output.as_bytes()[data.clone()],
        std::mem::take(&mut image.data_regions),
        layout.data_address,
        "initialized-data",
    )?;

    let bytes = output.into_image_bytes()?;
    let text_bytes = text.len();
    let data_bytes = data.len();
    Ok(ExecutableImageOutput {
        final_image_layout: layout,
        final_text_bytes: bytes.slice(text),
        final_data_bytes: bytes.slice(data),
        final_import_data_bytes: import_table.bytes,
        bytes,
        file_name: "omega-program.exe".into(),
        format: isa.format_name().into(),
        text_bytes,
        data_bytes,
        bss_bytes: image.memory.bss_size,
        symbols: image.symbol_table.symbols.len(),
        imports: image.symbol_table.imports.len(),
        relocations: image.relocation_table.relocations.len(),
        executable_regions,
        data_regions,
        import_data_regions,
    })
}

#[cfg(test)]
pub(crate) mod test_helpers {
    use crate::emit_pe_executable;
    use arena::Handle;
    use diagnostics::{Diagnostic, NativeRefusalKind, RefusalKind};
    use image::{
        ExecutableImageOutput, FinalImage, FinalImageMemory, FinalImageSection, FinalImageSymbol,
    };
    use target::{Architecture, NativeTarget};

    pub(crate) fn read_u16(bytes: &[u8], offset: usize) -> u16 {
        u16::from_le_bytes(bytes[offset..offset + 2].try_into().unwrap())
    }

    pub(crate) fn read_u32(bytes: &[u8], offset: usize) -> u32 {
        u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
    }

    pub(crate) fn read_u64(bytes: &[u8], offset: usize) -> u64 {
        u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
    }

    pub(crate) fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
        haystack
            .windows(needle.len())
            .any(|window| window == needle)
    }

    pub(crate) fn emit_default_pe(image: FinalImage) -> Result<ExecutableImageOutput, Diagnostic> {
        emit_pe_executable(image, 3, target::WINDOWS_LOADER_STACK_RESERVE_BYTES)
    }

    pub(crate) fn assert_native_refusal(diagnostic: &Diagnostic, expected: NativeRefusalKind) {
        assert_eq!(diagnostic.refusal_kind, Some(RefusalKind::Native(expected)));
    }

    pub(crate) fn returning_image_for(target: NativeTarget) -> FinalImage {
        let text = match target.architecture {
            // mov eax, 42; ret
            Architecture::X86_64 => vec![0xb8, 42, 0, 0, 0, 0xc3],
            // mov w0, #42; ret
            Architecture::Aarch64 => vec![0x40, 0x05, 0x80, 0x52, 0xc0, 0x03, 0x5f, 0xd6],
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {
                unreachable!("PE tests only cover x86-64 and AArch64")
            }
        };
        let mut image = FinalImage::with_capacity(
            target,
            FinalImageMemory {
                text,
                ..Default::default()
            },
            Handle::invalid(),
            1,
            0,
            0,
        );
        image.symbol_table.entry_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "entry".into(),
            section: FinalImageSection::Text,
            offset: 0,
            size: image.memory.text.len(),
            kind: native_object::SymbolKind::Function,
        });
        image
    }
}

#[cfg(test)]
mod tests;
