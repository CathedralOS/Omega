//! Emit 64-bit PE32+ executables and shared component DLLs from a [`FinalImage`].
//!
//! Internal PE modules stay private:
//! ```compile_fail,E0603
//! use image_pe::unwind_records;
//! ```

/*
We emit 64-bit PE32+ executables (`emit_pe_executable`) and shared component
DLLs (`emit_pe_shared_component`) for Windows x86-64 and Windows ARM64 from
a format-neutral `FinalImage`. PE emission maintains two alignments
simultaneously (`SECTION_ALIGNMENT = 0x1000` in memory and
`FILE_ALIGNMENT = 0x200` on disk) over `IMAGE_BASE = 0x1_4000_0000` with `.text`
anchored at RVA `0x1000` and optional `.rdata`, `.data`, `.reloc`, and `.bss`
sections emitted only when non-empty.

We execute the eight emission steps in a strict dependency order:
1. Install the ISA's encoded import thunks (x86-64 `jmp [rip+disp32]`, AArch64
   `adrp`/`ldr`/`br` through x16) at the end of `.text`.
2. Compute the `.rdata` RVA immediately after `.text`.
3. Build the `.rdata` import directory, lookup tables, and IAT against that RVA,
   then append the export directory and the `.xdata`/`.pdata` unwind tables
   (`unwind`) for every function that moves the stack pointer or saves a
   preserved register.
4. Plan all section RVAs, raw file offsets, and base-relocation (`.reloc`)
   blocks in a single layout pass.
5. Point each import thunk at its IAT slot.
6. Apply `FinalImage` relocations across `.text` and `.data`.
7. Re-verify import thunk instructions and state-footprint evidence after relocation.
8. Place executable, initialized-data, and `.rdata` import-slot inventories.
*/

/*
We place the import directory and IAT inside `.rdata` and reference them via
the PE optional header's data directories rather than emitting a separate
`.idata` section, matching modern Windows linker layout and allowing a single
section-planning pass. Base relocations in `.reloc` record only site offsets
(`IMAGE_REL_BASED_DIR64`), making `.reloc` independent of the relocated values
computed in step 6 and enabling `IMAGE_DLLCHARACTERISTICS_DYNAMIC_BASE` (ASLR)
whenever relocation records are present.
*/

/*
`image` supplies `FinalImage`, `apply_relocations`, and region placement;
`image-emission` invokes `emit_pe_executable` for direct Windows
executables and `emit_pe_shared_component` for DLL components. The Windows
subsystem word (`console`, `gui`, or `efi_application`) is passed as a
parameter so all PE32+ targets share this exact container pipeline.
*/

mod windows_provider;
pub use windows_provider::emit_windows_internet_provider;

use diagnostics::Diagnostic;
use image::{
    ExecutableImageOutput, FinalDataRegion, FinalDataRegionOrigin, FinalImage,
    PlacedDataRegionInventory, apply_relocations, place_data_extent, place_data_regions,
    place_executable_regions,
};

mod bytes {
    pub(crate) use ::wire::codec_bytes::{write_u16, write_u32, write_u64};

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
    pub(crate) const DOS_HEADER_SIZE: usize = 0x80;
    pub(crate) const COFF_HEADER_SIZE: usize = 20;
    pub(crate) const OPTIONAL_HEADER_SIZE: usize = 240;
    pub(crate) const SECTION_HEADER_SIZE: usize = 40;
    pub(crate) const IMAGE_BASE: u64 = 0x1_4000_0000;
    pub(crate) const SECTION_ALIGNMENT: usize = 0x1000;
    pub(crate) const FILE_ALIGNMENT: usize = 0x200;
    pub(crate) const TEXT_RVA: u32 = 0x1000;
}

mod headers;
mod imports;
mod sections;
mod shared_component;
mod unwind;
mod unwind_records;

pub use shared_component::{
    PeComponentExport, PeForeignSharedLibraryEmissionError, PeForeignSharedLibraryImage,
    PeSharedComponentEmissionError, PeSharedComponentImage, emit_pe_foreign_shared_library,
    emit_pe_shared_component,
};
pub use unwind_records::{PeFunctionFrame, read_pe_function_frames};

static PLUGIN_MACHINE_NAMES: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<String, String>>,
> = std::sync::OnceLock::new();

pub fn register_plugin_machine_names(pairs: Vec<(String, String)>) {
    let lock = PLUGIN_MACHINE_NAMES
        .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
    if let Ok(mut map) = lock.lock() {
        map.clear();
        for (sym_name, source_name) in pairs {
            map.insert(sym_name, source_name);
        }
    }
}

fn lookup_plugin_source_name(sym_name: &str) -> Option<String> {
    PLUGIN_MACHINE_NAMES
        .get()
        .and_then(|lock| lock.lock().ok())
        .and_then(|map| map.get(sym_name).cloned())
}

use constants::{IMAGE_BASE, TEXT_RVA};
use headers::{PeHeaderInput, write_dos_header, write_pe_headers, write_section_header};
use image::align_to;
use imports::{
    PeIsa, build_import_table, install_import_thunks, patch_import_thunks,
    validate_import_thunk_footprints,
};
use sections::{plan_pe_sections, rdata_rva_after_text};

pub(crate) enum PeImageKind {
    Executable {
        stack_reserve: u64,
    },
    SharedComponent {
        exports: Vec<PeComponentExport>,
    },
    ForeignSharedLibrary {
        library_name: Vec<u8>,
        exports: Vec<image::SharedLibraryExport>,
    },
    PluginDll {
        mode: String,
        dll_name: Vec<u8>,
        export_names: Vec<String>,
    },
}

/// `stack_reserve` is the initial thread's stack reserve, which hosted entry
/// planning sizes to the checked frames that run on it.
pub fn emit_pe_executable(
    image: FinalImage,
    subsystem: u16,
    stack_reserve: u64,
) -> Result<ExecutableImageOutput, Diagnostic> {
    if let Ok(mode) = std::env::var("OMEGA_WINDOWS_DLL") {
        let mode = mode.trim().to_owned();
        if !mode.is_empty() {
            let dll_name = std::env::var("OMEGA_WINDOWS_DLL_NAME")
                .unwrap_or_else(|_| "omega-plugin.dll".to_owned())
                .into_bytes();
            let export_names: Vec<String> = std::env::var("OMEGA_WINDOWS_DLL_EXPORTS")
                .unwrap_or_default()
                .split(',')
                .map(|s| s.trim().to_owned())
                .filter(|s| !s.is_empty())
                .collect();
            return emit_pe(
                image,
                subsystem,
                PeImageKind::PluginDll {
                    mode,
                    dll_name,
                    export_names,
                },
            );
        }
    }
    emit_pe(image, subsystem, PeImageKind::Executable { stack_reserve })
}

pub(crate) fn emit_pe(
    mut image: FinalImage,
    subsystem: u16,
    kind: PeImageKind,
) -> Result<ExecutableImageOutput, Diagnostic> {
    let isa = PeIsa::of(image.target)?;
    let import_thunks = install_import_thunks(&mut image, subsystem)?;
    let rdata_rva = rdata_rva_after_text(&image)?;
    let import_table = build_import_table(&import_thunks, rdata_rva);
    let mut rdata_bytes = import_table.bytes.clone();
    let mut extra_reloc_rvas: Vec<u32> = Vec::new();
    let mut has_omglob = false;
    let mut omglob_rdata_patch: Option<usize> = None;
    let mut data_export_patches: Vec<(usize, u32)> = Vec::new();
    let (export_directory_rva, export_directory_size) = match &kind {
        PeImageKind::Executable { .. } => (0, 0),
        PeImageKind::SharedComponent { exports } => {
            let aligned = align_to(rdata_bytes.len(), 4);
            rdata_bytes.resize(aligned, 0);
            let directory_rva = shared_component::directory_rva_of(rdata_rva, aligned)?;
            let bytes = shared_component::export_directory_bytes(&image, exports, directory_rva)?;
            let size = bytes.len();
            rdata_bytes.extend_from_slice(&bytes);
            (directory_rva, size)
        }
        PeImageKind::ForeignSharedLibrary {
            library_name,
            exports,
        } => {
            let aligned = align_to(rdata_bytes.len(), 4);
            rdata_bytes.resize(aligned, 0);
            let directory_rva = shared_component::directory_rva_of(rdata_rva, aligned)?;
            let (bytes, patches) = shared_component::foreign_export_directory_bytes(
                &image,
                library_name,
                exports,
                directory_rva,
            )?;
            for (local_offset, sym_offset) in patches {
                data_export_patches.push((aligned + local_offset, sym_offset));
            }
            let size = bytes.len();
            rdata_bytes.extend_from_slice(&bytes);
            (directory_rva, size)
        }
        PeImageKind::PluginDll {
            mode,
            dll_name,
            export_names,
        } => {
            has_omglob = true;
            let mut entries: Vec<(Vec<u8>, u32)> = Vec::new();
            let mut clap_init_off: Option<u32> = None;
            let mut clap_deinit_off: Option<u32> = None;
            let mut clap_get_factory_off: Option<u32> = None;
            for req in export_names {
                let found = image.symbol_table.symbols.iter().find(|(_, sym)| {
                    if sym.kind != native_object::SymbolKind::Function
                        || sym.section != image::FinalImageSection::Text
                        || sym.size == 0
                    {
                        return false;
                    }
                    let matched_direct = sym.name == *req
                        || sym.name.ends_with(&format!("::{req}"))
                        || sym.name.ends_with(&format!("/{req}"));
                    if matched_direct {
                        return true;
                    }
                    if let Some(src) = lookup_plugin_source_name(&sym.name) {
                        return src == *req
                            || src.ends_with(&format!("::{req}"))
                            || src.ends_with(&format!("::{req}))"))
                            || src.ends_with(&format!("/{req}"));
                    }
                    false
                });
                let Some((_, sym)) = found else {
                    let avail: Vec<String> = image
                        .symbol_table
                        .symbols
                        .iter()
                        .filter(|(_, s)| s.kind == native_object::SymbolKind::Function)
                        .map(|(_, s)| {
                            lookup_plugin_source_name(&s.name).unwrap_or_else(|| s.name.clone())
                        })
                        .take(30)
                        .collect();
                    return Err(Diagnostic::error(format!(
                        "OMEGA_WINDOWS_DLL_EXPORTS: symbol `{req}` not found in .text (sample: {:?})",
                        avail
                    )));
                };
                let off = u32::try_from(sym.offset)
                    .map_err(|_| Diagnostic::error("plugin export offset overflows"))?;
                let rva = TEXT_RVA
                    .checked_add(off)
                    .ok_or_else(|| Diagnostic::error("plugin export RVA overflows"))?;
                if req == "clap_init" {
                    clap_init_off = Some(off);
                } else if req == "clap_deinit" {
                    clap_deinit_off = Some(off);
                } else if req == "clap_get_factory" {
                    clap_get_factory_off = Some(off);
                }
                entries.push((req.as_bytes().to_vec(), rva));
            }
            entries.push((b"__omega_globals".to_vec(), 0));
            if mode == "clap" {
                let (Some(init_off), Some(deinit_off), Some(gf_off)) =
                    (clap_init_off, clap_deinit_off, clap_get_factory_off)
                else {
                    return Err(Diagnostic::error(
                        "OMEGA_WINDOWS_DLL=clap requires clap_init, clap_deinit, clap_get_factory in OMEGA_WINDOWS_DLL_EXPORTS",
                    ));
                };
                let clap_aligned = align_to(rdata_bytes.len(), 8);
                rdata_bytes.resize(clap_aligned, 0);
                let clap_entry_rva = shared_component::directory_rva_of(rdata_rva, clap_aligned)?;
                rdata_bytes.extend_from_slice(&1u32.to_le_bytes());
                rdata_bytes.extend_from_slice(&2u32.to_le_bytes());
                rdata_bytes.extend_from_slice(&2u32.to_le_bytes());
                rdata_bytes.extend_from_slice(&0u32.to_le_bytes());
                rdata_bytes.extend_from_slice(
                    &(IMAGE_BASE + u64::from(TEXT_RVA) + u64::from(init_off)).to_le_bytes(),
                );
                rdata_bytes.extend_from_slice(
                    &(IMAGE_BASE + u64::from(TEXT_RVA) + u64::from(deinit_off)).to_le_bytes(),
                );
                rdata_bytes.extend_from_slice(
                    &(IMAGE_BASE + u64::from(TEXT_RVA) + u64::from(gf_off)).to_le_bytes(),
                );
                extra_reloc_rvas.push(clap_entry_rva + 16);
                extra_reloc_rvas.push(clap_entry_rva + 24);
                extra_reloc_rvas.push(clap_entry_rva + 32);
                entries.push((b"clap_entry".to_vec(), clap_entry_rva));
            }
            let aligned = align_to(rdata_bytes.len(), 4);
            rdata_bytes.resize(aligned, 0);
            let directory_rva = shared_component::directory_rva_of(rdata_rva, aligned)?;
            let (exp_bytes, omglob_off) =
                shared_component::export_directory_bytes_raw(dll_name, &entries, directory_rva)?;
            if let Some(off) = omglob_off {
                omglob_rdata_patch = Some(aligned + off);
            }
            let size = exp_bytes.len();
            rdata_bytes.extend_from_slice(&exp_bytes);
            (directory_rva, size)
        }
    };
    let unwind_offset = align_to(rdata_bytes.len(), 4);
    let unwind = unwind::build_unwind_tables(
        &image,
        isa,
        shared_component::directory_rva_of(rdata_rva, unwind_offset)?,
    )?;
    let (exception_directory_rva, exception_directory_size) = if unwind.is_empty() {
        (0, 0)
    } else {
        rdata_bytes.resize(unwind_offset, 0);
        rdata_bytes.extend_from_slice(&unwind.bytes);
        (
            shared_component::directory_rva_of(rdata_rva, unwind_offset + unwind.directory_offset)?,
            unwind.directory_size,
        )
    };
    let sections = plan_pe_sections(&image, rdata_bytes.len(), &extra_reloc_rvas, has_omglob)?;
    if let Some(patch_off) = omglob_rdata_patch {
        bytes::write_u32_at(&mut rdata_bytes, patch_off, sections.omglob_rva);
    }
    for (patch_off, sym_off) in data_export_patches {
        let rva = sections.data_rva.checked_add(sym_off).ok_or_else(|| {
            Diagnostic::error("PE data export RVA overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
        })?;
        bytes::write_u32_at(&mut rdata_bytes, patch_off, rva);
    }
    let layout = sections.final_image_layout();

    patch_import_thunks(&mut image, &layout, &import_thunks, &import_table)?;
    apply_relocations(&mut image, &layout, "PE direct executable")?;
    validate_import_thunk_footprints(&image, &import_thunks)?;
    let executable_regions = place_executable_regions(&image, layout)?;
    let data_regions = place_data_regions(&image, layout)?;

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
            TEXT_RVA + image::final_image_entry_symbol(&image, "PE")?.offset as u32
        }
        PeImageKind::SharedComponent { .. }
        | PeImageKind::ForeignSharedLibrary { .. }
        | PeImageKind::PluginDll { .. } => 0,
    };
    let file_characteristics = match &kind {
        PeImageKind::Executable { .. } => 0x0022,
        PeImageKind::SharedComponent { .. }
        | PeImageKind::ForeignSharedLibrary { .. }
        | PeImageKind::PluginDll { .. } => 0x2022,
    };

    let (reloc_directory_rva, reloc_directory_size) = if sections.has_reloc {
        (sections.reloc_rva, sections.reloc.bytes.len())
    } else {
        (0, 0)
    };

    let mut bytes = Vec::new();
    write_dos_header(&mut bytes);
    write_pe_headers(
        &mut bytes,
        PeHeaderInput {
            isa,
            section_count: sections.section_count,
            entry_rva,
            size_of_code: sections.text_raw_size,
            size_of_initialized_data: sections.rdata_raw_size + sections.data_raw_size,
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
                PeImageKind::SharedComponent { .. }
                | PeImageKind::ForeignSharedLibrary { .. }
                | PeImageKind::PluginDll { .. } => target::WINDOWS_LOADER_STACK_RESERVE_BYTES,
            },
            export_directory_rva,
            export_directory_size,
            exception_directory_rva,
            exception_directory_size,
        },
    );
    write_section_header(
        &mut bytes,
        ".text",
        sections.text_virtual_size,
        TEXT_RVA,
        sections.text_raw_size,
        sections.text_raw,
        0x6000_0020,
    );
    if sections.has_rdata {
        write_section_header(
            &mut bytes,
            ".rdata",
            sections.rdata_virtual_size,
            sections.rdata_rva,
            sections.rdata_raw_size,
            sections.rdata_raw,
            0x4000_0040,
        );
    }
    if sections.has_data {
        write_section_header(
            &mut bytes,
            ".data",
            image.memory.data.len(),
            sections.data_rva,
            sections.data_raw_size,
            sections.data_raw,
            0xc000_0040,
        );
    }
    if sections.has_reloc {
        write_section_header(
            &mut bytes,
            ".reloc",
            sections.reloc.bytes.len(),
            sections.reloc_rva,
            sections.reloc_raw_size,
            sections.reloc_raw,
            0x4200_0040,
        );
    }
    if sections.has_bss {
        write_section_header(
            &mut bytes,
            ".bss",
            image.memory.bss_size,
            sections.bss_rva,
            0,
            0,
            0xc000_0080,
        );
    }
    if sections.has_omglob {
        write_section_header(
            &mut bytes,
            ".omglob",
            4096,
            sections.omglob_rva,
            0,
            0,
            0xc000_0080,
        );
    }

    bytes.resize(sections.text_raw, 0);
    bytes.extend(&image.memory.text);
    bytes.resize(sections.text_raw + sections.text_raw_size, 0);
    if sections.has_rdata {
        bytes.resize(sections.rdata_raw, 0);
        bytes.extend(&rdata_bytes);
        bytes.resize(sections.rdata_raw + sections.rdata_raw_size, 0);
    }
    if sections.has_data {
        bytes.resize(sections.data_raw, 0);
        bytes.extend(&image.memory.data);
        bytes.resize(sections.data_raw + sections.data_raw_size, 0);
    }
    if sections.has_reloc {
        bytes.resize(sections.reloc_raw, 0);
        bytes.extend(&sections.reloc.bytes);
        bytes.resize(sections.reloc_raw + sections.reloc_raw_size, 0);
    }

    // The writer owns the image, so the output takes its final section bytes.
    let text_bytes = image.memory.text.len();
    let data_bytes = image.memory.data.len();
    Ok(ExecutableImageOutput {
        final_image_layout: layout,
        final_text_bytes: std::mem::take(&mut image.memory.text),
        final_data_bytes: std::mem::take(&mut image.memory.data),
        final_import_data_bytes: import_table.bytes,
        bytes,
        file_name: "omega-program.exe".to_owned(),
        format: isa.format_name().to_owned(),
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
mod tests;
