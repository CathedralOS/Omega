// Installs PE import thunks onto `.text`, builds the `.rdata` import directory and IAT, and patches and validates every thunk.

use std::sync::Arc;

use crate::bytes::{write_u16_at, write_u32_at, write_u64_at};
use crate::constants::IMAGE_BASE;
use diagnostics::Diagnostic;
use image::{FinalImage, FinalImageImportPlan, FinalImageLayout, FinalImageSection};
use native_object::SymbolKind;
use target::{Architecture, ForeignLocatorCandidate, NativeTarget, ObjectFormat};

const IMAGE_ORDINAL_FLAG64: u64 = 1 << 63;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PeImportLookup {
    ByName(Vec<u8>),
    ByOrdinal(u16),
}

/// The instruction set a PE32+ image carries, which fixes its COFF machine
/// word and the shape of its import thunks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PeIsa {
    X86_64,
    Aarch64,
}

impl PeIsa {
    pub(crate) fn of(target: NativeTarget) -> Result<Self, Diagnostic> {
        match (target.object_format, target.architecture) {
            (ObjectFormat::Coff, Architecture::X86_64) => Ok(Self::X86_64),
            (ObjectFormat::Coff, Architecture::Aarch64) => Ok(Self::Aarch64),
            _ => Err(
                Diagnostic::error("PE emission received a non-COFF image target")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed),
            ),
        }
    }

    /// `IMAGE_FILE_MACHINE_AMD64` or `IMAGE_FILE_MACHINE_ARM64`.
    pub(crate) const fn machine(self) -> u16 {
        match self {
            Self::X86_64 => 0x8664,
            Self::Aarch64 => 0xaa64,
        }
    }

    pub(crate) const fn format_name(self) -> &'static str {
        match self {
            Self::X86_64 => "pe64-x86_64-executable",
            Self::Aarch64 => "pe64-arm64-executable",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PeImportThunk {
    pub(crate) symbol: Arc<str>, // Object-local import symbol name for diagnostics and placement.
    pub(crate) library: Vec<u8>, // Non-empty, NUL-free DLL filename bytes.
    pub(crate) lookup: PeImportLookup,
    pub(crate) text_offset: usize, // Byte offset of the installed thunk inside `.text`.
}

pub(crate) fn install_import_thunks(
    image: &mut FinalImage,
    subsystem: u16,
) -> Result<Vec<PeImportThunk>, Diagnostic> {
    PeIsa::of(image.target)?;
    if image.symbol_table.imports.is_empty() {
        image.validate_import_program()?;
        return Ok(Vec::new());
    }
    let mut seen_handles = arena::HandleSet::with_capacity(image.symbol_table.imports.len());
    for (_, import) in image.symbol_table.imports.iter() {
        if !image.symbol_table.symbols.is_valid(import.symbol_handle) {
            return Err(
                Diagnostic::error("PE final image import names an invalid symbol handle")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed),
            );
        }
        if !seen_handles.insert(import.symbol_handle) {
            return Err(Diagnostic::error(
                "PE final image retains duplicate import rows for one symbol handle",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
        }
        let symbol = image.symbol_table.symbols.get(import.symbol_handle);
        if symbol.kind != SymbolKind::Import
            || symbol.section != FinalImageSection::None
            || symbol.offset != 0
            || symbol.size != 0
        {
            return Err(Diagnostic::error(format!(
                "PE import `{}` is not an unresolved zero-width import symbol",
                symbol.name
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
        }
    }

    struct PreparedPeImport {
        symbol_handle: image::FinalImageSymbolHandle,
        symbol: Arc<str>,
        library: Vec<u8>,
        lookup: PeImportLookup,
    }

    let mut prepared = Vec::with_capacity(image.symbol_table.imports.len());
    for (_, import) in image.symbol_table.imports.iter() {
        let symbol_handle = import.symbol_handle;
        let symbol = image.symbol_table.symbols.get(symbol_handle).name.clone();
        let (library, lookup) = match &import.import {
            FinalImageImportPlan::Normalized(target::NormalizedImportLocator::Foreign(locator)) => {
                // Subsystems 10..=12 are EFI application/boot/runtime images,
                // which run without a Windows loader and cannot resolve DLL imports.
                if !locator.target().imports_through_pe()
                    || locator.target().native_target() != image.target
                    || matches!(subsystem, 10..=12)
                {
                    return Err(Diagnostic::error(format!(
                        "normalized foreign locator 0x{:x} is not applicable to this PE image target",
                        locator.identity_digest(),
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
                }
                match locator.locator() {
                    ForeignLocatorCandidate::PeByName { library, export } => {
                        (library.clone(), PeImportLookup::ByName(export.clone()))
                    }
                    ForeignLocatorCandidate::PeByOrdinal { library, ordinal } => {
                        (library.clone(), PeImportLookup::ByOrdinal(*ordinal))
                    }
                    ForeignLocatorCandidate::ElfVersioned { .. } => {
                        return Err(Diagnostic::error(format!(
                            "versioned ELF foreign locator 0x{:x} cannot be emitted in a PE import table",
                            locator.identity_digest(),
                        )).with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
                    }
                    ForeignLocatorCandidate::MachODylibSymbol { .. } => {
                        return Err(Diagnostic::error(format!(
                            "Mach-O foreign locator 0x{:x} cannot be emitted in a PE import table",
                            locator.identity_digest(),
                        ))
                        .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
                    }
                    ForeignLocatorCandidate::WasmImport { .. } => {
                        return Err(Diagnostic::error(format!(
                            "WebAssembly foreign locator 0x{:x} cannot be emitted in a PE import table",
                            locator.identity_digest(),
                        )).with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
                    }
                }
            }
            FinalImageImportPlan::Normalized(target::NormalizedImportLocator::Component(
                component,
            )) => {
                // Subsystems 10..=12 are EFI application/boot/runtime images,
                // which run without a Windows loader and cannot resolve DLL imports.
                if !component.target().imports_through_pe()
                    || component.target().native_target() != image.target
                    || matches!(subsystem, 10..=12)
                {
                    return Err(Diagnostic::error(
                        "component locator is not applicable to this PE image target",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
                }
                (
                    component.image_filename().into_bytes(),
                    PeImportLookup::ByName(component.export_symbol().into_bytes()),
                )
            }
            FinalImageImportPlan::None => {
                return Err(Diagnostic::error(format!(
                    "PE import symbol `{symbol}` has no retained physical import plan"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
            }
        };
        if library.is_empty() || library.contains(&0) {
            return Err(Diagnostic::error(format!(
                "PE import `{symbol}` has an invalid library byte coordinate"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
        }
        if matches!(&lookup, PeImportLookup::ByName(export) if export.is_empty() || export.contains(&0))
        {
            return Err(Diagnostic::error(format!(
                "PE import `{symbol}` has an invalid export byte coordinate"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
        }
        prepared.push(PreparedPeImport {
            symbol_handle,
            symbol,
            library,
            lookup,
        });
    }

    let mut thunks = Vec::with_capacity(prepared.len());
    for item in prepared {
        let text_offset = image.install_slot_thunk("PE", item.symbol_handle)?;
        thunks.push(PeImportThunk {
            symbol: item.symbol,
            library: item.library,
            lookup: item.lookup,
            text_offset,
        });
    }

    image.validate_import_program()?;
    Ok(thunks)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PeImportTable {
    pub(crate) bytes: Vec<u8>, // Contiguous `.rdata` prefix: descriptors, ILTs, IATs, DLL names, hint/names.
    pub(crate) iat_table_offsets: Vec<usize>, // Byte offset within `bytes` of each import's 8-byte IAT slot, in thunk order.
    pub(crate) import_directory_rva: u32,     // 0 when empty; otherwise `rdata_rva`.
    pub(crate) import_directory_size: usize, // Descriptor table byte size including the 20-byte NUL terminator.
    pub(crate) iat_rva: u32,                 // RVA of the contiguous IAT region inside `.rdata`.
    pub(crate) iat_size: usize, // Byte size of the IAT region (matches ILT region size).
}

fn pe_import_overflow(what: &str) -> Diagnostic {
    Diagnostic::error(format!(
        "PE import table {what} exceeds 32-bit PE address space"
    ))
    .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
}

fn checked_import_rva(rdata_rva: u32, offset: usize, what: &str) -> Result<u32, Diagnostic> {
    u32::try_from(offset)
        .ok()
        .and_then(|delta| rdata_rva.checked_add(delta))
        .ok_or_else(|| pe_import_overflow(what))
}

fn checked_align_up(value: usize, alignment: usize, what: &str) -> Result<usize, Diagnostic> {
    value
        .checked_next_multiple_of(alignment)
        .ok_or_else(|| pe_import_overflow(what))
}

pub(crate) fn build_import_table(
    imports: &[PeImportThunk],
    rdata_rva: u32,
) -> Result<PeImportTable, Diagnostic> {
    if imports.is_empty() {
        return Ok(PeImportTable {
            bytes: Vec::new(),
            iat_table_offsets: Vec::new(),
            import_directory_rva: 0,
            import_directory_size: 0,
            iat_rva: 0,
            iat_size: 0,
        });
    }
    struct LibraryGroup<'a> {
        name: &'a [u8],
        first_import: usize,
        last_import: usize,
        member_count: usize,
        ilt_offset: usize,
        dll_name_offset: usize,
    }
    let mut libraries: Vec<LibraryGroup<'_>> = Vec::new();
    let mut next_in_library = vec![usize::MAX; imports.len()];
    for (import_index, import) in imports.iter().enumerate() {
        let library = import.library.as_slice();
        let existing =
            if let Some(last) = libraries.last_mut().filter(|group| group.name == library) {
                Some(last)
            } else {
                libraries.iter_mut().find(|group| group.name == library)
            };
        if let Some(group) = existing {
            next_in_library[group.last_import] = import_index;
            group.last_import = import_index;
            group.member_count += 1;
        } else {
            libraries.push(LibraryGroup {
                name: library,
                first_import: import_index,
                last_import: import_index,
                member_count: 1,
                ilt_offset: 0,
                dll_name_offset: 0,
            });
        }
    }

    let descriptor_table_size = libraries
        .len()
        .checked_add(1)
        .and_then(|count| count.checked_mul(20))
        .ok_or_else(|| pe_import_overflow("descriptor table"))?;
    // PE32+ lookup and address tables hold 8-byte entries. Twenty-byte
    // descriptors leave an odd library count 4 bytes short, and an AArch64
    // thunk can only load an 8-byte-aligned IAT slot.
    let ilt_region_offset = checked_align_up(descriptor_table_size, 8, "ILT region")?;
    let mut cursor = ilt_region_offset;
    for group in &mut libraries {
        group.ilt_offset = cursor;
        let table_bytes = group
            .member_count
            .checked_add(1)
            .and_then(|count| count.checked_mul(8))
            .ok_or_else(|| pe_import_overflow("lookup table"))?;
        cursor = cursor
            .checked_add(table_bytes)
            .ok_or_else(|| pe_import_overflow("lookup table"))?;
    }
    let iat_region_offset = cursor;
    let iat_region_size = iat_region_offset - ilt_region_offset;
    cursor = cursor
        .checked_add(iat_region_size)
        .ok_or_else(|| pe_import_overflow("IAT region"))?;
    for group in &mut libraries {
        group.dll_name_offset = cursor;
        let name_bytes = group
            .name
            .len()
            .checked_add(1)
            .ok_or_else(|| pe_import_overflow("DLL name"))?;
        cursor = cursor
            .checked_add(name_bytes)
            .ok_or_else(|| pe_import_overflow("DLL name"))?;
    }
    cursor = checked_align_up(cursor, 2, "hint/name table")?;
    let mut hint_name_offsets = vec![usize::MAX; imports.len()];
    for (import_index, import) in imports.iter().enumerate() {
        if let PeImportLookup::ByName(export) = &import.lookup {
            hint_name_offsets[import_index] = cursor;
            let entry_end = cursor
                .checked_add(2)
                .and_then(|offset| offset.checked_add(export.len()))
                .and_then(|offset| offset.checked_add(1))
                .ok_or_else(|| pe_import_overflow("hint/name entry"))?;
            cursor = checked_align_up(entry_end, 2, "hint/name entry")?;
        }
    }
    checked_import_rva(rdata_rva, cursor, "end")?;
    let iat_rva = checked_import_rva(rdata_rva, iat_region_offset, "IAT")?;

    let mut bytes = vec![0; cursor];

    let mut iat_table_offsets = vec![0usize; imports.len()];
    for (library_index, group) in libraries.iter().enumerate() {
        let descriptor_offset = library_index * 20;
        let ilt_base = group.ilt_offset;
        let iat_base = ilt_base + iat_region_size;
        let ilt_rva = checked_import_rva(rdata_rva, ilt_base, "ILT")?;
        let group_iat_rva = checked_import_rva(rdata_rva, iat_base, "IAT")?;
        let dll_name_rva = checked_import_rva(rdata_rva, group.dll_name_offset, "DLL name")?;
        write_u32_at(&mut bytes, descriptor_offset, ilt_rva);
        write_u32_at(&mut bytes, descriptor_offset + 12, dll_name_rva);
        write_u32_at(&mut bytes, descriptor_offset + 16, group_iat_rva);

        let name_offset = group.dll_name_offset;
        bytes[name_offset..name_offset + group.name.len()].copy_from_slice(group.name);

        let mut import_index = group.first_import;
        let mut slot = 0usize;
        while import_index != usize::MAX {
            let lookup = match (
                &imports[import_index].lookup,
                hint_name_offsets[import_index],
            ) {
                (PeImportLookup::ByName(_), offset) if offset != usize::MAX => {
                    u64::from(checked_import_rva(rdata_rva, offset, "hint/name entry")?)
                }
                (PeImportLookup::ByOrdinal(ordinal), usize::MAX) => {
                    IMAGE_ORDINAL_FLAG64 | u64::from(*ordinal)
                }
                _ => unreachable!("PE import lookup layout must match its retained case"),
            };
            let slot_offset = iat_base + slot * 8;
            iat_table_offsets[import_index] = slot_offset;
            // On disk, ILT and IAT hold identical lookup entries; the Windows
            // loader overwrites the IAT slots with resolved addresses at load time.
            write_u64_at(&mut bytes, ilt_base + slot * 8, lookup);
            write_u64_at(&mut bytes, slot_offset, lookup);
            import_index = next_in_library[import_index];
            slot += 1;
        }
    }

    for (index, import) in imports.iter().enumerate() {
        let PeImportLookup::ByName(export) = &import.lookup else {
            continue;
        };
        let name_offset = hint_name_offsets[index];
        if name_offset == usize::MAX {
            continue;
        }
        write_u16_at(&mut bytes, name_offset, 0);
        let symbol_start = name_offset + 2;
        bytes[symbol_start..symbol_start + export.len()].copy_from_slice(export);
    }

    Ok(PeImportTable {
        bytes,
        iat_table_offsets,
        import_directory_rva: rdata_rva,
        import_directory_size: descriptor_table_size,
        iat_rva,
        iat_size: iat_region_size,
    })
}

pub(crate) fn patch_import_thunks(
    image: &mut FinalImage,
    layout: &FinalImageLayout,
    thunks: &[PeImportThunk],
    table: &PeImportTable,
) -> Result<(), Diagnostic> {
    for (thunk, &slot_offset) in thunks.iter().zip(table.iat_table_offsets.iter()) {
        let instruction_address = u64::try_from(thunk.text_offset)
            .ok()
            .and_then(|offset| layout.text_address.checked_add(offset))
            .ok_or_else(|| pe_import_overflow("thunk address"))?;
        let iat_address = u64::try_from(slot_offset)
            .ok()
            .and_then(|offset| {
                IMAGE_BASE
                    .checked_add(u64::from(table.import_directory_rva))
                    .and_then(|base| base.checked_add(offset))
            })
            .ok_or_else(|| pe_import_overflow("IAT slot address"))?;
        image.patch_slot_thunk(
            "PE",
            &thunk.symbol,
            thunk.text_offset,
            instruction_address,
            iat_address,
        )?;
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn validate_import_thunk_footprints(
    image: &FinalImage,
    thunks: &[PeImportThunk],
) -> Result<(), Diagnostic> {
    validate_import_thunk_footprints_in_bytes(image, &image.memory.text, thunks)
}

pub(crate) fn validate_import_thunk_footprints_in_bytes(
    image: &FinalImage,
    text_bytes: &[u8],
    thunks: &[PeImportThunk],
) -> Result<(), Diagnostic> {
    for thunk in thunks {
        image.validate_slot_thunk_in_bytes("PE", &thunk.symbol, text_bytes, thunk.text_offset)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
