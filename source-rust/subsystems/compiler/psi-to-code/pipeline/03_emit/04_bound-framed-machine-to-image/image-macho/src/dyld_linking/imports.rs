// Preflights referenced Mach-O imports, installs import thunks and 8-byte
// `__DATA` binding slots, encodes dyld bind opcodes, and verifies thunk-to-slot
// pairing.

use std::sync::Arc;

use crate::dyld_linking::load_commands::MachoDylib;
use crate::dyld_linking::write_uleb128;
use crate::file_layout::layout::checked_align_to;
use crate::isa::MachoIsa;
use diagnostics::Diagnostic;
use image::{
    FinalDataRegion, FinalDataRegionOrigin, FinalExecutableRegionOrigin, FinalImage,
    FinalImageImportPlan, FinalImageLayout, FinalImageSection, FinalImageSymbolHandle,
    PlacedDataRegionInventory, PlacedExecutableRegionInventory,
};
use native_object::SymbolKind;
use target::{ForeignLocatorCandidate, NormalizedImportLocator};

const BIND_OPCODE_SET_DYLIB_ORDINAL_IMM: u8 = 0x10;
const BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB: u8 = 0x20;
const MAX_IMMEDIATE_DYLIB_ORDINAL: u32 = 0x0f;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MachoImportThunk {
    pub(crate) symbol: Arc<str>, // Diagnostic/inventory symbol name from `FinalImage`.
    pub(crate) bind_symbol: Vec<u8>, // Non-empty, NUL-free dyld bind symbol bytes.
    pub(crate) text_offset: usize, // Offset of the installed thunk inside `.text`.
    pub(crate) data_offset: usize, // 8-byte-aligned offset of the pointer slot inside `.data`.
    pub(crate) library: Vec<u8>, // Exact `LC_LOAD_DYLIB` install-name bytes.
    pub(crate) dylib_ordinal: u32, // 1-based ordinal in `1..=u32::MAX` (`libSystem.B.dylib` is always 1).
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct InstalledMachoImports {
    pub(crate) thunks: Vec<MachoImportThunk>,
    pub(crate) dylibs: Vec<MachoDylib>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PreparedMachoImport {
    symbol_handle: FinalImageSymbolHandle,
    symbol: Arc<str>,
    bind_symbol: Vec<u8>,
    library: Vec<u8>,
}

fn ensure_dylib(dylibs: &mut Vec<MachoDylib>, path: &[u8]) {
    if !dylibs.iter().any(|dylib| dylib.path.as_ref() == path) {
        dylibs.push(MachoDylib::from_install_name(path.to_vec()));
    }
}

// Anchors `libSystem.B.dylib` at ordinal 1 and appends each distinct referenced
// install name. Ordinals `1..=15` encode via `BIND_OPCODE_SET_DYLIB_ORDINAL_IMM`,
// and ordinals `>= 16` encode canonically via `BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB`.
fn plan_dylibs(imports: &[PreparedMachoImport]) -> Result<Vec<MachoDylib>, Diagnostic> {
    let mut dylibs = vec![MachoDylib::LIBSYSTEM];
    for import in imports {
        if import.library.is_empty() || import.library.contains(&0) {
            return Err(Diagnostic::error(format!(
                "Mach-O import `{}` has an empty or NUL-containing dylib install name",
                import.symbol,
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
        ensure_dylib(&mut dylibs, &import.library);
    }
    if u32::try_from(dylibs.len()).is_err() {
        return Err(Diagnostic::error(format!(
            "Mach-O image requires {} dylib ordinals, exceeding u32::MAX",
            dylibs.len(),
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
    }
    Ok(dylibs)
}

pub(crate) fn install_import_thunks(
    image: &mut FinalImage,
    isa: MachoIsa,
    platform: target::MachoPlatform,
) -> Result<InstalledMachoImports, Diagnostic> {
    if image.symbol_table.imports.is_empty() {
        for (_, relocation) in image.relocation_table.relocations.iter() {
            if !image
                .symbol_table
                .symbols
                .is_valid(relocation.symbol_handle)
            {
                continue;
            }
            let symbol = image.symbol_table.symbols.get(relocation.symbol_handle);
            if symbol.kind == SymbolKind::Import {
                return Err(Diagnostic::error(format!(
                    "Mach-O relocation references import `{}` without one exact import row",
                    symbol.name
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
            }
        }
        image.validate_import_program()?;
        return Ok(InstalledMachoImports {
            thunks: Vec::new(),
            dylibs: vec![MachoDylib::LIBSYSTEM],
        });
    }
    let referenced: arena::HandleSet<_> = image
        .relocation_table
        .relocations
        .iter()
        .map(|(_, relocation)| relocation.symbol_handle)
        .filter(|handle| image.symbol_table.symbols.is_valid(*handle))
        .collect();
    let mut import_handles = arena::HandleSet::with_capacity(image.symbol_table.imports.len());
    let mut normalized_imports = Vec::<(
        target::ImportLocatorIdentityDigest,
        FinalImageSymbolHandle,
        &NormalizedImportLocator,
    )>::with_capacity(image.symbol_table.imports.len());
    let mut prepared = Vec::with_capacity(image.symbol_table.imports.len());
    for (_, import) in image.symbol_table.imports.iter() {
        if !import_handles.insert(import.symbol_handle) {
            return Err(Diagnostic::error(
                "Mach-O final image retains duplicate import rows for one symbol handle",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
        let symbol = image
            .symbol_table
            .symbols
            .is_valid(import.symbol_handle)
            .then(|| image.symbol_table.symbols.get(import.symbol_handle))
            .ok_or_else(|| {
                Diagnostic::error("Mach-O final image import names an invalid symbol handle")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
            })?;
        if symbol.kind != SymbolKind::Import
            || symbol.section != FinalImageSection::None
            || symbol.offset != 0
            || symbol.size != 0
        {
            return Err(Diagnostic::error(format!(
                "Mach-O import `{}` is not an unresolved zero-width import symbol",
                symbol.name
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
        let (library, bind_symbol) = match &import.import {
            FinalImageImportPlan::Normalized(locator) => {
                let (library, binding_symbol) = match locator {
                    NormalizedImportLocator::Foreign(foreign) => {
                        let ForeignLocatorCandidate::MachODylibSymbol {
                            install_name,
                            symbol,
                        } = foreign.locator()
                        else {
                            return Err(Diagnostic::error(format!(
                                "normalized non-Mach-O foreign locator 0x{:x} reached Mach-O image planning",
                                foreign.identity_digest(),
                            )).with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
                        };
                        (install_name.clone(), symbol.clone())
                    }
                    NormalizedImportLocator::Component(component) => (
                        format!("@loader_path/{}", component.image_filename()).into_bytes(),
                        component.export_symbol().into_bytes(),
                    ),
                };
                if locator.target() != isa.target_profile(platform)
                    || locator.target().native_target() != image.target
                {
                    return Err(Diagnostic::error(format!(
                        "Mach-O import locator 0x{:x} targets `{}` but image planning targets {:?}",
                        locator.identity_digest(),
                        locator.target().target_name(),
                        image.target,
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
                }
                let digest = locator.identity_digest();
                match normalized_imports
                    .binary_search_by_key(&digest, |&(candidate_digest, _, _)| candidate_digest)
                {
                    Ok(existing_index) => {
                        let (_, earlier_handle, earlier_locator) =
                            normalized_imports[existing_index];
                        let detail = if earlier_locator == locator {
                            "the same exact locator is attached to more than one import symbol"
                        } else {
                            "distinct locators collide on one normalized identity"
                        };
                        return Err(Diagnostic::error(format!(
                            "Mach-O normalized import identity 0x{:x} is ambiguous between symbol handles {:?} and {:?}: {detail}",
                            locator.identity_digest(),
                            earlier_handle,
                            import.symbol_handle,
                        )).with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
                    }
                    Err(insert_index) => {
                        normalized_imports
                            .insert(insert_index, (digest, import.symbol_handle, locator));
                    }
                }
                (library, binding_symbol)
            }
            FinalImageImportPlan::None => {
                return Err(Diagnostic::error(format!(
                    "Mach-O import `{}` has no retained physical import plan",
                    symbol.name
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
            }
        };
        if referenced.contains(&import.symbol_handle) {
            prepared.push(PreparedMachoImport {
                symbol_handle: import.symbol_handle,
                symbol: symbol.name.clone(),
                bind_symbol,
                library,
            });
        }
    }
    drop(normalized_imports);
    for (_, relocation) in image.relocation_table.relocations.iter() {
        if !image
            .symbol_table
            .symbols
            .is_valid(relocation.symbol_handle)
        {
            continue;
        }
        let symbol = image.symbol_table.symbols.get(relocation.symbol_handle);
        if symbol.kind == SymbolKind::Import && !import_handles.contains(&relocation.symbol_handle)
        {
            return Err(Diagnostic::error(format!(
                "Mach-O relocation references import `{}` without one exact import row",
                symbol.name
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
    }

    let dylibs = plan_dylibs(&prepared)?;
    image.validate_import_program()?;
    let mut thunks = Vec::with_capacity(prepared.len());
    let mut last_dylib_index: Option<usize> = None;
    for prepared_import in prepared {
        let symbol_handle = prepared_import.symbol_handle;
        let symbol = prepared_import.symbol;
        let unpadded_data_len = image.memory.data.len();
        let aligned_data_len = checked_align_to(unpadded_data_len, 8)
            .ok_or_else(|| thunk_diagnostic(&symbol, "data slot alignment overflows"))?;
        image.memory.data.resize(aligned_data_len, 0);
        if image.memory.data.len() != unpadded_data_len {
            image.data_regions.push(FinalDataRegion {
                origin: FinalDataRegionOrigin::AlignmentPadding,
                section_offset: unpadded_data_len,
                byte_count: image.memory.data.len() - unpadded_data_len,
                symbol: Arc::from(""),
            });
        }
        let data_offset = image.memory.data.len();
        let text_offset = image.install_slot_thunk("Mach-O", symbol_handle)?;
        image.memory.data.extend([0u8; 8]);
        image.data_regions.push(FinalDataRegion {
            origin: FinalDataRegionOrigin::ImportBindingSlot,
            section_offset: data_offset,
            byte_count: 8,
            symbol: symbol.clone(),
        });

        let dylib_index = if let Some(prev) = last_dylib_index
            && dylibs[prev].path.as_ref() == prepared_import.library
        {
            prev
        } else {
            let found = dylibs
                .iter()
                .position(|dylib| dylib.path.as_ref() == prepared_import.library)
                .expect("preflighted Mach-O import library must be in load-command roster");
            last_dylib_index = Some(found);
            found
        };
        let dylib_ordinal =
            u32::try_from(dylib_index + 1).expect("preflighted Mach-O dylib ordinal");
        thunks.push(MachoImportThunk {
            symbol,
            bind_symbol: prepared_import.bind_symbol,
            text_offset,
            data_offset,
            library: prepared_import.library,
            dylib_ordinal,
        });
    }

    Ok(InstalledMachoImports { thunks, dylibs })
}

pub(crate) fn patch_import_thunks(
    image: &mut FinalImage,
    layout: &FinalImageLayout,
    thunks: &[MachoImportThunk],
) -> Result<(), Diagnostic> {
    for thunk in thunks {
        let text_offset = u64::try_from(thunk.text_offset)
            .map_err(|_| thunk_diagnostic(&thunk.symbol, "text offset overflows u64"))?;
        let data_offset = u64::try_from(thunk.data_offset)
            .map_err(|_| thunk_diagnostic(&thunk.symbol, "data offset overflows u64"))?;
        let thunk_address = layout
            .text_address
            .checked_add(text_offset)
            .ok_or_else(|| thunk_diagnostic(&thunk.symbol, "virtual text address overflows"))?;
        let slot_address = layout
            .data_address
            .checked_add(data_offset)
            .ok_or_else(|| thunk_diagnostic(&thunk.symbol, "virtual data address overflows"))?;
        image.patch_slot_thunk(
            "Mach-O",
            &thunk.symbol,
            thunk.text_offset,
            thunk_address,
            slot_address,
        )?;
    }
    Ok(())
}

fn thunk_diagnostic(symbol: &str, detail: &str) -> Diagnostic {
    Diagnostic::error(format!("Mach-O import thunk `{symbol}` {detail}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

#[cfg(test)]
pub(crate) fn validate_import_thunk_footprints(
    image: &FinalImage,
    thunks: &[MachoImportThunk],
) -> Result<(), Diagnostic> {
    validate_import_thunk_footprints_in_bytes(image, &image.memory.text, thunks)
}

pub(crate) fn validate_import_thunk_footprints_in_bytes(
    image: &FinalImage,
    text_bytes: &[u8],
    thunks: &[MachoImportThunk],
) -> Result<(), Diagnostic> {
    for thunk in thunks {
        image.validate_slot_thunk_in_bytes(
            "Mach-O",
            &thunk.symbol,
            text_bytes,
            thunk.text_offset,
        )?;
    }
    Ok(())
}

fn bind_ordinal_byte_len(dylib_ordinal: u32) -> usize {
    if dylib_ordinal <= MAX_IMMEDIATE_DYLIB_ORDINAL {
        1
    } else {
        1 + super::uleb128_len(u64::from(dylib_ordinal))
    }
}

pub(crate) fn bind_info_size(thunks: &[MachoImportThunk]) -> usize {
    // Five fixed bytes per bind (symbol flags, NUL, type, segment, do-bind),
    // the ordinal opcode (+ optional ULEB128), symbol, offset, and one final DONE.
    thunks
        .iter()
        .map(|thunk| {
            5 + bind_ordinal_byte_len(thunk.dylib_ordinal)
                + thunk.bind_symbol.len()
                + super::uleb128_len(thunk.data_offset as u64)
        })
        .sum::<usize>()
        + usize::from(!thunks.is_empty())
}

pub(crate) fn write_macho_bind_info_for_segment(
    bytes: &mut Vec<u8>,
    thunks: &[MachoImportThunk],
    data_segment: u8,
) -> Result<(), Diagnostic> {
    if data_segment > 0xf {
        return Err(
            Diagnostic::error("Mach-O bind segment index exceeds its four-bit immediate")
                .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed),
        );
    }

    for thunk in thunks {
        if thunk.dylib_ordinal == 0 {
            return Err(Diagnostic::error(format!(
                "Mach-O import `{}` has invalid dylib ordinal 0; expected >= 1",
                thunk.symbol,
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
        if thunk.bind_symbol.is_empty() || thunk.bind_symbol.contains(&0) {
            return Err(Diagnostic::error(format!(
                "Mach-O import `{}` has an empty or NUL-containing bind symbol",
                thunk.symbol,
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
        if thunk.dylib_ordinal <= MAX_IMMEDIATE_DYLIB_ORDINAL {
            bytes.push(BIND_OPCODE_SET_DYLIB_ORDINAL_IMM | (thunk.dylib_ordinal as u8));
        } else {
            bytes.push(BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB);
            write_uleb128(bytes, u64::from(thunk.dylib_ordinal));
        }
        bytes.push(0x40); // SET_SYMBOL_TRAILING_FLAGS_IMM | 0
        bytes.extend(&thunk.bind_symbol);
        bytes.push(0);
        bytes.push(0x51); // SET_TYPE_IMM | BIND_TYPE_POINTER
        bytes.push(0x70 | data_segment); // SET_SEGMENT_AND_OFFSET_ULEB | :MachoSegmentIndex
        write_uleb128(bytes, thunk.data_offset as u64);
        bytes.push(0x90); // DO_BIND
    }
    if !thunks.is_empty() {
        bytes.push(0); // BIND_OPCODE_DONE
    }

    Ok(())
}

pub fn validate_macho_import_binding_pairing(
    final_text_bytes: &[u8],
    executable_regions: &PlacedExecutableRegionInventory,
    data_regions: &PlacedDataRegionInventory,
    target: target::NativeTarget,
) -> Result<(), Diagnostic> {
    let isa = crate::isa::macho_isa_for(target)?;
    let thunks: Vec<_> = executable_regions
        .regions
        .iter()
        .filter(|region| region.origin == FinalExecutableRegionOrigin::ImportThunk)
        .collect();
    let slots: Vec<_> = data_regions
        .regions
        .iter()
        .filter(|region| region.origin == FinalDataRegionOrigin::ImportBindingSlot)
        .collect();

    let mut bound = Vec::with_capacity(thunks.len());
    for thunk in &thunks {
        bound.push((
            thunk,
            thunk_bound_pointer_address(final_text_bytes, thunk, isa)?,
        ));
    }
    for (thunk, bound_address) in &bound {
        let matching = slots
            .iter()
            .filter(|slot| {
                !thunk.symbol.is_empty()
                    && slot.symbol == thunk.symbol
                    && slot.address == *bound_address
                    && slot.byte_count == 8
                    && slot.address.checked_sub(data_regions.data_address)
                        == Some(slot.section_offset as u64)
            })
            .count();
        if matching != 1 {
            return Err(Diagnostic::error(format!(
                "Mach-O import thunk `{}` must bind exactly one placed binding slot at its decoded pointer address; found {matching}",
                thunk.symbol
            )).with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
    }
    for slot in &slots {
        let matching = bound
            .iter()
            .filter(|(thunk, bound_address)| {
                !slot.symbol.is_empty()
                    && thunk.symbol == slot.symbol
                    && *bound_address == slot.address
            })
            .count();
        if matching != 1 {
            return Err(Diagnostic::error(format!(
                "Mach-O import binding slot `{}` must be loaded by exactly one placed thunk; found {matching}",
                slot.symbol
            )).with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
    }
    Ok(())
}

fn thunk_bound_pointer_address(
    final_text_bytes: &[u8],
    region: &image::PlacedExecutableRegion,
    isa: MachoIsa,
) -> Result<u64, Diagnostic> {
    let thunk_size = isa.import_thunk_size();
    if region.byte_count != thunk_size {
        return Err(thunk_diagnostic(
            &region.symbol,
            "does not match the target import thunk byte width",
        ));
    }
    let end = region
        .section_offset
        .checked_add(thunk_size)
        .ok_or_else(|| thunk_diagnostic(&region.symbol, "range overflows"))?;
    let bytes = final_text_bytes
        .get(region.section_offset..end)
        .ok_or_else(|| thunk_diagnostic(&region.symbol, "is out of final .text bounds"))?;
    match isa {
        MachoIsa::Aarch64 => {
            let adrp = u32::from_le_bytes(bytes[0..4].try_into().expect("four-byte ADRP"));
            let ldr = u32::from_le_bytes(bytes[4..8].try_into().expect("four-byte LDR"));
            let br = u32::from_le_bytes(bytes[8..12].try_into().expect("four-byte BR"));
            if adrp & 0x9f00_001f != 0x9000_0010
                || ldr & 0xffc0_03ff != 0xf940_0210
                || br != 0xd61f_0200
            {
                return Err(thunk_diagnostic(
                    &region.symbol,
                    "does not match ADRP X16; LDR X16, [X16, #imm]; BR X16",
                ));
            }
            // ADRP encodes a signed 21-bit 4 KiB page delta split across
            // immhi[23:5] and immlo[30:29]; shifting left/right by 43 sign-extends
            // bit 20 into `i64`. LDR uses an unsigned 12-bit offset scaled by 8.
            let immediate = i64::from((((adrp >> 5) & 0x7ffff) << 2) | ((adrp >> 29) & 0b11));
            let page_delta = (immediate << 43) >> 43;
            let slot_page = (region.address & !0xfff)
                .checked_add_signed(
                    page_delta
                        .checked_mul(4096)
                        .ok_or_else(|| thunk_diagnostic(&region.symbol, "page delta overflows"))?,
                )
                .ok_or_else(|| thunk_diagnostic(&region.symbol, "bound page overflows"))?;
            let scaled_offset = u64::from((ldr >> 10) & 0xfff);
            slot_page
                .checked_add(scaled_offset * 8)
                .ok_or_else(|| thunk_diagnostic(&region.symbol, "bound pointer address overflows"))
        }
        MachoIsa::X86_64 => {
            let displacement = target_x86_64::import_thunk::decode_x86_64_import_thunk(bytes)
                .ok_or_else(|| {
                    thunk_diagnostic(
                        &region.symbol,
                        "does not match JMP qword ptr [rip + disp32]",
                    )
                })?;
            region
                .address
                .checked_add(6)
                .and_then(|rip_next| rip_next.checked_add_signed(i64::from(displacement)))
                .ok_or_else(|| thunk_diagnostic(&region.symbol, "bound pointer address overflows"))
        }
    }
}

#[cfg(test)]
mod tests;
