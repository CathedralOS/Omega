// Collects internal 64-bit pointer relocations in `.data`, encodes the dyld PIE
// rebase opcode stream, and verifies patched preferred pointer values.

use super::write_uleb128;
use diagnostics::Diagnostic;
use image::{
    FinalImage, FinalImageLayout, FinalImageSection, FinalImageSymbolHandle,
    final_image_symbol_address,
};
use native_object::RelocationKind;

const REBASE_TYPE_POINTER: u8 = 1;
const REBASE_OPCODE_DONE: u8 = 0x00;
const REBASE_OPCODE_SET_TYPE_IMM: u8 = 0x10;
const REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB: u8 = 0x20;
const REBASE_OPCODE_DO_REBASE_IMM_TIMES: u8 = 0x50;
const POINTER_WIDTH: usize = 8;

pub(crate) struct MachoRebaseInfo {
    data_segment: u8, // :MachoSegmentIndex (must fit in 4-bit immediate `0..=15`).
    sites: Vec<MachoRebaseSite>, // Strictly increasing, 8-byte-aligned `.data` offsets.
}

struct MachoRebaseSite {
    offset: usize,                  // 8-byte-aligned byte offset inside `.data`.
    symbol: FinalImageSymbolHandle, // Internal image symbol (never `FinalImageSection::None`).
    addend: i64,
}

impl MachoRebaseInfo {
    #[cfg(test)]
    pub(crate) fn validate_patched_preferred_pointers(
        &self,
        image: &FinalImage,
        layout: &FinalImageLayout,
    ) -> Result<Vec<crate::MachoRebasePointer>, Diagnostic> {
        self.validate_patched_preferred_pointers_in_data(image, &image.memory.data, layout)
    }

    pub(crate) fn validate_patched_preferred_pointers_in_data(
        &self,
        image: &FinalImage,
        data_bytes: &[u8],
        layout: &FinalImageLayout,
    ) -> Result<Vec<crate::MachoRebasePointer>, Diagnostic> {
        let mut pointers = Vec::with_capacity(self.sites.len());
        for site in &self.sites {
            let symbol_address = final_image_symbol_address(image, site.symbol, layout)
                .ok_or_else(|| {
                    Diagnostic::error(
                        "Mach-O rebase site lost its exact internal symbol before publication",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
                })?;
            let expected = symbol_address
                .checked_add_signed(site.addend)
                .ok_or_else(|| {
                    Diagnostic::error("Mach-O rebase preferred pointer overflows after addend")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
                })?;
            let end = site.offset.checked_add(POINTER_WIDTH).ok_or_else(|| {
                Diagnostic::error("Mach-O rebase pointer site overflows")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
            })?;
            let bytes = data_bytes.get(site.offset..end).ok_or_else(|| {
                Diagnostic::error("Mach-O rebase pointer site exceeds initialized data")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
            })?;
            let actual = u64::from_le_bytes(bytes.try_into().map_err(|_| {
                Diagnostic::error("Mach-O rebase pointer site has the wrong byte width")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
            })?);
            if actual != expected {
                return Err(Diagnostic::error(format!(
                    "Mach-O rebase pointer at data byte {} does not match its preferred internal symbol address",
                    site.offset
                )).with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
            }
            pointers.push(crate::MachoRebasePointer {
                data_offset: site.offset,
                preferred_address: expected,
            });
        }
        Ok(pointers)
    }
}

pub(crate) fn macho_rebase_info_for_segment(
    image: &FinalImage,
    data_segment: u8,
) -> Result<MachoRebaseInfo, Diagnostic> {
    if data_segment > 0xf {
        return Err(Diagnostic::error(
            "Mach-O rebase segment index exceeds its four-bit immediate",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
    }

    if image.relocation_table.relocations.is_empty() {
        return Ok(MachoRebaseInfo {
            data_segment,
            sites: Vec::new(),
        });
    }

    let mut sites: Vec<MachoRebaseSite> = Vec::new();
    let mut strictly_increasing = true;
    for (_, relocation) in image.relocation_table.relocations.iter() {
        if relocation.kind != RelocationKind::Absolute64 {
            continue;
        }
        if relocation.section != FinalImageSection::Data {
            return Err(Diagnostic::error(format!(
                "Mach-O internal pointer relocation targets unsupported section {:?}; expected initialized data",
                relocation.section
            )).with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
        if relocation.byte_width != POINTER_WIDTH {
            return Err(Diagnostic::error(format!(
                "Mach-O internal pointer relocation at data byte {} has width {}, expected {POINTER_WIDTH}",
                relocation.offset, relocation.byte_width
            )).with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
        if !relocation.offset.is_multiple_of(POINTER_WIDTH) {
            return Err(Diagnostic::error(format!(
                "Mach-O internal pointer relocation at data byte {} is not pointer-aligned",
                relocation.offset
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
        let end = relocation
            .offset
            .checked_add(POINTER_WIDTH)
            .ok_or_else(|| {
                Diagnostic::error("Mach-O internal pointer relocation overflows")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
            })?;
        if end > image.memory.data.len() {
            return Err(Diagnostic::error(format!(
                "Mach-O internal pointer relocation at data byte {} exceeds initialized data",
                relocation.offset
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
        if !image
            .symbol_table
            .symbols
            .is_valid(relocation.symbol_handle)
            || image
                .symbol_table
                .symbols
                .get(relocation.symbol_handle)
                .section
                == FinalImageSection::None
        {
            return Err(Diagnostic::error(format!(
                "Mach-O internal pointer relocation at data byte {} does not target an internal image symbol",
                relocation.offset
            )).with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
        }
        if sites.is_empty() {
            sites.reserve(image.relocation_table.relocations.len());
        } else if let Some(prev) = sites.last()
            && relocation.offset <= prev.offset
        {
            strictly_increasing = false;
        }
        sites.push(MachoRebaseSite {
            offset: relocation.offset,
            symbol: relocation.symbol_handle,
            addend: relocation.addend,
        });
    }
    if sites.is_empty() {
        return Ok(MachoRebaseInfo {
            data_segment,
            sites,
        });
    }
    if !strictly_increasing {
        let mut unsorted = false;
        for pair in sites.windows(2) {
            match pair[0].offset.cmp(&pair[1].offset) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => {
                    return Err(Diagnostic::error(
                        "Mach-O internal pointer relocations contain a duplicate data site",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
                }
                std::cmp::Ordering::Greater => {
                    unsorted = true;
                    break;
                }
            }
        }
        if unsorted {
            sites.sort_unstable_by_key(|site| site.offset);
            if sites
                .windows(2)
                .any(|pair| pair[0].offset == pair[1].offset)
            {
                return Err(Diagnostic::error(
                    "Mach-O internal pointer relocations contain a duplicate data site",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed));
            }
        }
    }

    Ok(MachoRebaseInfo {
        data_segment,
        sites,
    })
}

impl MachoRebaseInfo {
    pub(crate) fn encoded_capacity(&self) -> usize {
        // Sorted sites make the last offset the widest ULEB in the stream.
        self.sites.last().map_or(0, |last| {
            2 + self.sites.len() * (2 + super::uleb128_len(last.offset as u64))
        })
    }

    pub(crate) fn write_to(&self, bytes: &mut Vec<u8>) {
        if self.sites.is_empty() {
            return;
        }
        bytes.push(REBASE_OPCODE_SET_TYPE_IMM | REBASE_TYPE_POINTER);
        for site in &self.sites {
            bytes.push(REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB | self.data_segment);
            write_uleb128(bytes, site.offset as u64);
            bytes.push(REBASE_OPCODE_DO_REBASE_IMM_TIMES | 1);
        }
        bytes.push(REBASE_OPCODE_DONE);
    }
}

#[cfg(test)]
mod tests;
