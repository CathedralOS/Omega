// Encodes 4 KiB-paged PE `.reloc` base-relocation blocks for `Absolute64` sites in `.text` and `.data`.

use diagnostics::Diagnostic;
use image::{FinalImage, FinalImageSection};
use native_object::RelocationKind;

const REL_BASED_DIR64: u16 = 10;
const REL_BASED_ABSOLUTE: u16 = 0;
const POINTER_WIDTH: usize = 8;

#[derive(Debug)]
pub(crate) struct BaseRelocations {
    pub(crate) bytes: Vec<u8>, // Encoded PE base-relocation blocks; empty when no `Absolute64` sites exist.
}

fn relocation_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
}

pub(crate) fn build_base_relocations(
    image: &FinalImage,
    text_rva: u32,
    data_rva: u32,
) -> Result<BaseRelocations, Diagnostic> {
    let mut rvas: Vec<u32> = Vec::new();
    for (_, relocation) in image.relocation_table.relocations.iter() {
        if relocation.kind != RelocationKind::Absolute64 {
            continue;
        }
        let (section_rva, section_len, section_name) = match relocation.section {
            FinalImageSection::Text => (text_rva, image.memory.text.len(), ".text"),
            FinalImageSection::Data => (data_rva, image.memory.data.len(), ".data"),
            FinalImageSection::Bss | FinalImageSection::None => {
                return Err(relocation_error(format!(
                    "PE base relocation targets unsupported section {:?}",
                    relocation.section
                )));
            }
        };
        if relocation.byte_width != POINTER_WIDTH {
            return Err(relocation_error(format!(
                "PE base relocation in `{section_name}` at offset {} has width {}, expected {POINTER_WIDTH}",
                relocation.offset, relocation.byte_width
            )));
        }
        if relocation
            .offset
            .checked_add(POINTER_WIDTH)
            .is_none_or(|end| end > section_len)
        {
            return Err(relocation_error(format!(
                "PE base relocation in `{section_name}` at offset {} exceeds section length {section_len}",
                relocation.offset
            )));
        }
        let rva = u32::try_from(relocation.offset)
            .ok()
            .and_then(|offset| section_rva.checked_add(offset))
            .filter(|rva| rva.checked_add(POINTER_WIDTH as u32).is_some())
            .ok_or_else(|| {
                relocation_error(format!(
                    "PE base relocation in `{section_name}` at offset {} exceeds 32-bit PE address space",
                    relocation.offset
                ))
            })?;
        rvas.push(rva);
    }
    if rvas.is_empty() {
        return Ok(BaseRelocations { bytes: Vec::new() });
    }
    if !rvas.is_sorted() {
        rvas.sort_unstable();
    }
    for pair in rvas.windows(2) {
        if pair[0]
            .checked_add(POINTER_WIDTH as u32)
            .is_none_or(|end| end > pair[1])
        {
            return Err(relocation_error(format!(
                "PE base relocations contain duplicate or overlapping 64-bit sites at RVAs {:#x} and {:#x}",
                pair[0], pair[1]
            )));
        }
    }

    let mut bytes = Vec::with_capacity(rvas.len() * 2 + 8);
    let mut index = 0;
    while index < rvas.len() {
        let page = rvas[index] & !0xFFF;
        let block_start = index;
        while index < rvas.len() && (rvas[index] & !0xFFF) == page {
            index += 1;
        }
        let entries = &rvas[block_start..index];
        // Each PE base-relocation block must start on a 32-bit boundary, so an
        // odd number of 2-byte entries gets one `REL_BASED_ABSOLUTE` pad entry.
        let pad = entries.len() & 1;
        let block_size = entries
            .len()
            .checked_add(pad)
            .and_then(|count| count.checked_mul(2))
            .and_then(|entry_bytes| entry_bytes.checked_add(8))
            .ok_or_else(|| relocation_error("PE base-relocation block size overflows"))?;
        let block_size_u32 = u32::try_from(block_size)
            .map_err(|_| relocation_error("PE base-relocation block size exceeds 32 bits"))?;
        bytes.reserve(block_size);
        bytes.extend_from_slice(&page.to_le_bytes());
        bytes.extend_from_slice(&block_size_u32.to_le_bytes());
        for &rva in entries {
            let word = (REL_BASED_DIR64 << 12) | (rva & 0xFFF) as u16;
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        if pad == 1 {
            bytes.extend_from_slice(&(REL_BASED_ABSOLUTE << 12).to_le_bytes());
        }
    }

    Ok(BaseRelocations { bytes })
}

#[cfg(test)]
mod tests;
