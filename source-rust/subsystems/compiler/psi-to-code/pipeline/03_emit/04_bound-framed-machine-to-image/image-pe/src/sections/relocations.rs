// Encodes 4 KiB-paged PE `.reloc` base-relocation blocks for `Absolute64` sites in `.text` and `.data`.

use image::{FinalImage, FinalImageSection};
use native_object::RelocationKind;

const REL_BASED_DIR64: u16 = 10;
const REL_BASED_ABSOLUTE: u16 = 0;

pub(crate) struct BaseRelocations {
    pub(crate) bytes: Vec<u8>, // Encoded PE base-relocation blocks; empty when no `Absolute64` sites exist.
}

pub(crate) fn build_base_relocations(
    image: &FinalImage,
    text_rva: u32,
    data_rva: u32,
) -> BaseRelocations {
    let mut rvas: Vec<u32> = image
        .relocation_table
        .relocations
        .iter()
        .filter(|(_, relocation)| relocation.kind == RelocationKind::Absolute64)
        .filter_map(|(_, relocation)| {
            let section_rva = match relocation.section {
                FinalImageSection::Text => text_rva,
                FinalImageSection::Data => data_rva,
                FinalImageSection::Bss | FinalImageSection::None => return None,
            };
            Some(section_rva + relocation.offset as u32)
        })
        .collect();
    if rvas.is_empty() {
        return BaseRelocations { bytes: Vec::new() };
    }
    if !rvas.is_sorted() {
        rvas.sort_unstable();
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
        let block_size = 8 + (entries.len() + pad) * 2;
        bytes.reserve(block_size);
        bytes.extend_from_slice(&page.to_le_bytes());
        bytes.extend_from_slice(&(block_size as u32).to_le_bytes());
        for &rva in entries {
            let word = (REL_BASED_DIR64 << 12) | (rva & 0xFFF) as u16;
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        if pad == 1 {
            bytes.extend_from_slice(&(REL_BASED_ABSOLUTE << 12).to_le_bytes());
        }
    }

    BaseRelocations { bytes }
}

#[cfg(test)]
mod tests;
