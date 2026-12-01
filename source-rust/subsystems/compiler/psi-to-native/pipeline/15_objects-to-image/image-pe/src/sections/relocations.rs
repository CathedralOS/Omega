use image::{FinalImage, FinalImageSection};
use native_object::RelocationKind;

const REL_BASED_DIR64: u16 = 10;
const REL_BASED_ABSOLUTE: u16 = 0;

pub(crate) struct BaseRelocations {
    pub(crate) bytes: Vec<u8>,
}

pub(crate) fn build_base_relocations(
    image: &FinalImage,
    text_rva: u32,
    data_rva: u32,
    extra_rvas: &[u32],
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
    rvas.extend_from_slice(extra_rvas);
    if rvas.is_empty() {
        return BaseRelocations { bytes: Vec::new() };
    }
    rvas.sort_unstable();

    let mut bytes = Vec::new();
    let mut index = 0;
    while index < rvas.len() {
        let page = rvas[index] & !0xFFF;
        let block_start = index;
        while index < rvas.len() && (rvas[index] & !0xFFF) == page {
            index += 1;
        }
        let entries = &rvas[block_start..index];
        let mut entry_words: Vec<u16> = entries
            .iter()
            .map(|rva| (REL_BASED_DIR64 << 12) | (rva & 0xFFF) as u16)
            .collect();
        if entry_words.len() % 2 == 1 {
            entry_words.push(REL_BASED_ABSOLUTE << 12);
        }
        let block_size = 8 + entry_words.len() * 2;
        bytes.extend(page.to_le_bytes());
        bytes.extend((block_size as u32).to_le_bytes());
        for word in entry_words {
            bytes.extend(word.to_le_bytes());
        }
    }

    BaseRelocations { bytes }
}

#[cfg(test)]
mod tests;
