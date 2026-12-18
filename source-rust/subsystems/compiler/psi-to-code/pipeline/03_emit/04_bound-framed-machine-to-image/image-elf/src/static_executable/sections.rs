// Static ELF64 segment and section file-offset / virtual-address planner.

use crate::image_elf::constants::{
    ELF_HEADER_SIZE, IMAGE_BASE, PROGRAM_HEADER_COUNT, PROGRAM_HEADER_SIZE, elf_page_size,
};
use crate::image_elf::static_executable::layout::{align_to, align_to_u64};
use diagnostics::Diagnostic;
use image::{FinalImage, FinalImageLayout};

pub(crate) struct ElfSections {
    pub(crate) text_offset: usize,
    pub(crate) data_offset: usize, // 0 when `.data` is empty so the file ends right after `.text`.
    pub(crate) text_address: u64,
    pub(crate) data_address: u64,
    pub(crate) bss_address: u64,
    pub(crate) data_memory_size: u64, // Covers `.data`, BSS alignment gap, and `.bss`.
    pub(crate) page_size: u64,        // :Aarch64PageSizeSplit
}

impl ElfSections {
    pub(crate) fn final_image_layout(&self) -> FinalImageLayout {
        FinalImageLayout {
            text_address: self.text_address,
            data_address: self.data_address,
            bss_address: self.bss_address,
        }
    }
}

/// The text lies inside the first load segment, which maps from file
/// offset 0, so the loader does not require this alignment; it keeps the
/// text start where earlier images placed it.
const TEXT_OFFSET_ALIGNMENT: usize = 0x1000;

pub(crate) fn plan_elf_sections(image: &FinalImage) -> Result<ElfSections, Diagnostic> {
    if !image.memory.bss_alignment.is_power_of_two() {
        return Err(
            Diagnostic::error("source BSS alignment must be a nonzero power of two")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed),
        );
    }
    let page_size = elf_page_size(image.target.architecture);
    let text_offset = align_to(
        ELF_HEADER_SIZE + PROGRAM_HEADER_SIZE * PROGRAM_HEADER_COUNT,
        TEXT_OFFSET_ALIGNMENT,
    );
    let text_end = text_offset + image.memory.text.len();
    let text_address = IMAGE_BASE + text_offset as u64;
    // The data segment must start on a virtual page of its own on every kernel
    // page size the target allows, or its mapping overlaps the text. When there
    // are no initialized data bytes (`FileSiz == 0`), keep file `p_offset` at
    // `0` (congruent mod `page_size`) so the ELF file terminates at `text_end`.
    let (data_offset, data_address) = if image.memory.data.is_empty() {
        (0, align_to_u64(IMAGE_BASE + text_end as u64, page_size))
    } else {
        let data_offset = align_to(text_end, page_size as usize);
        (data_offset, IMAGE_BASE + data_offset as u64)
    };
    let bss_address = align_to_u64(
        data_address + image.memory.data.len() as u64,
        image.memory.bss_alignment as u64,
    );
    let data_memory_size = (bss_address - data_address)
        .checked_add(image.memory.bss_size as u64)
        .ok_or_else(|| {
            Diagnostic::error("ELF data memory size overflows u64")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
        })?;

    Ok(ElfSections {
        text_offset,
        data_offset,
        text_address,
        data_address,
        bss_address,
        data_memory_size,
        page_size,
    })
}
