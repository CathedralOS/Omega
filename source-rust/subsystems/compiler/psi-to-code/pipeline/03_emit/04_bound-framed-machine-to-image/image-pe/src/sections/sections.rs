// We compute the single-pass PE32+ section layout (`PeSections`) and
// deterministic 4 KiB-paged base relocation blocks (`BaseRelocations` in
// `.reloc`) from the final `.text`, `.rdata`, `.data`, and `.bss` extents.
//
// Sections always follow the fixed order `.text`, `.rdata`, `.data`, `.reloc`,
// `.bss`. Each non-empty section advances the virtual RVA cursor by
// `SECTION_ALIGNMENT` (4 KiB) and the raw file cursor by `FILE_ALIGNMENT`
// (512 bytes), except `.bss` which occupies virtual space only (`raw_size = 0`).
// Because `.reloc` records only page-relative offsets of `Absolute64` sites in
// `.text` and `.data`, we can build `.reloc` as soon as `data_rva` is known,
// before general relocation patching runs.

use crate::constants::{
    COFF_HEADER_SIZE, DOS_HEADER_SIZE, FILE_ALIGNMENT, IMAGE_BASE, OPTIONAL_HEADER_SIZE,
    SECTION_ALIGNMENT, SECTION_HEADER_SIZE, TEXT_RVA,
};
use diagnostics::Diagnostic;
use image::{FinalImage, FinalImageLayout};
use relocations::{BaseRelocations, build_base_relocations};

pub(crate) struct PeSections {
    // Unaligned virtual byte counts for `.text` and `.rdata`.
    pub(crate) text_virtual_size: usize,
    pub(crate) rdata_virtual_size: usize,
    // Presence flags for optional sections (`.text` is always emitted).
    pub(crate) has_rdata: bool,
    pub(crate) has_data: bool,
    pub(crate) has_reloc: bool,
    pub(crate) has_bss: bool,
    pub(crate) section_count: usize,
    // `FILE_ALIGNMENT`-rounded sizes and on-disk file offsets.
    pub(crate) headers_size: usize,
    pub(crate) text_raw_size: usize,
    pub(crate) rdata_raw_size: usize,
    pub(crate) data_raw_size: usize,
    pub(crate) reloc_raw_size: usize,
    pub(crate) text_raw: usize,
    pub(crate) rdata_raw: usize,
    pub(crate) data_raw: usize,
    pub(crate) reloc_raw: usize,
    // `SECTION_ALIGNMENT`-aligned 32-bit RVAs and total virtual image span.
    pub(crate) rdata_rva: u32,
    pub(crate) data_rva: u32,
    pub(crate) reloc_rva: u32,
    pub(crate) bss_rva: u32,
    pub(crate) size_of_image: u32,
    pub(crate) reloc: BaseRelocations,
}

impl PeSections {
    pub(crate) const fn final_image_layout(&self) -> FinalImageLayout {
        FinalImageLayout {
            text_address: IMAGE_BASE + TEXT_RVA as u64,
            data_address: IMAGE_BASE + self.data_rva as u64,
            bss_address: IMAGE_BASE + self.bss_rva as u64,
        }
    }
}

/// PE32+ stores every section RVA and `SizeOfImage` in 32 bits. Return the
/// aligned RVA after a section of `size` bytes at `start`, and refuse a
/// section that would end past that space rather than truncate its size.
fn next_section_rva(start: u32, size: usize, section: &str) -> Result<u32, Diagnostic> {
    u32::try_from(size)
        .ok()
        .and_then(|size| start.checked_add(size))
        .and_then(|end| end.checked_next_multiple_of(SECTION_ALIGNMENT as u32))
        .ok_or_else(|| {
            Diagnostic::error(format!(
                "PE `{section}` of {size} bytes at RVA {start:#x} exceeds the 32-bit PE address space"
            )).with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
        })
}

pub(crate) fn rdata_rva_after_text(image: &FinalImage) -> Result<u32, Diagnostic> {
    if image.memory.text.is_empty() {
        return Err(
            Diagnostic::error("PE image cannot emit an empty .text section")
                .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed),
        );
    }
    next_section_rva(TEXT_RVA, image.memory.text.len(), ".text")
}

fn checked_file_aligned_size(size: usize, section: &str) -> Result<usize, Diagnostic> {
    size.checked_next_multiple_of(FILE_ALIGNMENT)
        .filter(|&aligned| u32::try_from(aligned).is_ok())
        .ok_or_else(|| {
            Diagnostic::error(format!(
                "PE `{section}` raw size of {size} bytes exceeds the 32-bit PE file range"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
        })
}

fn checked_raw_offset(start: usize, size: usize, section: &str) -> Result<usize, Diagnostic> {
    start
        .checked_add(size)
        .filter(|&end| u32::try_from(end).is_ok())
        .ok_or_else(|| {
            Diagnostic::error(format!(
                "PE `{section}` raw file offset exceeds the 32-bit PE file range"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
        })
}

pub(crate) fn plan_pe_sections(
    image: &FinalImage,
    rdata_virtual_size: usize,
) -> Result<PeSections, Diagnostic> {
    if !image.memory.bss_alignment.is_power_of_two() {
        return Err(
            Diagnostic::error("PE BSS alignment must be a nonzero power of two")
                .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed),
        );
    }
    if image.memory.bss_size > 0 && image.memory.bss_alignment > SECTION_ALIGNMENT {
        return Err(Diagnostic::error(format!(
            "PE BSS alignment {} exceeds PE section alignment {SECTION_ALIGNMENT}",
            image.memory.bss_alignment
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
    }
    let text_virtual_size = image.memory.text.len();
    let rdata_rva = rdata_rva_after_text(image)?;
    let data_rva = next_section_rva(rdata_rva, rdata_virtual_size, ".rdata")?;
    let reloc = build_base_relocations(image, TEXT_RVA, data_rva)?;
    let has_reloc = !reloc.bytes.is_empty();
    let reloc_rva = next_section_rva(data_rva, image.memory.data.len(), ".data")?;
    let bss_rva = next_section_rva(reloc_rva, reloc.bytes.len(), ".reloc")?;
    let size_of_image = next_section_rva(bss_rva, image.memory.bss_size, ".bss")?;
    let has_data = !image.memory.data.is_empty();
    let has_bss = image.memory.bss_size > 0;
    let has_rdata = rdata_virtual_size > 0;
    let section_count = 1
        + usize::from(has_rdata)
        + usize::from(has_data)
        + usize::from(has_reloc)
        + usize::from(has_bss);
    let headers_size = checked_file_aligned_size(
        DOS_HEADER_SIZE
            + 4
            + COFF_HEADER_SIZE
            + OPTIONAL_HEADER_SIZE
            + section_count * SECTION_HEADER_SIZE,
        "headers",
    )?;
    let text_raw_size = checked_file_aligned_size(image.memory.text.len(), ".text")?;
    let rdata_raw_size = checked_file_aligned_size(rdata_virtual_size, ".rdata")?;
    let data_raw_size = checked_file_aligned_size(image.memory.data.len(), ".data")?;
    let reloc_raw_size = checked_file_aligned_size(reloc.bytes.len(), ".reloc")?;
    let text_raw = headers_size;
    let rdata_raw = checked_raw_offset(text_raw, text_raw_size, ".rdata")?;
    let data_raw = checked_raw_offset(rdata_raw, rdata_raw_size, ".data")?;
    let reloc_raw = checked_raw_offset(data_raw, data_raw_size, ".reloc")?;
    checked_raw_offset(reloc_raw, reloc_raw_size, "image end")?;

    Ok(PeSections {
        text_virtual_size,
        rdata_virtual_size,
        has_rdata,
        has_data,
        has_reloc,
        has_bss,
        section_count,
        headers_size,
        text_raw_size,
        rdata_raw_size,
        data_raw_size,
        reloc_raw_size,
        text_raw,
        rdata_raw,
        data_raw,
        reloc_raw,
        rdata_rva,
        data_rva,
        reloc_rva,
        bss_rva,
        size_of_image,
        reloc,
    })
}

#[cfg(test)]
mod tests;

pub(crate) mod relocations;
