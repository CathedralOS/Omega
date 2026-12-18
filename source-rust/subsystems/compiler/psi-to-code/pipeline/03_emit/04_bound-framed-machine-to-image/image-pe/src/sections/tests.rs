// Unit tests for PE section RVA and raw-offset layout planning.

use super::{plan_pe_sections, rdata_rva_after_text};
use crate::constants::{FILE_ALIGNMENT, SECTION_ALIGNMENT, TEXT_RVA};
use arena::Handle;
use image::FinalImage;

#[test]
fn plans_pe_sections_with_data_and_bss() {
    let image = FinalImage::with_capacity(
        FinalImage::default().target,
        image::FinalImageMemory {
            text: vec![0; 3],
            data: vec![0; 5],
            bss_size: 7,
            ..Default::default()
        },
        Handle::invalid(),
        0,
        0,
        0,
    );

    let sections = plan_pe_sections(&image, 9).unwrap();

    assert_eq!(sections.section_count, 4);
    assert_eq!(sections.text_raw_size, FILE_ALIGNMENT);
    assert_eq!(sections.rdata_raw_size, FILE_ALIGNMENT);
    assert_eq!(sections.data_raw_size, FILE_ALIGNMENT);
    assert_eq!(sections.rdata_rva, TEXT_RVA + SECTION_ALIGNMENT as u32);
    assert_eq!(sections.rdata_rva, rdata_rva_after_text(&image).unwrap());
    assert_eq!(sections.data_rva, TEXT_RVA + SECTION_ALIGNMENT as u32 * 2);
    assert_eq!(sections.bss_rva, TEXT_RVA + SECTION_ALIGNMENT as u32 * 3);
    assert_eq!(
        sections.size_of_image,
        TEXT_RVA + SECTION_ALIGNMENT as u32 * 4
    );
    assert!(!sections.has_reloc);
    assert!(sections.reloc.bytes.is_empty());
}
