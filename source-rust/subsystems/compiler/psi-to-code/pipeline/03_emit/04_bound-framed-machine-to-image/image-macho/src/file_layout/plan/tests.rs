// Unit tests for `plan_macho_container` segment, BSS, and `__LINKEDIT` offsets.

use super::plan_macho_container;
use crate::file_layout::constants::MACHO_EXECUTABLE_BASE;
use crate::isa::MachoIsa;
use image::FinalImage;

const PAGE_SIZE: usize = 0x4000;

#[test]
fn plans_macho_data_bss_and_linkedit_layout() {
    let image = crate::test_support::image(
        FinalImage::default().target,
        image::FinalImageMemory {
            text: vec![0; 3],
            data: vec![0; 5],
            bss_size: 7,
            bss_alignment: 8,
        },
    );

    let plan = plan_macho_container(
        &image,
        1,
        0,
        12,
        &[crate::dyld_linking::load_commands::MachoDylib::LIBSYSTEM],
        "omega-program",
        MachoIsa::Aarch64,
        None,
        0,
        0,
        0,
    );

    assert!(plan.has_dyld_info);
    assert!(plan.has_data_segment);
    assert_eq!(plan.command_count, 13);
    assert_eq!(plan.data_offset, PAGE_SIZE);
    assert_eq!(
        plan.text_address,
        MACHO_EXECUTABLE_BASE + plan.text_offset as u64
    );
    assert_eq!(plan.data_address, MACHO_EXECUTABLE_BASE + PAGE_SIZE as u64);
    assert_eq!(plan.bss_address, plan.data_address + 8);
    assert_eq!(plan.data_vm_size, PAGE_SIZE as u64);
    assert_eq!(plan.bind_offset, PAGE_SIZE * 2);
    assert_eq!(plan.code_signature_offset, PAGE_SIZE * 3);
    assert_eq!(plan.linkedit_vmaddr, plan.data_address + plan.data_vm_size);
    assert!(plan.linkedit_filesize >= plan.code_signature_size);
}

#[test]
fn rebase_only_image_keeps_distinct_linkedit_offsets() {
    let image = crate::test_support::image(
        FinalImage::default().target,
        image::FinalImageMemory {
            text: vec![0; 4],
            data: vec![0; 8],
            ..Default::default()
        },
    );

    let plan = plan_macho_container(
        &image,
        0,
        5,
        0,
        &[crate::dyld_linking::load_commands::MachoDylib::LIBSYSTEM],
        "omega-program",
        MachoIsa::Aarch64,
        None,
        0,
        0,
        0,
    );

    assert!(plan.has_dyld_info);
    assert_eq!(plan.rebase_offset, PAGE_SIZE * 2);
    assert_eq!(plan.bind_offset, plan.rebase_offset + 8);
    assert_eq!(plan.linkedit_offset, plan.rebase_offset);
    assert_eq!(plan.code_signature_offset, PAGE_SIZE * 3);
}
