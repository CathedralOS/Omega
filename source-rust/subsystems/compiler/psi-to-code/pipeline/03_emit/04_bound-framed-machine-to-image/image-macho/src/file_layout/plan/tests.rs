// Unit tests for `plan_macho_container` segment, BSS, and `__LINKEDIT` offsets.

use super::{MachoLinkeditSizes, plan_macho_container};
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
        MachoLinkeditSizes {
            import_count: 1,
            bind_size: 12,
            ..Default::default()
        },
        &[crate::dyld_linking::load_commands::MachoDylib::LIBSYSTEM],
        "omega-program",
        MachoIsa::Aarch64,
        None,
    )
    .expect("valid Mach-O plan");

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
    assert_eq!(plan.code_signature_offset, PAGE_SIZE * 2 + 16);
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
        MachoLinkeditSizes {
            rebase_size: 5,
            ..Default::default()
        },
        &[crate::dyld_linking::load_commands::MachoDylib::LIBSYSTEM],
        "omega-program",
        MachoIsa::Aarch64,
        None,
    )
    .expect("valid rebase-only Mach-O plan");

    assert!(plan.has_dyld_info);
    assert_eq!(plan.rebase_offset, PAGE_SIZE * 2);
    assert_eq!(plan.bind_offset, plan.rebase_offset + 8);
    assert_eq!(plan.linkedit_offset, plan.rebase_offset);
    assert_eq!(plan.code_signature_offset, PAGE_SIZE * 2 + 16);
}

#[test]
fn text_only_image_aligns_linkedit_vmaddr_to_linkedit_offset_even_with_rebases() {
    let image = crate::test_support::image(
        FinalImage::default().target,
        image::FinalImageMemory {
            text: vec![0; 4],
            data: Vec::new(),
            bss_size: 0,
            bss_alignment: 8,
        },
    );

    let plan = plan_macho_container(
        &image,
        MachoLinkeditSizes {
            rebase_size: 16,
            ..Default::default()
        },
        &[crate::dyld_linking::load_commands::MachoDylib::LIBSYSTEM],
        "omega-program",
        MachoIsa::Aarch64,
        None,
    )
    .expect("valid text-only Mach-O plan");

    assert!(!plan.has_data_segment);
    assert_eq!(plan.linkedit_offset, PAGE_SIZE);
    assert_eq!(plan.bind_offset, PAGE_SIZE + 16);
    assert_eq!(
        plan.linkedit_vmaddr,
        MACHO_EXECUTABLE_BASE + plan.linkedit_offset as u64
    );
    assert_eq!(plan.linkedit_vmaddr % PAGE_SIZE as u64, 0);
}

#[test]
fn plan_macho_container_rejects_overflowing_bss_and_linkedit_sizes() {
    let overflow_bss = crate::test_support::image(
        FinalImage::default().target,
        image::FinalImageMemory {
            text: vec![0; 4],
            data: Vec::new(),
            bss_size: usize::MAX,
            bss_alignment: 8,
        },
    );
    let err = plan_macho_container(
        &overflow_bss,
        MachoLinkeditSizes::default(),
        &[crate::dyld_linking::load_commands::MachoDylib::LIBSYSTEM],
        "omega-program",
        MachoIsa::Aarch64,
        None,
    )
    .err()
    .expect("usize::MAX BSS size must return Diagnostic instead of panicking");
    assert!(err.message.contains("overflows"), "{err:?}");

    let small = crate::test_support::image(
        FinalImage::default().target,
        image::FinalImageMemory {
            text: vec![0; 4],
            ..Default::default()
        },
    );
    let err = plan_macho_container(
        &small,
        MachoLinkeditSizes {
            strtab_size: usize::MAX,
            ..Default::default()
        },
        &[crate::dyld_linking::load_commands::MachoDylib::LIBSYSTEM],
        "omega-program",
        MachoIsa::Aarch64,
        None,
    )
    .err()
    .expect("usize::MAX strtab size must return Diagnostic instead of panicking");
    assert!(err.message.contains("overflows"), "{err:?}");
}
