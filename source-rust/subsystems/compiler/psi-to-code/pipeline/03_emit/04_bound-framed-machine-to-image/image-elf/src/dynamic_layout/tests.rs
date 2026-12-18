// Unit tests for Step 1 dynamic ELF layout planning, segment congruence, AArch64 ADRP envelope checks, and entry/BSS preflight rejections.

use super::{
    COMPLETE_SECTION_NAME_TABLE, DynamicSectionIndex, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_INTERP,
    PT_LOAD, aarch64_page_delta_covers_extent, plan_dynamic_layout,
};
use crate::image_elf::constants::elf_page_size;
use crate::image_elf::test_support::{IMPORTS, dynamic_import_inputs, import_image, text_entry};
use target::TargetProfile;

#[test]
fn both_targets_plan_ordered_congruent_wx_segments_and_fourteen_sections() {
    for target in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        let (mut image, interpreter, _) =
            dynamic_import_inputs(target, &IMPORTS, "__omega_layout_", "valid", "valid");
        text_entry(&mut image, 0);
        let plan = plan_dynamic_layout(&image, &interpreter).expect("layout plan");
        assert_eq!(plan.sections.len(), 14);
        assert_eq!(plan.program_headers.len(), 5);
        assert_eq!(plan.program_headers[0].segment_type, PT_INTERP);
        assert_eq!(plan.program_headers[1].segment_type, PT_LOAD);
        assert_eq!(plan.program_headers[1].flags, PF_R);
        assert_eq!(plan.program_headers[2].segment_type, PT_LOAD);
        assert_eq!(plan.program_headers[2].flags, PF_R | PF_X);
        assert_eq!(plan.program_headers[3].segment_type, PT_LOAD);
        assert_eq!(plan.program_headers[3].flags, PF_R | PF_W);
        assert_eq!(plan.program_headers[4].segment_type, PT_DYNAMIC);
        let page_size = elf_page_size(target.native_target().architecture);
        for load in &plan.program_headers[1..=3] {
            assert_eq!(load.alignment, page_size);
            assert_eq!(
                load.file_offset % page_size,
                load.virtual_address % page_size
            );
        }
        let shstrtab = plan.section(DynamicSectionIndex::SectionNameTable);
        assert_eq!(shstrtab.virtual_address, 0);
        assert_eq!(
            shstrtab.byte_size as usize,
            COMPLETE_SECTION_NAME_TABLE.len()
        );
    }
}

#[test]
fn aarch64_adrp_envelope_uses_four_kibibyte_page_boundaries() {
    assert!(aarch64_page_delta_covers_extent(0x41_0000, 0x42_0000, 32).unwrap());
    assert!(
        !aarch64_page_delta_covers_extent(0x40_0000, 0x1_0040_0000, 32).unwrap(),
        "addresses beyond +-4 GiB must fail the 4 KiB ADRP envelope"
    );
}

#[test]
fn invalid_bss_alignment_and_missing_entry_reject() {
    let target = TargetProfile::LinuxX64;
    let (mut image, interpreter, _) =
        dynamic_import_inputs(target, &IMPORTS, "__omega_bss_", "valid", "valid");
    assert!(
        plan_dynamic_layout(&image, &interpreter).is_err(),
        "missing entry symbol must reject"
    );
    text_entry(&mut image, 0);
    image.memory.bss_alignment = 6;
    assert!(
        plan_dynamic_layout(&image, &interpreter).is_err(),
        "non-power-of-two BSS alignment must reject"
    );
    let empty_image = import_image(target, 8, 1);
    assert!(plan_dynamic_layout(&empty_image, &interpreter).is_err());
}

#[test]
fn aarch64_dynamic_entry_rejects_a_misaligned_function() {
    let (mut image, interpreter, _) = dynamic_import_inputs(
        TargetProfile::LinuxArm64,
        &IMPORTS,
        "__omega_layout_",
        "valid",
        "valid",
    );
    text_entry(&mut image, 2);
    let error = plan_dynamic_layout(&image, &interpreter)
        .err()
        .expect("misaligned entry");
    assert!(error.message.contains("AArch64 entry"));
}
