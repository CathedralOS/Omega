// Unit tests for static ELF64 emission across x86-64, AArch64, and RISC-V, including page alignment, empty-`.data` omission, and entry-instruction validation.

use crate::image_elf::constants::elf_page_size;
use crate::image_elf::emit_elf_executable;
use arena::Handle;
use image::{FinalImage, FinalImageSection, FinalImageSymbol};

#[test]
fn riscv64_static_entry_keeps_pc_relative_bytes_and_lp64d_flags() {
    use crate::image_elf::emit_riscv64_executable;
    use image::{ImageVerificationError, verify_elf64_image};

    // AUIPC and ADDI load the address of the three-byte literal after ecall.
    let mut text = [
        0x0000_0597u32,
        0x0145_8593,
        0x02a0_0513,
        0x05d0_0893,
        0x0000_0073,
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect::<Vec<_>>();
    text.extend_from_slice(b"odd");
    let emitted = emit_riscv64_executable(text.clone()).unwrap();
    let verified = verify_elf64_image(&emitted.bytes).unwrap();
    assert_eq!(verified.architecture, target::Architecture::Riscv64);
    assert_eq!(verified.entry_point, 0x401000);
    assert_eq!(&emitted.bytes[18..20], &243u16.to_le_bytes());
    assert_eq!(&emitted.bytes[48..52], &4u32.to_le_bytes());
    assert_eq!(&emitted.bytes[0x1000..], text);
    assert_eq!(emitted.imports, 0);
    assert_eq!(emitted.relocations, 0);
    assert!(emit_riscv64_executable(vec![0x13; 3]).is_err());
    assert!(emit_riscv64_executable(vec![0; 4]).is_err());
    assert!(emit_riscv64_executable(vec![0xff; 4]).is_err());

    let mut invalid = emitted.bytes.to_vec();
    invalid[48] = 0;
    assert_eq!(
        verify_elf64_image(&invalid),
        Err(ImageVerificationError::InvalidHeaderLayout)
    );
    invalid[48] = 4;
    invalid[24] |= 2;
    assert_eq!(
        verify_elf64_image(&invalid),
        Err(ImageVerificationError::InvalidEntryPoint)
    );
}

#[test]
fn riscv64_static_relocations_bind_absolute_addresses_and_reject_foreign_instructions() {
    use crate::image_elf::test_support::{relocation_image, text_entry};
    use image::FinalImageRelocation;
    use native_object::RelocationKind;

    let mut image = relocation_image(target::NativeTarget::linux_riscv64(), 16);
    text_entry(&mut image, 4);
    image.memory.data.resize(8, 0);
    image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Data,
            offset: 0,
            byte_width: 8,
            symbol_handle: image.symbol_table.entry_symbol,
            addend: 4,
            kind: RelocationKind::Absolute64,
        });
    let output = emit_elf_executable(image.clone()).unwrap();
    assert_eq!(&output.final_data_bytes[..], &0x401008u64.to_le_bytes());
    image
        .relocation_table
        .relocations
        .insert(FinalImageRelocation {
            section: FinalImageSection::Text,
            offset: 0,
            byte_width: 4,
            symbol_handle: image.symbol_table.entry_symbol,
            addend: 0,
            kind: RelocationKind::Aarch64Branch26,
        });
    let rejection = emit_elf_executable(image).unwrap_err();
    assert!(rejection.message.contains("received AArch64 relocation"));
}

#[test]
fn emits_entry_address_from_final_image_entry_symbol() {
    let mut image = FinalImage::with_capacity(
        target::NativeTarget::linux_arm64(),
        image::FinalImageMemory {
            text: vec![0; 16],
            ..Default::default()
        },
        Handle::invalid(),
        0,
        0,
        0,
    );
    let entry_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "_start".into(),
        section: FinalImageSection::Text,
        offset: 4,
        size: 4,
        ..FinalImageSymbol::default()
    });
    image.symbol_table.entry_symbol = entry_symbol;

    let output = emit_elf_executable(image).expect("ELF image should emit");
    let entry_bytes: [u8; 8] = output.bytes[24..32].try_into().unwrap();

    assert_eq!(u64::from_le_bytes(entry_bytes), 0x401004);
    assert_eq!(output.format.as_ref(), "elf64-aarch64-executable");
    assert_eq!(&output.bytes[18..20], &183u16.to_le_bytes(), "e_machine");
    assert_eq!(output.executable_regions.text_address, 0x401000);
    assert_eq!(output.executable_regions.text_byte_count, 16);
    assert_eq!(output.executable_regions.unclassified_gaps.len(), 1);

    assert!(
        emit_elf_executable(FinalImage::with_capacity(
            target::NativeTarget::macos_arm64(),
            image::FinalImageMemory::default(),
            Handle::invalid(),
            0,
            0,
            0,
        ))
        .is_err()
    );
}

/// Each `PT_LOAD` segment must declare and honour its target's kernel page
/// alignment (`0x1000` on x86-64 and RISC-V, `0x1_0000` on AArch64), and the data
/// segment must not share a target page with the text.
#[test]
fn load_segments_start_on_their_own_target_page_for_every_elf_target() {
    for target in [
        target::NativeTarget::linux_arm64(),
        target::NativeTarget::linux_x64(),
        target::NativeTarget::linux_riscv64(),
    ] {
        let page_size = elf_page_size(target.architecture);
        let mut image = FinalImage::with_capacity(
            target,
            image::FinalImageMemory {
                text: vec![0; 0x1800],
                data: vec![0; 8],
                bss_alignment: 8,
                ..Default::default()
            },
            Handle::invalid(),
            0,
            0,
            0,
        );
        let entry_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "_start".into(),
            section: FinalImageSection::Text,
            offset: 0,
            size: 4,
            ..FinalImageSymbol::default()
        });
        image.symbol_table.entry_symbol = entry_symbol;
        let output = emit_elf_executable(image).expect("ELF image");
        let bytes = &output.bytes;
        let field = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        let (text_header, data_header) = (64, 64 + 56);
        let text_end = field(text_header + 16) + field(text_header + 32);
        let (data_offset, data_address) = (field(data_header + 8), field(data_header + 16));

        let text_offset = field(text_header + 8)
            + (output.final_image_layout.text_address - field(text_header + 16));
        assert_eq!(
            output.final_text_bytes.as_ptr(),
            bytes[text_offset as usize..].as_ptr()
        );
        assert_eq!(
            output.final_data_bytes.as_ptr(),
            bytes[data_offset as usize..].as_ptr()
        );

        for header in [text_header, data_header] {
            assert_eq!(field(header + 48), page_size, "p_align");
            assert_eq!(
                field(header + 8) % page_size,
                field(header + 16) % page_size
            );
        }
        assert_eq!(data_offset % page_size, 0);
        assert!(data_address >= text_end.next_multiple_of(page_size));
    }
}

#[test]
fn minimal_x86_64_elf_without_initialized_data_omits_page_padding_and_uses_4k_align() {
    for target in [
        target::NativeTarget::linux_x64(),
        target::NativeTarget::linux_arm64(),
    ] {
        let page_size = elf_page_size(target.architecture);
        let mut image = FinalImage::with_capacity(
            target,
            image::FinalImageMemory {
                text: vec![0x90; 16],
                data: Vec::new(),
                bss_size: 0,
                bss_alignment: 1,
            },
            Handle::invalid(),
            0,
            0,
            0,
        );
        let entry_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "_start".into(),
            section: FinalImageSection::Text,
            offset: 0,
            size: 4,
            ..FinalImageSymbol::default()
        });
        image.symbol_table.entry_symbol = entry_symbol;

        let output = emit_elf_executable(image).expect("ELF image without .data should emit");
        let bytes = &output.bytes;
        let field = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        let (text_header, data_header) = (64, 64 + 56);

        assert_eq!(bytes.len(), 0x1000 + 16);
        if target.architecture == target::Architecture::X86_64 {
            assert!(
                bytes.len() < 16 * 1024,
                "minimal x86_64 ELF must stay well under 16 KiB (got {} bytes)",
                bytes.len()
            );
        }
        assert!(output.final_data_bytes.is_empty());
        assert_eq!(output.final_text_bytes.as_ptr(), bytes[0x1000..].as_ptr());

        let text_vaddr_end = field(text_header + 16) + field(text_header + 32);
        let data_offset = field(data_header + 8);
        let data_vaddr = field(data_header + 16);
        let data_filesz = field(data_header + 32);
        let data_memsz = field(data_header + 40);

        for header in [text_header, data_header] {
            assert_eq!(field(header + 48), page_size, "p_align");
            assert_eq!(
                field(header + 8) % page_size,
                field(header + 16) % page_size
            );
        }
        assert_eq!(data_offset, 0);
        assert_eq!(data_filesz, 0);
        assert_eq!(data_memsz, 0);
        assert_eq!(data_vaddr, output.final_image_layout.data_address);
        assert_eq!(data_vaddr, text_vaddr_end.next_multiple_of(page_size));
    }
}

#[test]
fn empty_data_with_aligned_bss_preserves_alignment_padding_in_p_memsz() {
    let target = target::NativeTarget::linux_x64();
    let page_size = elf_page_size(target.architecture);
    let bss_alignment = usize::try_from(page_size * 2).expect("alignment fits usize");
    let mut image = FinalImage::with_capacity(
        target,
        image::FinalImageMemory {
            text: vec![0x90; 0x100],
            data: Vec::new(),
            bss_size: 64,
            bss_alignment,
        },
        Handle::invalid(),
        0,
        0,
        0,
    );
    let entry_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "_start".into(),
        section: FinalImageSection::Text,
        offset: 0,
        size: 4,
        ..FinalImageSymbol::default()
    });
    image.symbol_table.entry_symbol = entry_symbol;

    let output = emit_elf_executable(image).expect("ELF image with aligned BSS should emit");
    let bytes = &output.bytes;
    let field = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    let data_header = 64 + 56;
    let expected_data_address = 0x40_0000 + page_size;
    let expected_bss_address = 0x40_0000 + page_size * 2;

    assert_eq!(bytes.len(), 0x1100);
    assert_eq!(field(data_header + 8), 0, "p_offset");
    assert_eq!(field(data_header + 16), expected_data_address, "p_vaddr");
    assert_eq!(field(data_header + 32), 0, "p_filesz");
    assert_eq!(
        field(data_header + 40),
        (expected_bss_address - expected_data_address) + 64,
        "p_memsz must preserve (bss_address - data_address) padding"
    );
    assert_eq!(field(data_header + 48), page_size, "p_align");
    assert_eq!(
        output.final_image_layout.data_address,
        expected_data_address
    );
    assert_eq!(output.final_image_layout.bss_address, expected_bss_address);
}

#[test]
fn static_elf_rejects_non_power_of_two_bss_alignment() {
    for (bss_alignment, should_succeed) in [(0usize, false), (3usize, false), (16usize, true)] {
        let mut image = FinalImage::with_capacity(
            target::NativeTarget::linux_x64(),
            image::FinalImageMemory {
                text: vec![0x90; 16],
                data: Vec::new(),
                bss_size: 32,
                bss_alignment,
            },
            Handle::invalid(),
            1,
            0,
            0,
        );
        let entry_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "_start".into(),
            section: FinalImageSection::Text,
            offset: 0,
            size: 4,
            ..FinalImageSymbol::default()
        });
        image.symbol_table.entry_symbol = entry_symbol;
        let result = emit_elf_executable(image);
        assert_eq!(
            result.is_ok(),
            should_succeed,
            "bss_alignment={bss_alignment}"
        );
    }
}

#[test]
fn aarch64_static_entry_requires_an_aligned_instruction_in_text() {
    use crate::image_elf::test_support::{relocation_image, text_entry};

    for offset in [2, 8, usize::MAX] {
        let mut image = relocation_image(target::NativeTarget::linux_arm64(), 11);
        text_entry(&mut image, offset);
        let error = emit_elf_executable(image).unwrap_err();
        assert!(error.message.contains("AArch64 entry"));
    }
}

#[test]
fn aarch64_verifier_requires_an_aligned_instruction_in_executable_bytes() {
    use crate::image_elf::test_support::{relocation_image, text_entry};
    use image::{ImageVerificationError, verify_elf64_image};

    let mut image = relocation_image(target::NativeTarget::linux_arm64(), 11);
    text_entry(&mut image, 4);
    let output = emit_elf_executable(image).unwrap();
    let mut bytes = output.bytes.to_vec();
    let entry = verify_elf64_image(&bytes).unwrap().entry_point;
    assert_eq!(entry, output.final_image_layout.text_address + 4);
    for invalid in [entry + 2, entry + 4] {
        bytes[24..32].copy_from_slice(&invalid.to_le_bytes());
        assert_eq!(
            verify_elf64_image(&bytes),
            Err(ImageVerificationError::InvalidEntryPoint)
        );
    }
}
