use crate::image_elf::constants::elf_page_size;
use crate::image_elf::emit_elf_executable;
use arena::Handle;
use image::{FinalImage, FinalImageSection, FinalImageSymbol};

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
    assert_eq!(output.format, "elf64-aarch64-executable");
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
/// alignment (`0x1000` on x86-64, `0x1_0000` on AArch64), and the data
/// segment must not share a target page with the text.
#[test]
fn load_segments_start_on_their_own_target_page_for_every_elf_target() {
    for target in [
        target::NativeTarget::linux_arm64(),
        target::NativeTarget::linux_x64(),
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
    let mut image = FinalImage::with_capacity(
        target,
        image::FinalImageMemory {
            text: vec![0x90; 0x100],
            data: Vec::new(),
            bss_size: 64,
            bss_alignment: 0x4000,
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

    assert_eq!(bytes.len(), 0x1100);
    assert_eq!(field(data_header + 8), 0, "p_offset");
    assert_eq!(field(data_header + 16), 0x40_2000, "p_vaddr");
    assert_eq!(field(data_header + 32), 0, "p_filesz");
    assert_eq!(
        field(data_header + 40),
        0x2000 + 64,
        "p_memsz must preserve (bss_address - data_address) padding"
    );
    assert_eq!(field(data_header + 48), 0x1000, "p_align");
    assert_eq!(output.final_image_layout.data_address, 0x40_2000);
    assert_eq!(output.final_image_layout.bss_address, 0x40_4000);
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
