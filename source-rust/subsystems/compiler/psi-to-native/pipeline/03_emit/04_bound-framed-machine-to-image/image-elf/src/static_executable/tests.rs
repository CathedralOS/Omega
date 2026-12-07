use crate::emit_elf_executable;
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

/// A kernel with 16 KiB or 64 KiB pages maps each `PT_LOAD` segment in
/// whole pages, so both segments must declare and honour 64 KiB alignment
/// and the data segment must not share a 64 KiB page with the text.
#[test]
fn load_segments_start_on_their_own_64_kib_page_for_every_elf_target() {
    for target in [
        target::NativeTarget::linux_arm64(),
        target::NativeTarget::linux_x64(),
    ] {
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
            assert_eq!(field(header + 48), 0x1_0000, "p_align");
            assert_eq!(field(header + 8) % 0x1_0000, field(header + 16) % 0x1_0000);
        }
        assert_eq!(data_offset % 0x1_0000, 0);
        assert!(data_address >= text_end.next_multiple_of(0x1_0000));
    }
}
