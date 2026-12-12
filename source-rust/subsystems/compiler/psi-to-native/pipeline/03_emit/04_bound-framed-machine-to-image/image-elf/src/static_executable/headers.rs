use crate::image_elf::constants::{
    ELF_HEADER_SIZE, IMAGE_BASE, PROGRAM_HEADER_COUNT, PROGRAM_HEADER_SIZE,
};

pub(crate) fn write_elf_header(
    bytes: &mut Vec<u8>,
    machine: u16,
    entry_address: u64,
    text_offset: usize,
    data_offset: usize,
) {
    let mut header = [0u8; ELF_HEADER_SIZE];
    header[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    header[4] = 2;
    header[5] = 1;
    header[6] = 1;
    header[16..18].copy_from_slice(&2u16.to_le_bytes());
    header[18..20].copy_from_slice(&machine.to_le_bytes());
    header[20..24].copy_from_slice(&1u32.to_le_bytes());
    header[24..32].copy_from_slice(&entry_address.to_le_bytes());
    header[32..40].copy_from_slice(&(ELF_HEADER_SIZE as u64).to_le_bytes());
    header[52..54].copy_from_slice(&(ELF_HEADER_SIZE as u16).to_le_bytes());
    header[54..56].copy_from_slice(&(PROGRAM_HEADER_SIZE as u16).to_le_bytes());
    header[56..58].copy_from_slice(&(PROGRAM_HEADER_COUNT as u16).to_le_bytes());
    bytes.extend_from_slice(&header);

    debug_assert_eq!(bytes.len(), ELF_HEADER_SIZE);
    debug_assert!(text_offset >= bytes.len());
    debug_assert!(data_offset == 0 || data_offset > text_offset);
}

pub(crate) fn write_text_program_header(
    bytes: &mut Vec<u8>,
    text_offset: usize,
    text_size: usize,
    page_size: u64,
) {
    write_program_header(
        bytes,
        5,
        0,
        IMAGE_BASE,
        u64::try_from(text_offset + text_size).expect("ELF text segment size overflow"),
        u64::try_from(text_offset + text_size).expect("ELF text memory size overflow"),
        page_size,
    );
}

pub(crate) fn write_data_program_header(
    bytes: &mut Vec<u8>,
    data_offset: usize,
    data_address: u64,
    data_size: usize,
    data_memory_size: u64,
    page_size: u64,
) {
    debug_assert!(data_size > 0 || data_offset == 0);
    debug_assert_eq!(data_offset as u64 % page_size, data_address % page_size);
    write_program_header(
        bytes,
        6,
        u64::try_from(data_offset).expect("ELF data offset overflow"),
        data_address,
        u64::try_from(data_size).expect("ELF data segment size overflow"),
        data_memory_size,
        page_size,
    );
}

fn write_program_header(
    bytes: &mut Vec<u8>,
    flags: u32,
    offset: u64,
    virtual_address: u64,
    file_size: u64,
    memory_size: u64,
    page_size: u64,
) {
    let mut phdr = [0u8; PROGRAM_HEADER_SIZE];
    phdr[0..4].copy_from_slice(&1u32.to_le_bytes());
    phdr[4..8].copy_from_slice(&flags.to_le_bytes());
    phdr[8..16].copy_from_slice(&offset.to_le_bytes());
    phdr[16..24].copy_from_slice(&virtual_address.to_le_bytes());
    phdr[24..32].copy_from_slice(&virtual_address.to_le_bytes());
    phdr[32..40].copy_from_slice(&file_size.to_le_bytes());
    phdr[40..48].copy_from_slice(&memory_size.to_le_bytes());
    phdr[48..56].copy_from_slice(&page_size.to_le_bytes());
    bytes.extend_from_slice(&phdr);
}
