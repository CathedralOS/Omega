// ELF64 file header and `PT_LOAD` program header writers for static executables.

use crate::image_elf::constants::{
    ELF_HEADER_SIZE, IMAGE_BASE, PROGRAM_HEADER_COUNT, PROGRAM_HEADER_SIZE,
};
use image::OutputBuffer;

pub(crate) fn write_elf_header(
    output: &mut OutputBuffer,
    machine: u16,
    entry_address: u64,
    text_offset: usize,
    data_offset: usize,
) {
    output.write_bytes(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    output.write_zeros(9);
    output.write_u16_le(2);
    output.write_u16_le(machine);
    output.write_u32_le(1);
    output.write_u64_le(entry_address);
    output.write_u64_le(ELF_HEADER_SIZE as u64);
    output.write_u64_le(0); // e_shoff
    output.write_u32_le(match machine {
        super::EM_RISCV => super::EF_RISCV_FLOAT_ABI_DOUBLE,
        _ => 0,
    });
    output.write_u16_le(ELF_HEADER_SIZE as u16);
    output.write_u16_le(PROGRAM_HEADER_SIZE as u16);
    output.write_u16_le(PROGRAM_HEADER_COUNT as u16);
    output.write_zeros(6); // e_shentsize, e_shnum, e_shstrndx

    debug_assert_eq!(output.len(), ELF_HEADER_SIZE);
    debug_assert!(text_offset >= output.len());
    debug_assert!(data_offset == 0 || data_offset > text_offset);
}

pub(crate) fn write_text_program_header(
    output: &mut OutputBuffer,
    text_offset: usize,
    text_size: usize,
    page_size: u64,
) {
    write_program_header(
        output,
        5, // PF_R | PF_X
        0,
        IMAGE_BASE,
        u64::try_from(text_offset + text_size).expect("ELF text segment size overflow"),
        u64::try_from(text_offset + text_size).expect("ELF text memory size overflow"),
        page_size,
    );
}

pub(crate) fn write_data_program_header(
    output: &mut OutputBuffer,
    data_offset: usize,
    data_address: u64,
    data_size: usize,
    data_memory_size: u64,
    page_size: u64,
) {
    debug_assert!(data_size > 0 || data_offset == 0);
    debug_assert_eq!(data_offset as u64 % page_size, data_address % page_size);
    write_program_header(
        output,
        6, // PF_R | PF_W
        u64::try_from(data_offset).expect("ELF data offset overflow"),
        data_address,
        u64::try_from(data_size).expect("ELF data segment size overflow"),
        data_memory_size,
        page_size,
    );
}

fn write_program_header(
    output: &mut OutputBuffer,
    flags: u32,
    offset: u64,
    virtual_address: u64,
    file_size: u64,
    memory_size: u64,
    page_size: u64,
) {
    output.write_u32_le(1);
    output.write_u32_le(flags);
    output.write_u64_le(offset);
    output.write_u64_le(virtual_address);
    output.write_u64_le(virtual_address);
    output.write_u64_le(file_size);
    output.write_u64_le(memory_size);
    output.write_u64_le(page_size);
}
