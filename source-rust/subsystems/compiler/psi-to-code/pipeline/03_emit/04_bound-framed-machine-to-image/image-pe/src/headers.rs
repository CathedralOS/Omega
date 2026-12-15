/*
We serialize the 64-byte DOS stub, the COFF header, the 240-byte PE32+ optional
header (including `NX_COMPAT` and conditional `DYNAMICBASE` DLL
characteristics), and the 40-byte section headers for each emitted section.
*/

use crate::bytes::{write_u16, write_u32, write_u64};
use crate::constants::{
    DOS_HEADER_SIZE, FILE_ALIGNMENT, IMAGE_BASE, OPTIONAL_HEADER_SIZE, SECTION_ALIGNMENT, TEXT_RVA,
};
use crate::imports::PeIsa;

pub(crate) struct PeHeaderInput {
    pub(crate) isa: PeIsa,
    pub(crate) section_count: usize,
    pub(crate) entry_rva: u32,
    pub(crate) size_of_code: usize,
    pub(crate) size_of_initialized_data: usize,
    pub(crate) size_of_image: u32,
    pub(crate) size_of_headers: usize,
    pub(crate) import_directory_rva: u32,
    pub(crate) import_directory_size: usize,
    pub(crate) iat_rva: u32,
    pub(crate) iat_size: usize,
    pub(crate) reloc_directory_rva: u32,
    pub(crate) reloc_directory_size: usize,
    pub(crate) has_reloc: bool,
    pub(crate) subsystem: u16,
    pub(crate) file_characteristics: u16,
    pub(crate) stack_reserve: u64,
    pub(crate) export_directory_rva: u32,
    pub(crate) export_directory_size: usize,
    pub(crate) exception_directory_rva: u32,
    pub(crate) exception_directory_size: usize,
}

const DOS_HEADER: [u8; DOS_HEADER_SIZE] = {
    let mut header = [0u8; DOS_HEADER_SIZE];
    header[0] = b'M';
    header[1] = b'Z';
    let lfanew = (DOS_HEADER_SIZE as u32).to_le_bytes();
    header[0x3c] = lfanew[0];
    header[0x3d] = lfanew[1];
    header[0x3e] = lfanew[2];
    header[0x3f] = lfanew[3];
    header
};

pub(crate) fn write_dos_header(bytes: &mut Vec<u8>) {
    bytes.extend_from_slice(&DOS_HEADER);
}

pub(crate) fn write_pe_headers(bytes: &mut Vec<u8>, input: PeHeaderInput) {
    bytes.extend(b"PE\0\0");
    write_u16(bytes, input.isa.machine());
    write_u16(bytes, input.section_count as u16);
    write_u32(bytes, 0);
    write_u32(bytes, 0);
    write_u32(bytes, 0);
    write_u16(bytes, OPTIONAL_HEADER_SIZE as u16);
    write_u16(bytes, input.file_characteristics);

    write_u16(bytes, 0x20b);
    bytes.push(0);
    bytes.push(0);
    write_u32(bytes, input.size_of_code as u32);
    write_u32(bytes, input.size_of_initialized_data as u32);
    write_u32(bytes, 0);
    write_u32(bytes, input.entry_rva);
    write_u32(bytes, TEXT_RVA);
    write_u64(bytes, IMAGE_BASE);
    write_u32(bytes, SECTION_ALIGNMENT as u32);
    write_u32(bytes, FILE_ALIGNMENT as u32);
    write_u16(bytes, 6);
    write_u16(bytes, 0);
    write_u16(bytes, 0);
    write_u16(bytes, 0);
    write_u16(bytes, 6);
    write_u16(bytes, 0);
    write_u32(bytes, 0);
    write_u32(bytes, input.size_of_image);
    write_u32(bytes, input.size_of_headers as u32);
    write_u32(bytes, 0);
    write_u16(bytes, input.subsystem);
    // NX_COMPAT, plus DYNAMIC_BASE when the image can move. Windows refuses
    // fixed-base ARM64 images, and AArch64 code reaches its data only through
    // page-relative addressing, so an ARM64 image is always relocatable.
    let dynamic_base = input.has_reloc || input.isa == PeIsa::Aarch64;
    let dll_characteristics: u16 = 0x0100 | if dynamic_base { 0x0040 } else { 0 };
    write_u16(bytes, dll_characteristics);
    write_u64(bytes, input.stack_reserve);
    write_u64(bytes, 0x1000);
    write_u64(bytes, 0x100000);
    write_u64(bytes, 0x1000);
    write_u32(bytes, 0);
    write_u32(bytes, 16);

    for directory_index in 0..16 {
        match directory_index {
            0 => {
                write_u32(bytes, input.export_directory_rva);
                write_u32(bytes, input.export_directory_size as u32);
            }
            1 => {
                write_u32(bytes, input.import_directory_rva);
                write_u32(bytes, input.import_directory_size as u32);
            }
            3 => {
                write_u32(bytes, input.exception_directory_rva);
                write_u32(bytes, input.exception_directory_size as u32);
            }
            5 => {
                write_u32(bytes, input.reloc_directory_rva);
                write_u32(bytes, input.reloc_directory_size as u32);
            }
            12 => {
                write_u32(bytes, input.iat_rva);
                write_u32(bytes, input.iat_size as u32);
            }
            _ => {
                write_u32(bytes, 0);
                write_u32(bytes, 0);
            }
        }
    }
}

pub(crate) fn write_section_header(
    bytes: &mut Vec<u8>,
    name: &str,
    virtual_size: usize,
    virtual_address: u32,
    raw_size: usize,
    raw_pointer: usize,
    characteristics: u32,
) {
    let mut name_bytes = [0u8; 8];
    let source_name = name.as_bytes();
    let copy_len = source_name.len().min(name_bytes.len());
    name_bytes[..copy_len].copy_from_slice(&source_name[..copy_len]);
    bytes.extend(name_bytes);
    write_u32(bytes, virtual_size as u32);
    write_u32(bytes, virtual_address);
    write_u32(bytes, raw_size as u32);
    write_u32(bytes, raw_pointer as u32);
    write_u32(bytes, 0);
    write_u32(bytes, 0);
    write_u16(bytes, 0);
    write_u16(bytes, 0);
    write_u32(bytes, characteristics);
}
