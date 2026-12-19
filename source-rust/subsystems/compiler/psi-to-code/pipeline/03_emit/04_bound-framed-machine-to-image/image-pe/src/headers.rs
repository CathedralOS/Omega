// Serializes the DOS stub, COFF header, 240-byte PE32+ optional header, and 40-byte section headers.

use crate::constants::{
    DOS_HEADER_SIZE, FILE_ALIGNMENT, IMAGE_BASE, OPTIONAL_HEADER_SIZE, SECTION_ALIGNMENT, TEXT_RVA,
};
use crate::imports::PeIsa;
use diagnostics::Diagnostic;
use image::OutputBuffer;

pub(crate) struct PeHeaderInput {
    pub(crate) isa: PeIsa,
    pub(crate) section_count: usize,
    pub(crate) entry_rva: u32, // 0 for DLLs without a DllMain entry point.
    pub(crate) size_of_code: usize, // File-aligned byte size of `.text`.
    pub(crate) size_of_initialized_data: usize, // File-aligned sum of `.rdata` and `.data`.
    pub(crate) size_of_image: u32, // Section-aligned virtual span of the whole image.
    pub(crate) size_of_headers: usize, // File-aligned span from DOS header through section headers.
    pub(crate) import_directory_rva: u32, // 0 when the image has no imports.
    pub(crate) import_directory_size: usize,
    pub(crate) iat_rva: u32, // 0 when the image has no imports.
    pub(crate) iat_size: usize,
    pub(crate) reloc_directory_rva: u32, // 0 when `.reloc` is omitted.
    pub(crate) reloc_directory_size: usize,
    pub(crate) has_reloc: bool,
    pub(crate) subsystem: u16, // Windows subsystem word (e.g. 3=console, 2=GUI, 10=EFI app).
    pub(crate) file_characteristics: u16,
    pub(crate) stack_reserve: u64, // Initial thread stack reserve in bytes.
    pub(crate) export_directory_rva: u32, // 0 for executables.
    pub(crate) export_directory_size: usize,
    pub(crate) exception_directory_rva: u32, // 0 when all functions are frameless.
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

fn checked_header_u16(value: usize, field: &str) -> Result<u16, Diagnostic> {
    u16::try_from(value).map_err(|_| {
        Diagnostic::error(format!(
            "PE header field `{field}` ({value}) exceeds 16 bits"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
    })
}

fn checked_header_u32(value: usize, field: &str) -> Result<u32, Diagnostic> {
    u32::try_from(value).map_err(|_| {
        Diagnostic::error(format!(
            "PE header field `{field}` ({value}) exceeds 32 bits"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
    })
}

pub(crate) fn write_dos_header(output: &mut OutputBuffer) {
    output.write_bytes(&DOS_HEADER);
}

pub(crate) fn write_pe_headers(
    output: &mut OutputBuffer,
    input: PeHeaderInput,
) -> Result<(), Diagnostic> {
    let section_count = checked_header_u16(input.section_count, "NumberOfSections")?;
    let optional_header_size = checked_header_u16(OPTIONAL_HEADER_SIZE, "SizeOfOptionalHeader")?;
    let size_of_code = checked_header_u32(input.size_of_code, "SizeOfCode")?;
    let size_of_initialized_data =
        checked_header_u32(input.size_of_initialized_data, "SizeOfInitializedData")?;
    let size_of_headers = checked_header_u32(input.size_of_headers, "SizeOfHeaders")?;
    let export_directory_size =
        checked_header_u32(input.export_directory_size, "ExportDirectory.Size")?;
    let import_directory_size =
        checked_header_u32(input.import_directory_size, "ImportDirectory.Size")?;
    let exception_directory_size =
        checked_header_u32(input.exception_directory_size, "ExceptionDirectory.Size")?;
    let reloc_directory_size =
        checked_header_u32(input.reloc_directory_size, "BaseRelocDirectory.Size")?;
    let iat_size = checked_header_u32(input.iat_size, "IATDirectory.Size")?;

    output.write_bytes(b"PE\0\0");
    output.write_u16_le(input.isa.machine());
    output.write_u16_le(section_count);
    output.write_u32_le(0);
    output.write_u32_le(0);
    output.write_u32_le(0);
    output.write_u16_le(optional_header_size);
    output.write_u16_le(input.file_characteristics);

    output.write_u16_le(0x20b);
    output.write_u8(0);
    output.write_u8(0);
    output.write_u32_le(size_of_code);
    output.write_u32_le(size_of_initialized_data);
    output.write_u32_le(0);
    output.write_u32_le(input.entry_rva);
    output.write_u32_le(TEXT_RVA);
    output.write_u64_le(IMAGE_BASE);
    output.write_u32_le(SECTION_ALIGNMENT as u32);
    output.write_u32_le(FILE_ALIGNMENT as u32);
    output.write_u16_le(6);
    output.write_u16_le(0);
    output.write_u16_le(0);
    output.write_u16_le(0);
    output.write_u16_le(6);
    output.write_u16_le(0);
    output.write_u32_le(0);
    output.write_u32_le(input.size_of_image);
    output.write_u32_le(size_of_headers);
    output.write_u32_le(0);
    output.write_u16_le(input.subsystem);
    // NX_COMPAT, plus DYNAMIC_BASE when the image can move. Windows refuses
    // fixed-base ARM64 images, and AArch64 code reaches its data only through
    // page-relative addressing, so an ARM64 image is always relocatable.
    let dynamic_base = input.has_reloc || input.isa == PeIsa::Aarch64;
    let dll_characteristics: u16 = 0x0100 | if dynamic_base { 0x0040 } else { 0 };
    output.write_u16_le(dll_characteristics);
    output.write_u64_le(input.stack_reserve);
    output.write_u64_le(0x1000);
    output.write_u64_le(0x100000);
    output.write_u64_le(0x1000);
    output.write_u32_le(0);
    output.write_u32_le(16);

    // PE32+ standard data directory slots: 0=Export, 1=Import, 3=Exception,
    // 5=BaseReloc, 12=IAT; all remaining slots stay zeroed.
    for directory_index in 0..16 {
        match directory_index {
            0 => {
                output.write_u32_le(input.export_directory_rva);
                output.write_u32_le(export_directory_size);
            }
            1 => {
                output.write_u32_le(input.import_directory_rva);
                output.write_u32_le(import_directory_size);
            }
            3 => {
                output.write_u32_le(input.exception_directory_rva);
                output.write_u32_le(exception_directory_size);
            }
            5 => {
                output.write_u32_le(input.reloc_directory_rva);
                output.write_u32_le(reloc_directory_size);
            }
            12 => {
                output.write_u32_le(input.iat_rva);
                output.write_u32_le(iat_size);
            }
            _ => {
                output.write_u32_le(0);
                output.write_u32_le(0);
            }
        }
    }
    Ok(())
}

pub(crate) fn write_section_header(
    output: &mut OutputBuffer,
    name: &str,
    virtual_size: usize,
    virtual_address: u32,
    raw_size: usize,
    raw_pointer: usize,
    characteristics: u32,
) -> Result<(), Diagnostic> {
    let virtual_size = checked_header_u32(virtual_size, "VirtualSize")?;
    let raw_size = checked_header_u32(raw_size, "SizeOfRawData")?;
    let raw_pointer = checked_header_u32(raw_pointer, "PointerToRawData")?;
    output.write_fixed_string_8(name);
    output.write_u32_le(virtual_size);
    output.write_u32_le(virtual_address);
    output.write_u32_le(raw_size);
    output.write_u32_le(raw_pointer);
    output.write_u32_le(0);
    output.write_u32_le(0);
    output.write_u16_le(0);
    output.write_u16_le(0);
    output.write_u32_le(characteristics);
    Ok(())
}
