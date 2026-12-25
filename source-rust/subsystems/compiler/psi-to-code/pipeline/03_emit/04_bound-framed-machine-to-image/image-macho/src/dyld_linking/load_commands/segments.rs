// Serializes `LC_SEGMENT_64` and `section_64` records for `__PAGEZERO`,
// `__TEXT`, `__DATA` (`__data` + `__bss`), and `__LINKEDIT`.

use crate::file_layout::bytes::{write_fixed_string_16, write_reserved_u32s, write_u32, write_u64};
use crate::file_layout::constants::{
    MACHO_EXECUTABLE_BASE, MACHO_SECTION_SIZE, MACHO_SEGMENT_COMMAND_SIZE,
};
use crate::file_layout::layout::{alignment_power, checked_align_to_u64};
use diagnostics::Diagnostic;
use image::OutputBuffer;

fn segment_overflow(detail: &str) -> Diagnostic {
    Diagnostic::error(format!("Mach-O segment layout: {detail}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

fn checked_u32(value: usize, label: &str) -> Result<u32, Diagnostic> {
    u32::try_from(value).map_err(|_| segment_overflow(&format!("{label} overflows u32")))
}

fn checked_u64(value: usize, label: &str) -> Result<u64, Diagnostic> {
    u64::try_from(value).map_err(|_| segment_overflow(&format!("{label} overflows u64")))
}

// Unmapped 4 GiB guard segment (`LC_SEGMENT_64` = `0x19`, vmaddr 0, vmsize
// `MACHO_EXECUTABLE_BASE`, prot `---`) so null/low-pointer dereferences fault.
const PAGEZERO_SEGMENT: [u8; MACHO_SEGMENT_COMMAND_SIZE] = {
    let mut seg = [0u8; MACHO_SEGMENT_COMMAND_SIZE];
    seg[0] = 0x19;
    seg[4] = MACHO_SEGMENT_COMMAND_SIZE as u8;
    let name = b"__PAGEZERO";
    let mut index = 0;
    while index < name.len() {
        seg[8 + index] = name[index];
        index += 1;
    }
    let vm_size = MACHO_EXECUTABLE_BASE.to_le_bytes();
    let mut byte_index = 0;
    while byte_index < 8 {
        seg[32 + byte_index] = vm_size[byte_index];
        byte_index += 1;
    }
    seg
};

pub(crate) fn write_macho_pagezero_segment(bytes: &mut OutputBuffer) {
    bytes.write_bytes(&PAGEZERO_SEGMENT);
}

pub(crate) fn write_macho_executable_text_segment(
    bytes: &mut OutputBuffer,
    text_offset: usize,
    text_size: usize,
    text_file_size: usize,
    page_size: u64,
) -> Result<(), Diagnostic> {
    let cmd_size = checked_u32(
        MACHO_SEGMENT_COMMAND_SIZE + MACHO_SECTION_SIZE,
        "text segment command size",
    )?;
    let text_file_size_u64 = checked_u64(text_file_size, "text file size")?;
    let text_vm_size = checked_align_to_u64(text_file_size_u64, page_size)
        .ok_or_else(|| segment_overflow("text vm size overflows"))?;
    let text_offset_u64 = checked_u64(text_offset, "text offset")?;
    let text_vmaddr = MACHO_EXECUTABLE_BASE
        .checked_add(text_offset_u64)
        .ok_or_else(|| segment_overflow("text vm address overflows"))?;
    let text_size_u64 = checked_u64(text_size, "text size")?;
    let text_offset_u32 = checked_u32(text_offset, "text offset")?;

    // `__TEXT` maps from file offset 0 so the Mach-O header and load commands
    // sit inside the first read-execute (`5` = R-X) segment as required by dyld.
    write_u32(bytes, 0x19); // LC_SEGMENT_64
    write_u32(bytes, cmd_size);
    write_fixed_string_16(bytes, "__TEXT");
    write_u64(bytes, MACHO_EXECUTABLE_BASE);
    write_u64(bytes, text_vm_size);
    write_u64(bytes, 0);
    write_u64(bytes, text_file_size_u64);
    write_u32(bytes, 5); // maxprot: VM_PROT_READ | VM_PROT_EXECUTE
    write_u32(bytes, 5); // initprot: VM_PROT_READ | VM_PROT_EXECUTE
    write_u32(bytes, 1);
    write_u32(bytes, 0);

    write_fixed_string_16(bytes, "__text");
    write_fixed_string_16(bytes, "__TEXT");
    write_u64(bytes, text_vmaddr);
    write_u64(bytes, text_size_u64);
    write_u32(bytes, text_offset_u32);
    write_u32(bytes, 2); // 2^2 = 4-byte alignment
    write_reserved_u32s(bytes, 2);
    write_u32(bytes, 0x80000400); // S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS
    write_reserved_u32s(bytes, 3);
    Ok(())
}

pub(crate) fn write_macho_executable_data_segment(
    bytes: &mut OutputBuffer,
    data_offset: usize,
    data_size: usize,
    bss_address: u64,
    bss_size: usize,
    data_vm_size: u64,
    bss_alignment: usize,
) -> Result<(), Diagnostic> {
    let section_count = usize::from(data_size > 0) + usize::from(bss_size > 0);
    let cmd_size = checked_u32(
        MACHO_SEGMENT_COMMAND_SIZE + section_count * MACHO_SECTION_SIZE,
        "data segment command size",
    )?;
    let data_offset_u64 = checked_u64(data_offset, "data file offset")?;
    let data_vmaddr = MACHO_EXECUTABLE_BASE
        .checked_add(data_offset_u64)
        .ok_or_else(|| segment_overflow("data vm address overflows"))?;
    let data_size_u64 = checked_u64(data_size, "data file size")?;
    let section_count_u32 = checked_u32(section_count, "data section count")?;
    let data_offset_u32 = if data_size > 0 {
        Some(checked_u32(data_offset, "data section offset")?)
    } else {
        None
    };
    let bss_size_u64 = if bss_size > 0 {
        Some(checked_u64(bss_size, "bss section size")?)
    } else {
        None
    };

    write_u32(bytes, 0x19);
    write_u32(bytes, cmd_size);
    write_fixed_string_16(bytes, "__DATA");
    write_u64(bytes, data_vmaddr);
    write_u64(bytes, data_vm_size);
    write_u64(bytes, data_offset_u64);
    write_u64(bytes, data_size_u64);
    write_u32(bytes, 3); // maxprot: VM_PROT_READ | VM_PROT_WRITE
    write_u32(bytes, 3); // initprot: VM_PROT_READ | VM_PROT_WRITE
    write_u32(bytes, section_count_u32);
    write_u32(bytes, 0);

    if let Some(data_offset_u32) = data_offset_u32 {
        write_macho_executable_data_section(bytes, data_vmaddr, data_size_u64, data_offset_u32);
    }
    if let Some(bss_size_u64) = bss_size_u64 {
        write_macho_executable_bss_section(bytes, bss_address, bss_size_u64, bss_alignment);
    }
    Ok(())
}

pub(crate) fn write_macho_linkedit_segment(
    bytes: &mut OutputBuffer,
    vmaddr: u64,
    file_offset: usize,
    file_size: usize,
    vm_size: usize,
) -> Result<(), Diagnostic> {
    let vm_size_u64 = checked_u64(vm_size, "LINKEDIT vm size")?;
    let file_offset_u64 = checked_u64(file_offset, "LINKEDIT file offset")?;
    let file_size_u64 = checked_u64(file_size, "LINKEDIT file size")?;
    write_u32(bytes, 0x19);
    write_u32(bytes, MACHO_SEGMENT_COMMAND_SIZE as u32);
    write_fixed_string_16(bytes, "__LINKEDIT");
    write_u64(bytes, vmaddr);
    write_u64(bytes, vm_size_u64);
    write_u64(bytes, file_offset_u64);
    write_u64(bytes, file_size_u64);
    write_u32(bytes, 1); // maxprot: VM_PROT_READ
    write_u32(bytes, 1); // initprot: VM_PROT_READ
    write_reserved_u32s(bytes, 2);
    Ok(())
}

fn write_macho_executable_data_section(
    bytes: &mut OutputBuffer,
    data_vmaddr: u64,
    data_size: u64,
    data_offset: u32,
) {
    write_fixed_string_16(bytes, "__data");
    write_fixed_string_16(bytes, "__DATA");
    write_u64(bytes, data_vmaddr);
    write_u64(bytes, data_size);
    write_u32(bytes, data_offset);
    write_u32(bytes, 3); // 2^3 = 8-byte alignment
    write_reserved_u32s(bytes, 6);
}

fn write_macho_executable_bss_section(
    bytes: &mut OutputBuffer,
    bss_address: u64,
    bss_size: u64,
    bss_alignment: usize,
) {
    write_fixed_string_16(bytes, "__bss");
    write_fixed_string_16(bytes, "__DATA");
    write_u64(bytes, bss_address);
    write_u64(bytes, bss_size);
    write_u32(bytes, 0); // S_ZEROFILL has no file backing.
    write_u32(bytes, alignment_power(bss_alignment));
    write_reserved_u32s(bytes, 2);
    write_u32(bytes, 1); // S_ZEROFILL
    write_reserved_u32s(bytes, 3);
}
