// Serializes `LC_SEGMENT_64` and `section_64` records for `__PAGEZERO`,
// `__TEXT`, `__DATA` (`__data` + `__bss`), and `__LINKEDIT`.

use crate::file_layout::bytes::{write_fixed_string_16, write_reserved_u32s, write_u32, write_u64};
use crate::file_layout::constants::{
    MACHO_EXECUTABLE_BASE, MACHO_SECTION_SIZE, MACHO_SEGMENT_COMMAND_SIZE,
};
use crate::file_layout::layout::{align_to_u64, alignment_power};
use image::OutputBuffer;

macro_rules! u64 {
    ($a:expr => $b:expr) => {
        write_u64($a, $b)
    };
}

// Unmapped 4 GiB guard segment (`LC_SEGMENT_64` = `0x19`, vmaddr 0, vmsize
// `MACHO_EXECUTABLE_BASE`, prot `---`) so null/low-pointer dereferences fault.
const PAGEZERO_SEGMENT: [u8; MACHO_SEGMENT_COMMAND_SIZE] = {
    let mut seg = [0u8; MACHO_SEGMENT_COMMAND_SIZE];
    seg[0] = 0x19;
    seg[4] = MACHO_SEGMENT_COMMAND_SIZE as u8;
    let name = b"__PAGEZERO";
    let mut i = 0;
    while i < name.len() {
        seg[8 + i] = name[i];
        i += 1;
    }
    let vm_size = MACHO_EXECUTABLE_BASE.to_le_bytes();
    let mut j = 0;
    while j < 8 {
        seg[32 + j] = vm_size[j];
        j += 1;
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
) {
    // `__TEXT` maps from file offset 0 so the Mach-O header and load commands
    // sit inside the first read-execute (`5` = R-X) segment as required by dyld.
    write_u32(bytes, 0x19); // LC_SEGMENT_64
    write_u32(
        bytes,
        u32::try_from(MACHO_SEGMENT_COMMAND_SIZE + MACHO_SECTION_SIZE)
            .expect("Mach-O text segment command size overflow"),
    );
    write_fixed_string_16(bytes, "__TEXT");
    write_u64(bytes, MACHO_EXECUTABLE_BASE);
    write_u64(bytes, align_to_u64(text_file_size as u64, page_size));
    write_u64(bytes, 0);
    u64!(bytes => u64::try_from(text_file_size).expect("Mach-O text file size overflow"));
    write_u32(bytes, 5); // maxprot: VM_PROT_READ | VM_PROT_EXECUTE
    write_u32(bytes, 5); // initprot: VM_PROT_READ | VM_PROT_EXECUTE
    write_u32(bytes, 1);
    write_u32(bytes, 0);

    write_fixed_string_16(bytes, "__text");
    write_fixed_string_16(bytes, "__TEXT");
    write_u64(bytes, MACHO_EXECUTABLE_BASE + text_offset as u64);
    u64!(bytes => u64::try_from(text_size).expect("Mach-O text size overflow"));
    write_u32(
        bytes,
        u32::try_from(text_offset).expect("Mach-O text offset overflow"),
    );
    write_u32(bytes, 2); // 2^2 = 4-byte alignment
    write_reserved_u32s(bytes, 2);
    write_u32(bytes, 0x80000400); // S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS
    write_reserved_u32s(bytes, 3);
}

pub(crate) fn write_macho_executable_data_segment(
    bytes: &mut OutputBuffer,
    data_offset: usize,
    data_size: usize,
    bss_address: u64,
    bss_size: usize,
    data_vm_size: u64,
    bss_alignment: usize,
) {
    let section_count = usize::from(data_size > 0) + usize::from(bss_size > 0);
    write_u32(bytes, 0x19);
    write_u32(
        bytes,
        u32::try_from(MACHO_SEGMENT_COMMAND_SIZE + section_count * MACHO_SECTION_SIZE)
            .expect("Mach-O data segment command size overflow"),
    );
    write_fixed_string_16(bytes, "__DATA");
    write_u64(bytes, MACHO_EXECUTABLE_BASE + data_offset as u64);
    write_u64(bytes, data_vm_size);
    u64!(bytes => u64::try_from(data_offset).expect("Mach-O data file offset overflow"));
    u64!(bytes => u64::try_from(data_size).expect("Mach-O data file size overflow"));
    write_u32(bytes, 3); // maxprot: VM_PROT_READ | VM_PROT_WRITE
    write_u32(bytes, 3); // initprot: VM_PROT_READ | VM_PROT_WRITE
    write_u32(
        bytes,
        u32::try_from(section_count).expect("Mach-O data section count overflow"),
    );
    write_u32(bytes, 0);

    if data_size > 0 {
        write_macho_executable_data_section(bytes, data_offset, data_size);
    }
    if bss_size > 0 {
        write_macho_executable_bss_section(bytes, bss_address, bss_size, bss_alignment);
    }
}

pub(crate) fn write_macho_linkedit_segment(
    bytes: &mut OutputBuffer,
    vmaddr: u64,
    file_offset: usize,
    file_size: usize,
    vm_size: usize,
) {
    write_u32(bytes, 0x19);
    write_u32(bytes, MACHO_SEGMENT_COMMAND_SIZE as u32);
    write_fixed_string_16(bytes, "__LINKEDIT");
    write_u64(bytes, vmaddr);
    u64!(bytes => u64::try_from(vm_size).expect("Mach-O LINKEDIT vm size overflow"));
    u64!(bytes => u64::try_from(file_offset).expect("Mach-O LINKEDIT file offset overflow"));
    u64!(bytes => u64::try_from(file_size).expect("Mach-O LINKEDIT file size overflow"));
    write_u32(bytes, 1); // maxprot: VM_PROT_READ
    write_u32(bytes, 1); // initprot: VM_PROT_READ
    write_reserved_u32s(bytes, 2);
}

fn write_macho_executable_data_section(
    bytes: &mut OutputBuffer,
    data_offset: usize,
    data_size: usize,
) {
    write_fixed_string_16(bytes, "__data");
    write_fixed_string_16(bytes, "__DATA");
    write_u64(bytes, MACHO_EXECUTABLE_BASE + data_offset as u64);
    u64!(bytes => u64::try_from(data_size).expect("Mach-O data section size overflow"));
    write_u32(
        bytes,
        u32::try_from(data_offset).expect("Mach-O data section offset overflow"),
    );
    write_u32(bytes, 3); // 2^3 = 8-byte alignment
    write_reserved_u32s(bytes, 6);
}

fn write_macho_executable_bss_section(
    bytes: &mut OutputBuffer,
    bss_address: u64,
    bss_size: usize,
    bss_alignment: usize,
) {
    write_fixed_string_16(bytes, "__bss");
    write_fixed_string_16(bytes, "__DATA");
    write_u64(bytes, bss_address);
    u64!(bytes => u64::try_from(bss_size).expect("Mach-O bss section size overflow"));
    write_u32(bytes, 0); // S_ZEROFILL has no file backing.
    write_u32(bytes, alignment_power(bss_alignment));
    write_reserved_u32s(bytes, 2);
    write_u32(bytes, 1); // S_ZEROFILL
    write_reserved_u32s(bytes, 3);
}
