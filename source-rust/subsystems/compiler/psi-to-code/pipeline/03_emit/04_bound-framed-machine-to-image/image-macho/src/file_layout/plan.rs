// Computes file offsets, virtual addresses, load-command counts, and
// `__LINKEDIT` sub-region bounds for a Mach-O executable or dylib.

use crate::code_signature::code_signature_size;
use crate::dyld_linking::load_commands::MachoDylib;
use crate::file_layout::constants::{
    MACHO_CODE_SIGNATURE_COMMAND_SIZE, MACHO_DYLD_INFO_COMMAND_SIZE, MACHO_DYSYMTAB_COMMAND_SIZE,
    MACHO_EXECUTABLE_BASE, MACHO_EXECUTABLE_BUILD_VERSION_COMMAND_SIZE, MACHO_HEADER_SIZE,
    MACHO_LOAD_DYLINKER_COMMAND_SIZE, MACHO_MAIN_COMMAND_SIZE, MACHO_SECTION_SIZE,
    MACHO_SEGMENT_COMMAND_SIZE, MACHO_SYMTAB_COMMAND_SIZE, MACHO_UUID_COMMAND_SIZE,
};
use crate::file_layout::layout::{checked_align_to, checked_align_to_u64};
use crate::isa::MachoIsa;
use diagnostics::Diagnostic;
use image::{FinalImage, FinalImageLayout};

fn layout_error(detail: &str) -> Diagnostic {
    Diagnostic::error(format!("Mach-O container layout: {detail}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

fn checked_add_usize(
    left_operand: usize,
    right_operand: usize,
    label: &str,
) -> Result<usize, Diagnostic> {
    left_operand
        .checked_add(right_operand)
        .ok_or_else(|| layout_error(&format!("{label} overflows usize")))
}

fn checked_add_u64(left_operand: u64, right_operand: u64, label: &str) -> Result<u64, Diagnostic> {
    left_operand
        .checked_add(right_operand)
        .ok_or_else(|| layout_error(&format!("{label} overflows u64")))
}

fn checked_u32(value: usize, label: &str) -> Result<u32, Diagnostic> {
    u32::try_from(value).map_err(|_| layout_error(&format!("{label} overflows u32")))
}

fn checked_u64(value: usize, label: &str) -> Result<u64, Diagnostic> {
    u64::try_from(value).map_err(|_| layout_error(&format!("{label} overflows u64")))
}

pub(crate) struct MachOImagePlan {
    pub(crate) has_dyld_info: bool, // True iff rebase or bind stream is non-empty.
    pub(crate) has_data_segment: bool, // True iff `.data` or `.bss` is non-empty.
    pub(crate) data_segment_index: Option<u8>, // :MachoSegmentIndex
    pub(crate) command_count: usize,
    pub(crate) sizeofcmds: usize,
    pub(crate) text_offset: usize, // 64-byte aligned right after `mach_header_64` + load commands.
    pub(crate) data_offset: usize, // Page-aligned start of `__DATA` (also `__TEXT` file size).
    pub(crate) text_address: u64,
    pub(crate) data_address: u64,
    pub(crate) bss_address: u64, // Aligned to `image.memory.bss_alignment` after initialized `.data`.
    pub(crate) text_file_size: usize,
    pub(crate) data_vm_size: u64, // Page-aligned `.data` + `.bss` virtual span.
    pub(crate) rebase_offset: usize, // Page-aligned start of `__LINKEDIT` and rebase opcodes.
    pub(crate) bind_offset: usize, // 8-byte aligned after rebase stream.
    pub(crate) export_offset: usize, // 8-byte aligned after bind stream.
    pub(crate) symtab_offset: usize, // 8-byte aligned after export trie.
    pub(crate) strtab_offset: usize, // 8-byte aligned after symbol table.
    pub(crate) code_signature_offset: usize, // 16-byte-aligned start of `CodeDirectory` superblob (ld64/cctools require <= 16B gap after strtab/exports).
    pub(crate) code_signature_size: usize,
    pub(crate) linkedit_vmaddr: u64,
    pub(crate) linkedit_offset: usize,
    pub(crate) linkedit_filesize: usize,
    pub(crate) linkedit_vmsize: usize, // Page-aligned `__LINKEDIT` virtual span.
}

impl MachOImagePlan {
    pub(crate) fn final_image_layout(&self) -> FinalImageLayout {
        FinalImageLayout {
            text_address: self.text_address,
            data_address: self.data_address,
            bss_address: self.bss_address,
        }
    }
}

// :MachoSegmentIndex
// Dyld rebase/bind opcodes address segments by 0-based `LC_SEGMENT_64` order.
// Executables emit `__PAGEZERO` (0), `__TEXT` (1), `__DATA` (2); dylibs omit
// `__PAGEZERO`, so `__TEXT` is 0 and `__DATA` is 1.
pub(crate) fn macho_data_segment_index(image: &FinalImage, dylib: bool) -> Option<u8> {
    if image.memory.data.is_empty() && image.memory.bss_size == 0 {
        return None;
    }
    let pagezero_segments = u8::from(!dylib);
    Some(pagezero_segments + 1) // TEXT precedes DATA.
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct MachoLinkeditSizes {
    pub import_count: usize,
    pub rebase_size: usize,
    pub bind_size: usize,
    pub export_size: usize,
    pub symtab_size: usize,
    pub strtab_size: usize,
}

pub(crate) fn plan_macho_container(
    image: &FinalImage,
    linkedit: MachoLinkeditSizes,
    dylibs: &[MachoDylib],
    code_signature_identifier: &str,
    isa: MachoIsa,
    identity: Option<&MachoDylib>,
) -> Result<MachOImagePlan, Diagnostic> {
    if !image.memory.bss_alignment.is_power_of_two() {
        return Err(layout_error("BSS alignment must be a nonzero power of two"));
    }
    let page_size =
        usize::try_from(isa.page_size()).map_err(|_| layout_error("page size overflows usize"))?;
    let has_imports = linkedit.import_count > 0;
    let has_dyld_info = linkedit.rebase_size > 0 || has_imports;
    let data_section_count =
        usize::from(!image.memory.data.is_empty()) + usize::from(image.memory.bss_size > 0);
    let has_data_segment = data_section_count > 0;
    let mut dylib_commands_size = 0usize;
    for dylib in dylibs {
        dylib_commands_size = checked_add_usize(
            dylib_commands_size,
            dylib.command_size()?,
            "dylib load commands size",
        )?;
    }
    let (root_commands, root_size) = if let Some(identity) = identity {
        (
            2usize,
            checked_add_usize(identity.command_size()?, 16, "dylib identity commands size")?,
        ) // LC_ID_DYLIB and LC_DYLD_EXPORTS_TRIE.
    } else {
        (
            3usize,
            MACHO_SEGMENT_COMMAND_SIZE + MACHO_LOAD_DYLINKER_COMMAND_SIZE + MACHO_MAIN_COMMAND_SIZE,
        )
    };
    // Fixed base of 7 always-emitted commands: `__TEXT`, `LC_UUID`,
    // `LC_BUILD_VERSION`, `LC_SYMTAB`, `LC_DYSYMTAB`, `__LINKEDIT`, and
    // `LC_CODE_SIGNATURE`.
    let command_count = checked_add_usize(7 + root_commands, dylibs.len(), "load command count")?;
    let command_count = checked_add_usize(
        command_count,
        usize::from(has_data_segment) + usize::from(has_dyld_info),
        "load command count",
    )?;
    let data_segment_cmd_size = usize::from(has_data_segment)
        * (MACHO_SEGMENT_COMMAND_SIZE + data_section_count * MACHO_SECTION_SIZE);
    let fixed_cmds_size = (MACHO_SEGMENT_COMMAND_SIZE + MACHO_SECTION_SIZE)
        + data_segment_cmd_size
        + MACHO_UUID_COMMAND_SIZE
        + MACHO_EXECUTABLE_BUILD_VERSION_COMMAND_SIZE
        + usize::from(has_dyld_info) * MACHO_DYLD_INFO_COMMAND_SIZE
        + MACHO_SYMTAB_COMMAND_SIZE
        + MACHO_DYSYMTAB_COMMAND_SIZE
        + MACHO_SEGMENT_COMMAND_SIZE
        + MACHO_CODE_SIGNATURE_COMMAND_SIZE;
    let sizeofcmds = checked_add_usize(root_size, dylib_commands_size, "load command table size")?;
    let sizeofcmds = checked_add_usize(sizeofcmds, fixed_cmds_size, "load command table size")?;

    let header_and_cmds =
        checked_add_usize(MACHO_HEADER_SIZE, sizeofcmds, "header + load commands")?;
    let text_offset = checked_align_to(header_and_cmds, 64)
        .ok_or_else(|| layout_error("text offset alignment overflows"))?;
    let text_end = checked_add_usize(text_offset, image.memory.text.len(), "text end offset")?;
    let data_offset = checked_align_to(text_end, page_size)
        .ok_or_else(|| layout_error("data offset alignment overflows"))?;
    let text_address = checked_add_u64(
        MACHO_EXECUTABLE_BASE,
        checked_u64(text_offset, "text offset")?,
        "text virtual address",
    )?;
    let data_address = checked_add_u64(
        MACHO_EXECUTABLE_BASE,
        checked_u64(data_offset, "data offset")?,
        "data virtual address",
    )?;
    let data_end_address = checked_add_u64(
        data_address,
        checked_u64(image.memory.data.len(), "data size")?,
        "data end virtual address",
    )?;
    let bss_alignment_u64 = checked_u64(image.memory.bss_alignment, "BSS alignment")?;
    let bss_address = checked_align_to_u64(data_end_address, bss_alignment_u64)
        .ok_or_else(|| layout_error("BSS virtual address alignment overflows"))?;
    let text_file_size = data_offset;
    let data_memory_size = if has_data_segment {
        let bss_delta = bss_address
            .checked_sub(data_address)
            .ok_or_else(|| layout_error("BSS address precedes data address"))?;
        checked_add_u64(
            bss_delta,
            checked_u64(image.memory.bss_size, "BSS size")?,
            "data memory size",
        )?
    } else {
        0
    };
    let data_vm_size = checked_align_to_u64(data_memory_size, isa.page_size())
        .ok_or_else(|| layout_error("data virtual size alignment overflows"))?;
    let unsigned_file_end = if has_data_segment {
        checked_add_usize(data_offset, image.memory.data.len(), "data end offset")?
    } else {
        text_end
    };
    let rebase_offset = checked_align_to(unsigned_file_end, page_size)
        .ok_or_else(|| layout_error("rebase offset alignment overflows"))?;
    let rebase_end = checked_add_usize(rebase_offset, linkedit.rebase_size, "rebase end offset")?;
    let bind_offset = checked_align_to(rebase_end, 8)
        .ok_or_else(|| layout_error("bind offset alignment overflows"))?;
    let bind_end = checked_add_usize(bind_offset, linkedit.bind_size, "bind end offset")?;
    let export_offset = checked_align_to(bind_end, 8)
        .ok_or_else(|| layout_error("export trie offset alignment overflows"))?;
    let export_end = checked_add_usize(
        export_offset,
        linkedit.export_size,
        "export trie end offset",
    )?;
    let symtab_offset = checked_align_to(export_end, 8)
        .ok_or_else(|| layout_error("symtab offset alignment overflows"))?;
    let symtab_end = checked_add_usize(symtab_offset, linkedit.symtab_size, "symtab end offset")?;
    let strtab_offset = checked_align_to(symtab_end, 8)
        .ok_or_else(|| layout_error("strtab offset alignment overflows"))?;
    let strtab_end = checked_add_usize(strtab_offset, linkedit.strtab_size, "strtab end offset")?;
    // Apple's `ld64`, `bitcode_strip`, and `codesign_allocate` require `LC_CODE_SIGNATURE`
    // to follow the preceding `__LINKEDIT` payload at 16-byte alignment (no multi-KiB gap).
    let code_signature_offset = checked_align_to(strtab_end, 16)
        .ok_or_else(|| layout_error("code signature offset alignment overflows"))?;
    let code_signature_size =
        code_signature_size(code_signature_offset, code_signature_identifier, isa)?;
    let linkedit_offset = rebase_offset;
    let linkedit_vmaddr = if has_data_segment {
        checked_add_u64(data_address, data_vm_size, "LINKEDIT virtual address")?
    } else {
        checked_add_u64(
            MACHO_EXECUTABLE_BASE,
            checked_u64(linkedit_offset, "LINKEDIT file offset")?,
            "LINKEDIT virtual address",
        )?
    };
    let file_end = checked_add_usize(
        code_signature_offset,
        code_signature_size,
        "Mach-O file size",
    )?;
    let linkedit_filesize = file_end
        .checked_sub(linkedit_offset)
        .ok_or_else(|| layout_error("LINKEDIT file size underflows"))?;
    let linkedit_vmsize = checked_align_to(linkedit_filesize, page_size)
        .ok_or_else(|| layout_error("LINKEDIT virtual size alignment overflows"))?;
    let _ = checked_add_u64(
        linkedit_vmaddr,
        checked_u64(linkedit_vmsize, "LINKEDIT virtual size")?,
        "LINKEDIT virtual end",
    )?;

    // Validate every 32-bit Mach-O header, section, and load-command field up front.
    checked_u32(command_count, "load command count")?;
    checked_u32(sizeofcmds, "load command table size")?;
    checked_u32(text_offset, "text offset")?;
    checked_u32(data_offset, "data offset")?;
    checked_u32(rebase_offset, "rebase offset")?;
    checked_u32(linkedit.rebase_size, "rebase size")?;
    checked_u32(bind_offset, "bind offset")?;
    checked_u32(linkedit.bind_size, "bind size")?;
    checked_u32(export_offset, "export trie offset")?;
    checked_u32(linkedit.export_size, "export trie size")?;
    checked_u32(symtab_offset, "symtab offset")?;
    checked_u32(linkedit.symtab_size, "symtab size")?;
    checked_u32(strtab_offset, "strtab offset")?;
    checked_u32(linkedit.strtab_size, "strtab size")?;
    checked_u32(code_signature_offset, "code signature offset")?;
    checked_u32(code_signature_size, "code signature size")?;

    Ok(MachOImagePlan {
        has_dyld_info,
        has_data_segment,
        data_segment_index: macho_data_segment_index(image, identity.is_some()),
        command_count,
        sizeofcmds,
        text_offset,
        data_offset,
        text_address,
        data_address,
        bss_address,
        text_file_size,
        data_vm_size,
        rebase_offset,
        bind_offset,
        export_offset,
        symtab_offset,
        strtab_offset,
        code_signature_offset,
        code_signature_size,
        linkedit_vmaddr,
        linkedit_offset,
        linkedit_filesize,
        linkedit_vmsize,
    })
}

#[cfg(test)]
mod tests;
