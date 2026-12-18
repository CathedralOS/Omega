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
use crate::file_layout::layout::{align_to, align_to_u64};
use crate::isa::MachoIsa;
use image::{FinalImage, FinalImageLayout};

pub(crate) struct MachOImagePlan {
    pub(crate) has_dyld_info: bool, // True iff rebase or bind stream is non-empty.
    pub(crate) has_data_segment: bool, // True iff `.data` or `.bss` is non-empty.
    pub(crate) data_segment_index: Option<u8>, // :MachoSegmentIndex
    pub(crate) command_count: usize,
    pub(crate) sizeofcmds: usize,
    pub(crate) text_offset: usize, // 16-byte aligned right after `mach_header_64` + load commands.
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
    pub(crate) code_signature_offset: usize, // Page-aligned start of `CodeDirectory` superblob.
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

pub(crate) fn plan_macho_container(
    image: &FinalImage,
    import_count: usize,
    rebase_size: usize,
    bind_size: usize,
    dylibs: &[MachoDylib],
    code_signature_identifier: &str,
    isa: MachoIsa,
    identity: Option<&MachoDylib>,
    export_size: usize,
    symtab_size: usize,
    strtab_size: usize,
) -> MachOImagePlan {
    let page_size = usize::try_from(isa.page_size()).expect("Mach-O page size");
    let has_imports = import_count > 0;
    let has_dyld_info = rebase_size > 0 || has_imports;
    let data_section_count =
        usize::from(!image.memory.data.is_empty()) + usize::from(image.memory.bss_size > 0);
    let has_data_segment = data_section_count > 0;
    let dylib_commands_size: usize = dylibs.iter().map(MachoDylib::command_size).sum();
    let (root_commands, root_size) = if let Some(identity) = identity {
        (2, identity.command_size() + 16) // LC_ID_DYLIB and LC_DYLD_EXPORTS_TRIE.
    } else {
        (
            3,
            MACHO_SEGMENT_COMMAND_SIZE + MACHO_LOAD_DYLINKER_COMMAND_SIZE + MACHO_MAIN_COMMAND_SIZE,
        )
    };
    // Fixed base of 7 always-emitted commands: `__TEXT`, `LC_UUID`,
    // `LC_BUILD_VERSION`, `LC_SYMTAB`, `LC_DYSYMTAB`, `__LINKEDIT`, and
    // `LC_CODE_SIGNATURE`.
    let command_count = 7
        + root_commands
        + dylibs.len()
        + usize::from(has_data_segment)
        + usize::from(has_dyld_info);
    let sizeofcmds = root_size
        + (MACHO_SEGMENT_COMMAND_SIZE + MACHO_SECTION_SIZE)
        + usize::from(has_data_segment)
            * (MACHO_SEGMENT_COMMAND_SIZE + data_section_count * MACHO_SECTION_SIZE)
        + MACHO_UUID_COMMAND_SIZE
        + MACHO_EXECUTABLE_BUILD_VERSION_COMMAND_SIZE
        + dylib_commands_size
        + usize::from(has_dyld_info) * MACHO_DYLD_INFO_COMMAND_SIZE
        + MACHO_SYMTAB_COMMAND_SIZE
        + MACHO_DYSYMTAB_COMMAND_SIZE
        + MACHO_SEGMENT_COMMAND_SIZE
        + MACHO_CODE_SIGNATURE_COMMAND_SIZE;
    let text_offset = align_to(MACHO_HEADER_SIZE + sizeofcmds, 16);
    let data_offset = align_to(text_offset + image.memory.text.len(), page_size);
    let text_address = MACHO_EXECUTABLE_BASE + text_offset as u64;
    let data_address = MACHO_EXECUTABLE_BASE + data_offset as u64;
    let bss_address = align_to_u64(
        data_address + image.memory.data.len() as u64,
        image.memory.bss_alignment as u64,
    );
    let text_file_size = data_offset;
    let data_memory_size = if has_data_segment {
        (bss_address - data_address)
            .checked_add(image.memory.bss_size as u64)
            .expect("Mach-O data memory size overflow")
    } else {
        0
    };
    let data_vm_size = align_to_u64(data_memory_size, isa.page_size());
    let unsigned_file_end = if has_data_segment {
        data_offset + image.memory.data.len()
    } else {
        text_offset + image.memory.text.len()
    };
    let rebase_offset = align_to(unsigned_file_end, page_size);
    let bind_offset = align_to(rebase_offset + rebase_size, 8);
    let export_offset = align_to(bind_offset + bind_size, 8);
    let symtab_offset = align_to(export_offset + export_size, 8);
    let strtab_offset = align_to(symtab_offset + symtab_size, 8);
    let code_signature_offset = align_to(strtab_offset + strtab_size, page_size);
    let code_signature_size =
        code_signature_size(code_signature_offset, code_signature_identifier, isa);
    let linkedit_vmaddr = if has_data_segment {
        data_address
            .checked_add(data_vm_size)
            .expect("Mach-O LINKEDIT vm address overflow")
    } else {
        MACHO_EXECUTABLE_BASE
            .checked_add(bind_offset as u64)
            .expect("Mach-O LINKEDIT vm address overflow")
    };
    let linkedit_offset = rebase_offset;
    let linkedit_filesize = code_signature_offset + code_signature_size - linkedit_offset;
    let linkedit_vmsize = align_to(linkedit_filesize, page_size);

    MachOImagePlan {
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
    }
}

#[cfg(test)]
mod tests;
