// Serializes `__LINKEDIT`-referencing load commands: `LC_CODE_SIGNATURE`,
// `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_DYLD_INFO_ONLY`, and `LC_DYLD_EXPORTS_TRIE`.

use crate::file_layout::constants::{
    MACHO_CODE_SIGNATURE_COMMAND_SIZE, MACHO_DYLD_INFO_COMMAND_SIZE, MACHO_DYSYMTAB_COMMAND_SIZE,
    MACHO_SYMTAB_COMMAND_SIZE,
};
use image::OutputBuffer;

pub(crate) fn write_macho_code_signature_command(
    output: &mut OutputBuffer,
    code_signature_offset: usize,
    code_signature_size: usize,
) {
    output.write_u32_le(0x1d); // LC_CODE_SIGNATURE
    output.write_u32_le(MACHO_CODE_SIGNATURE_COMMAND_SIZE as u32);
    output.write_u32_le(
        u32::try_from(code_signature_offset).expect("Mach-O code signature offset overflow"),
    );
    output.write_u32_le(
        u32::try_from(code_signature_size).expect("Mach-O code signature size overflow"),
    );
}

pub(crate) fn write_macho_symtab_command(
    output: &mut OutputBuffer,
    symoff: usize,
    nsyms: usize,
    stroff: usize,
    strsize: usize,
) {
    output.write_u32_le(0x2); // LC_SYMTAB
    output.write_u32_le(MACHO_SYMTAB_COMMAND_SIZE as u32);
    if nsyms != 0 {
        output.write_u32_le(u32::try_from(symoff).expect("Mach-O symoff overflow"));
        output.write_u32_le(u32::try_from(nsyms).expect("Mach-O nsyms overflow"));
        output.write_u32_le(u32::try_from(stroff).expect("Mach-O stroff overflow"));
        output.write_u32_le(u32::try_from(strsize).expect("Mach-O strsize overflow"));
    } else {
        output.write_zeros(16);
    }
}

// All emitted `nlist_64` symbols are local definitions (`N_SECT`), so
// `LC_DYSYMTAB` assigns `0..nlocalsym` to locals and leaves extdef/undef empty.
pub(crate) fn write_macho_dysymtab_command(output: &mut OutputBuffer, nlocalsym: usize) {
    let start = output.len();
    let local_count = u32::try_from(nlocalsym).expect("Mach-O nlocalsym overflow");
    output.write_u32_le(0xb); // LC_DYSYMTAB
    output.write_u32_le(MACHO_DYSYMTAB_COMMAND_SIZE as u32);
    output.write_u32_le(0); // ilocalsym
    output.write_u32_le(local_count); // nlocalsym
    output.write_u32_le(local_count); // iextdefsym
    output.write_u32_le(0); // nextdefsym
    output.write_u32_le(local_count); // iundefsym
    output.pad_to(start + MACHO_DYSYMTAB_COMMAND_SIZE);
}

pub(crate) fn write_macho_dyld_info_command(
    output: &mut OutputBuffer,
    rebase_offset: usize,
    rebase_size: usize,
    bind_offset: usize,
    bind_size: usize,
) {
    let start = output.len();
    output.write_u32_le(0x8000_0022); // LC_DYLD_INFO_ONLY
    output.write_u32_le(MACHO_DYLD_INFO_COMMAND_SIZE as u32);
    output.write_u32_le(u32::try_from(rebase_offset).expect("Mach-O rebase offset overflow"));
    output.write_u32_le(u32::try_from(rebase_size).expect("Mach-O rebase size overflow"));
    output.write_u32_le(u32::try_from(bind_offset).expect("Mach-O bind offset overflow"));
    output.write_u32_le(u32::try_from(bind_size).expect("Mach-O bind size overflow"));
    output.pad_to(start + MACHO_DYLD_INFO_COMMAND_SIZE);
}

pub(crate) fn write_macho_exports_trie_command(
    output: &mut OutputBuffer,
    offset: usize,
    size: usize,
) {
    output.write_u32_le(0x8000_0033); // LC_DYLD_EXPORTS_TRIE
    output.write_u32_le(16);
    output.write_u32_le(u32::try_from(offset).expect("Mach-O export trie offset"));
    output.write_u32_le(u32::try_from(size).expect("Mach-O export trie size"));
}

#[cfg(test)]
mod tests;
