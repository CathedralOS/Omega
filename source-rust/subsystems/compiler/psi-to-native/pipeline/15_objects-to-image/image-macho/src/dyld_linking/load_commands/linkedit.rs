use crate::file_layout::bytes::{write_reserved_u32s, write_u32};
use crate::file_layout::constants::{
    MACHO_CODE_SIGNATURE_COMMAND_SIZE, MACHO_DYLD_INFO_COMMAND_SIZE, MACHO_DYSYMTAB_COMMAND_SIZE,
    MACHO_SYMTAB_COMMAND_SIZE,
};

pub(crate) fn write_macho_code_signature_command(
    bytes: &mut Vec<u8>,
    code_signature_offset: usize,
    code_signature_size: usize,
) {
    write_u32(bytes, 0x1d);
    write_u32(bytes, MACHO_CODE_SIGNATURE_COMMAND_SIZE as u32);
    write_u32(
        bytes,
        u32::try_from(code_signature_offset).expect("Mach-O code signature offset overflow"),
    );
    write_u32(
        bytes,
        u32::try_from(code_signature_size).expect("Mach-O code signature size overflow"),
    );
}

pub(crate) fn write_macho_symtab_command(
    bytes: &mut Vec<u8>,
    symoff: usize,
    nsyms: usize,
    stroff: usize,
    strsize: usize,
) {
    write_u32(bytes, 0x2);
    write_u32(bytes, MACHO_SYMTAB_COMMAND_SIZE as u32);
    if nsyms == 0 {
        write_reserved_u32s(bytes, 4);
    } else {
        write_u32(
            bytes,
            u32::try_from(symoff).expect("Mach-O symoff overflow"),
        );
        write_u32(bytes, u32::try_from(nsyms).expect("Mach-O nsyms overflow"));
        write_u32(
            bytes,
            u32::try_from(stroff).expect("Mach-O stroff overflow"),
        );
        write_u32(
            bytes,
            u32::try_from(strsize).expect("Mach-O strsize overflow"),
        );
    }
}

pub(crate) fn write_macho_dysymtab_command(bytes: &mut Vec<u8>, nlocalsym: usize) {
    write_u32(bytes, 0xb);
    write_u32(bytes, MACHO_DYSYMTAB_COMMAND_SIZE as u32);
    let n = u32::try_from(nlocalsym).expect("Mach-O nlocalsym overflow");
    write_u32(bytes, 0); // ilocalsym
    write_u32(bytes, n); // nlocalsym
    write_u32(bytes, n); // iextdefsym
    write_u32(bytes, 0); // nextdefsym
    write_u32(bytes, n); // iundefsym
    write_u32(bytes, 0); // nundefsym
    for _ in 0..12 {
        write_u32(bytes, 0);
    }
}

pub(crate) fn write_macho_dyld_info_command(
    bytes: &mut Vec<u8>,
    rebase_offset: usize,
    rebase_size: usize,
    bind_offset: usize,
    bind_size: usize,
) {
    write_u32(bytes, 0x8000_0022);
    write_u32(bytes, MACHO_DYLD_INFO_COMMAND_SIZE as u32);
    write_u32(
        bytes,
        u32::try_from(rebase_offset).expect("Mach-O rebase offset overflow"),
    );
    write_u32(
        bytes,
        u32::try_from(rebase_size).expect("Mach-O rebase size overflow"),
    );
    write_u32(
        bytes,
        u32::try_from(bind_offset).expect("Mach-O bind offset overflow"),
    );
    write_u32(
        bytes,
        u32::try_from(bind_size).expect("Mach-O bind size overflow"),
    );
    write_reserved_u32s(bytes, 6);
}

pub(crate) fn write_macho_exports_trie_command(bytes: &mut Vec<u8>, offset: usize, size: usize) {
    write_u32(bytes, 0x8000_0033);
    write_u32(bytes, 16);
    write_u32(
        bytes,
        u32::try_from(offset).expect("Mach-O export trie offset"),
    );
    write_u32(bytes, u32::try_from(size).expect("Mach-O export trie size"));
}

#[cfg(test)]
mod tests;
