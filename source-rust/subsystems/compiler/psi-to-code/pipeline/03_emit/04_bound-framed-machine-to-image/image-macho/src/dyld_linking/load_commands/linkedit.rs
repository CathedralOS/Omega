use crate::file_layout::constants::{
    MACHO_CODE_SIGNATURE_COMMAND_SIZE, MACHO_DYLD_INFO_COMMAND_SIZE, MACHO_DYSYMTAB_COMMAND_SIZE,
    MACHO_SYMTAB_COMMAND_SIZE,
};

#[inline]
fn put_u32(buf: &mut [u8], offset: usize, value: u32) {
    buf[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

pub(crate) fn write_macho_code_signature_command(
    bytes: &mut Vec<u8>,
    code_signature_offset: usize,
    code_signature_size: usize,
) {
    let mut buf = [0u8; MACHO_CODE_SIGNATURE_COMMAND_SIZE];
    put_u32(&mut buf, 0, 0x1d);
    put_u32(&mut buf, 4, MACHO_CODE_SIGNATURE_COMMAND_SIZE as u32);
    put_u32(
        &mut buf,
        8,
        u32::try_from(code_signature_offset).expect("Mach-O code signature offset overflow"),
    );
    put_u32(
        &mut buf,
        12,
        u32::try_from(code_signature_size).expect("Mach-O code signature size overflow"),
    );
    bytes.extend_from_slice(&buf);
}

pub(crate) fn write_macho_symtab_command(
    bytes: &mut Vec<u8>,
    symoff: usize,
    nsyms: usize,
    stroff: usize,
    strsize: usize,
) {
    let mut buf = [0u8; MACHO_SYMTAB_COMMAND_SIZE];
    put_u32(&mut buf, 0, 0x2);
    put_u32(&mut buf, 4, MACHO_SYMTAB_COMMAND_SIZE as u32);
    if nsyms != 0 {
        put_u32(
            &mut buf,
            8,
            u32::try_from(symoff).expect("Mach-O symoff overflow"),
        );
        put_u32(
            &mut buf,
            12,
            u32::try_from(nsyms).expect("Mach-O nsyms overflow"),
        );
        put_u32(
            &mut buf,
            16,
            u32::try_from(stroff).expect("Mach-O stroff overflow"),
        );
        put_u32(
            &mut buf,
            20,
            u32::try_from(strsize).expect("Mach-O strsize overflow"),
        );
    }
    bytes.extend_from_slice(&buf);
}

pub(crate) fn write_macho_dysymtab_command(bytes: &mut Vec<u8>, nlocalsym: usize) {
    let mut buf = [0u8; MACHO_DYSYMTAB_COMMAND_SIZE];
    let n = u32::try_from(nlocalsym).expect("Mach-O nlocalsym overflow");
    put_u32(&mut buf, 0, 0xb);
    put_u32(&mut buf, 4, MACHO_DYSYMTAB_COMMAND_SIZE as u32);
    put_u32(&mut buf, 12, n); // nlocalsym
    put_u32(&mut buf, 16, n); // iextdefsym
    put_u32(&mut buf, 24, n); // iundefsym
    bytes.extend_from_slice(&buf);
}

pub(crate) fn write_macho_dyld_info_command(
    bytes: &mut Vec<u8>,
    rebase_offset: usize,
    rebase_size: usize,
    bind_offset: usize,
    bind_size: usize,
) {
    let mut buf = [0u8; MACHO_DYLD_INFO_COMMAND_SIZE];
    put_u32(&mut buf, 0, 0x8000_0022);
    put_u32(&mut buf, 4, MACHO_DYLD_INFO_COMMAND_SIZE as u32);
    put_u32(
        &mut buf,
        8,
        u32::try_from(rebase_offset).expect("Mach-O rebase offset overflow"),
    );
    put_u32(
        &mut buf,
        12,
        u32::try_from(rebase_size).expect("Mach-O rebase size overflow"),
    );
    put_u32(
        &mut buf,
        16,
        u32::try_from(bind_offset).expect("Mach-O bind offset overflow"),
    );
    put_u32(
        &mut buf,
        20,
        u32::try_from(bind_size).expect("Mach-O bind size overflow"),
    );
    bytes.extend_from_slice(&buf);
}

pub(crate) fn write_macho_exports_trie_command(bytes: &mut Vec<u8>, offset: usize, size: usize) {
    let mut buf = [0u8; 16];
    put_u32(&mut buf, 0, 0x8000_0033);
    put_u32(&mut buf, 4, 16);
    put_u32(
        &mut buf,
        8,
        u32::try_from(offset).expect("Mach-O export trie offset"),
    );
    put_u32(
        &mut buf,
        12,
        u32::try_from(size).expect("Mach-O export trie size"),
    );
    bytes.extend_from_slice(&buf);
}

#[cfg(test)]
mod tests;
