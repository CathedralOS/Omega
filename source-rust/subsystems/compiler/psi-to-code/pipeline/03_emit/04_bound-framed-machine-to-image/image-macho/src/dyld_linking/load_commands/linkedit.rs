// Serializes `__LINKEDIT`-referencing load commands: `LC_CODE_SIGNATURE`,
// `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_DYLD_INFO_ONLY`, and `LC_DYLD_EXPORTS_TRIE`.

use crate::file_layout::constants::{
    MACHO_CODE_SIGNATURE_COMMAND_SIZE, MACHO_DYLD_INFO_COMMAND_SIZE, MACHO_DYSYMTAB_COMMAND_SIZE,
    MACHO_SYMTAB_COMMAND_SIZE,
};
use diagnostics::Diagnostic;
use image::OutputBuffer;

fn checked_u32(value: usize, field: &str) -> Result<u32, Diagnostic> {
    u32::try_from(value).map_err(|_| {
        Diagnostic::error(format!(
            "Mach-O {field} overflows 32-bit load command field"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
    })
}

pub(crate) fn write_macho_code_signature_command(
    output: &mut OutputBuffer,
    code_signature_offset: usize,
    code_signature_size: usize,
) -> Result<(), Diagnostic> {
    let offset = checked_u32(code_signature_offset, "code signature offset")?;
    let size = checked_u32(code_signature_size, "code signature size")?;
    output.write_u32_le(0x1d); // LC_CODE_SIGNATURE
    output.write_u32_le(MACHO_CODE_SIGNATURE_COMMAND_SIZE as u32);
    output.write_u32_le(offset);
    output.write_u32_le(size);
    Ok(())
}

pub(crate) fn write_macho_symtab_command(
    output: &mut OutputBuffer,
    symoff: usize,
    nsyms: usize,
    stroff: usize,
    strsize: usize,
) -> Result<(), Diagnostic> {
    if nsyms != 0 {
        let symoff = checked_u32(symoff, "symoff")?;
        let nsyms = checked_u32(nsyms, "nsyms")?;
        let stroff = checked_u32(stroff, "stroff")?;
        let strsize = checked_u32(strsize, "strsize")?;
        output.write_u32_le(0x2); // LC_SYMTAB
        output.write_u32_le(MACHO_SYMTAB_COMMAND_SIZE as u32);
        output.write_u32_le(symoff);
        output.write_u32_le(nsyms);
        output.write_u32_le(stroff);
        output.write_u32_le(strsize);
    } else {
        output.write_u32_le(0x2); // LC_SYMTAB
        output.write_u32_le(MACHO_SYMTAB_COMMAND_SIZE as u32);
        output.write_zeros(16);
    }
    Ok(())
}

// All emitted `nlist_64` symbols are local definitions (`N_SECT`), so
// `LC_DYSYMTAB` assigns `0..nlocalsym` to locals and leaves extdef/undef empty.
pub(crate) fn write_macho_dysymtab_command(
    output: &mut OutputBuffer,
    nlocalsym: usize,
) -> Result<(), Diagnostic> {
    let local_count = checked_u32(nlocalsym, "nlocalsym")?;
    let start = output.len();
    output.write_u32_le(0xb); // LC_DYSYMTAB
    output.write_u32_le(MACHO_DYSYMTAB_COMMAND_SIZE as u32);
    output.write_u32_le(0); // ilocalsym
    output.write_u32_le(local_count); // nlocalsym
    output.write_u32_le(local_count); // iextdefsym
    output.write_u32_le(0); // nextdefsym
    output.write_u32_le(local_count); // iundefsym
    output.pad_to(start + MACHO_DYSYMTAB_COMMAND_SIZE);
    Ok(())
}

pub(crate) fn write_macho_dyld_info_command(
    output: &mut OutputBuffer,
    rebase_offset: usize,
    rebase_size: usize,
    bind_offset: usize,
    bind_size: usize,
) -> Result<(), Diagnostic> {
    let rebase_offset = checked_u32(rebase_offset, "rebase offset")?;
    let rebase_size = checked_u32(rebase_size, "rebase size")?;
    let bind_offset = checked_u32(bind_offset, "bind offset")?;
    let bind_size = checked_u32(bind_size, "bind size")?;
    let start = output.len();
    output.write_u32_le(0x8000_0022); // LC_DYLD_INFO_ONLY
    output.write_u32_le(MACHO_DYLD_INFO_COMMAND_SIZE as u32);
    output.write_u32_le(rebase_offset);
    output.write_u32_le(rebase_size);
    output.write_u32_le(bind_offset);
    output.write_u32_le(bind_size);
    output.pad_to(start + MACHO_DYLD_INFO_COMMAND_SIZE);
    Ok(())
}

pub(crate) fn write_macho_exports_trie_command(
    output: &mut OutputBuffer,
    offset: usize,
    size: usize,
) -> Result<(), Diagnostic> {
    let offset = checked_u32(offset, "export trie offset")?;
    let size = checked_u32(size, "export trie size")?;
    output.write_u32_le(0x8000_0033); // LC_DYLD_EXPORTS_TRIE
    output.write_u32_le(16);
    output.write_u32_le(offset);
    output.write_u32_le(size);
    Ok(())
}

#[cfg(test)]
mod tests;
