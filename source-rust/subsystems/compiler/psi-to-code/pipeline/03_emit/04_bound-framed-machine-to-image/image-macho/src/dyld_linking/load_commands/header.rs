// Serializes `mach_header_64` for `MH_EXECUTE` and `MH_DYLIB` containers plus
// the deterministic `LC_UUID` load command.

use crate::file_layout::constants::{
    MACHO_HEADER_FLAGS_DYLDLINK, MACHO_HEADER_FLAGS_NOUNDEFS, MACHO_HEADER_FLAGS_PIE,
    MACHO_HEADER_FLAGS_TWOLEVEL, MACHO_UUID_COMMAND_SIZE,
};
use crate::isa::MachoIsa;
use diagnostics::Diagnostic;
use image::OutputBuffer;
use wire::crypto::sha256::Sha256;

// `LC_UUID` (`0x1b`, size 24) header followed by 16 zero placeholder bytes.
// `emit_macho` hashes the completed pre-signature container bytes and patches
// the 16-byte RFC 4122 v5 UUID in place before ad-hoc signing so identical
// inputs emit byte-identical Mach-O files while distinct images get unique UUIDs.
const UUID_COMMAND_PLACEHOLDER: [u8; MACHO_UUID_COMMAND_SIZE] = [
    0x1b, 0x00, 0x00, 0x00, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
];

pub(crate) fn write_macho_executable_header(
    output: &mut OutputBuffer,
    command_count: usize,
    sizeofcmds: usize,
    isa: MachoIsa,
) -> Result<(), Diagnostic> {
    write_macho_header_for(
        output,
        2, // MH_EXECUTE
        command_count,
        sizeofcmds,
        MACHO_HEADER_FLAGS_NOUNDEFS
            | MACHO_HEADER_FLAGS_DYLDLINK
            | MACHO_HEADER_FLAGS_TWOLEVEL
            | MACHO_HEADER_FLAGS_PIE,
        isa,
    )
}

pub(crate) fn write_macho_dylib_header(
    output: &mut OutputBuffer,
    command_count: usize,
    sizeofcmds: usize,
    isa: MachoIsa,
) -> Result<(), Diagnostic> {
    // `MH_DYLIB` omits `MH_PIE` because dylibs are always relocatable by dyld.
    write_macho_header_for(
        output,
        6, // MH_DYLIB
        command_count,
        sizeofcmds,
        MACHO_HEADER_FLAGS_NOUNDEFS | MACHO_HEADER_FLAGS_DYLDLINK | MACHO_HEADER_FLAGS_TWOLEVEL,
        isa,
    )
}

pub(crate) fn write_macho_uuid_command(output: &mut OutputBuffer) -> usize {
    let uuid_bytes_offset = output.as_bytes().len() + 8;
    output.write_bytes(&UUID_COMMAND_PLACEHOLDER);
    uuid_bytes_offset
}

pub(crate) fn derive_macho_uuid(image_prefix: &[u8]) -> [u8; 16] {
    let digest = Sha256::digest(image_prefix);
    let mut uuid = [0u8; 16];
    uuid.copy_from_slice(&digest[..16]);
    // Set RFC 4122 version 5 (name/hash-based) and variant 1 bits.
    uuid[6] = (uuid[6] & 0x0f) | 0x50;
    uuid[8] = (uuid[8] & 0x3f) | 0x80;
    uuid
}

fn header_overflow(field: &str) -> Diagnostic {
    Diagnostic::error(format!("Mach-O header {field} overflows 32-bit field"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

fn write_macho_header_for(
    output: &mut OutputBuffer,
    file_type: u32,
    command_count: usize,
    sizeofcmds: usize,
    flags: u32,
    isa: MachoIsa,
) -> Result<(), Diagnostic> {
    let command_count =
        u32::try_from(command_count).map_err(|_| header_overflow("command count"))?;
    let sizeofcmds = u32::try_from(sizeofcmds).map_err(|_| header_overflow("load command size"))?;
    output.write_u32_le(0xfeed_facf); // MH_MAGIC_64
    output.write_u32_le(isa.cpu_type());
    output.write_u32_le(isa.cpu_subtype());
    output.write_u32_le(file_type);
    output.write_u32_le(command_count);
    output.write_u32_le(sizeofcmds);
    output.write_u32_le(flags);
    output.write_u32_le(0);
    Ok(())
}
