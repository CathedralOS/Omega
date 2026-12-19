// Serializes `mach_header_64` for `MH_EXECUTE` and `MH_DYLIB` containers plus
// the deterministic `LC_UUID` load command.

use crate::file_layout::constants::{
    MACHO_HEADER_FLAGS_DYLDLINK, MACHO_HEADER_FLAGS_NOUNDEFS, MACHO_HEADER_FLAGS_PIE,
    MACHO_HEADER_FLAGS_TWOLEVEL, MACHO_UUID_COMMAND_SIZE,
};
use crate::isa::MachoIsa;
use diagnostics::Diagnostic;
use image::OutputBuffer;

// Pre-encoded `LC_UUID` (`0x1b`, size 24) carrying the fixed ASCII tag
// `"Omega-direct-m01"` so identical inputs emit byte-identical Mach-O files.
const UUID_COMMAND: [u8; MACHO_UUID_COMMAND_SIZE] = [
    0x1b, 0x00, 0x00, 0x00, 0x18, 0x00, 0x00, 0x00, 0x4f, 0x6d, 0x65, 0x67, 0x61, 0x2d, 0x64, 0x69,
    0x72, 0x65, 0x63, 0x74, 0x2d, 0x6d, 0x30, 0x31,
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

pub(crate) fn write_macho_uuid_command(output: &mut OutputBuffer) {
    output.write_bytes(&UUID_COMMAND);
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
