use crate::file_layout::constants::{
    MACHO_HEADER_FLAGS_DYLDLINK, MACHO_HEADER_FLAGS_NOUNDEFS, MACHO_HEADER_FLAGS_PIE,
    MACHO_HEADER_FLAGS_TWOLEVEL, MACHO_UUID_COMMAND_SIZE,
};
use crate::isa::MachoIsa;
use image::OutputBuffer;

const UUID_COMMAND: [u8; MACHO_UUID_COMMAND_SIZE] = [
    0x1b, 0x00, 0x00, 0x00, 0x18, 0x00, 0x00, 0x00, 0x4f, 0x6d, 0x65, 0x67, 0x61, 0x2d, 0x64, 0x69,
    0x72, 0x65, 0x63, 0x74, 0x2d, 0x6d, 0x30, 0x31,
];

pub(crate) fn write_macho_executable_header(
    output: &mut OutputBuffer,
    command_count: usize,
    sizeofcmds: usize,
    isa: MachoIsa,
) {
    write_macho_header_for(
        output,
        2,
        command_count,
        sizeofcmds,
        MACHO_HEADER_FLAGS_NOUNDEFS
            | MACHO_HEADER_FLAGS_DYLDLINK
            | MACHO_HEADER_FLAGS_TWOLEVEL
            | MACHO_HEADER_FLAGS_PIE,
        isa,
    );
}

pub(crate) fn write_macho_dylib_header(
    output: &mut OutputBuffer,
    command_count: usize,
    sizeofcmds: usize,
    isa: MachoIsa,
) {
    write_macho_header_for(
        output,
        6,
        command_count,
        sizeofcmds,
        MACHO_HEADER_FLAGS_NOUNDEFS | MACHO_HEADER_FLAGS_DYLDLINK | MACHO_HEADER_FLAGS_TWOLEVEL,
        isa,
    );
}

pub(crate) fn write_macho_uuid_command(output: &mut OutputBuffer) {
    output.write_bytes(&UUID_COMMAND);
}

fn write_macho_header_for(
    output: &mut OutputBuffer,
    file_type: u32,
    command_count: usize,
    sizeofcmds: usize,
    flags: u32,
    isa: MachoIsa,
) {
    output.write_u32_le(0xfeed_facf);
    output.write_u32_le(isa.cpu_type());
    output.write_u32_le(isa.cpu_subtype());
    output.write_u32_le(file_type);
    output.write_u32_le(u32::try_from(command_count).expect("Mach-O command count overflow"));
    output.write_u32_le(u32::try_from(sizeofcmds).expect("Mach-O load command size overflow"));
    output.write_u32_le(flags);
    output.write_u32_le(0);
}
