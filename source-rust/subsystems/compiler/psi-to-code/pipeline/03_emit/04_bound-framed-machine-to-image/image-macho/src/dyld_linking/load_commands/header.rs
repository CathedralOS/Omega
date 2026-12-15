use crate::file_layout::constants::{
    MACHO_HEADER_FLAGS_DYLDLINK, MACHO_HEADER_FLAGS_NOUNDEFS, MACHO_HEADER_FLAGS_PIE,
    MACHO_HEADER_FLAGS_TWOLEVEL, MACHO_UUID_COMMAND_SIZE,
};
use crate::isa::MachoIsa;

const UUID_COMMAND: [u8; MACHO_UUID_COMMAND_SIZE] = [
    0x1b, 0x00, 0x00, 0x00, 0x18, 0x00, 0x00, 0x00, 0x4f, 0x6d, 0x65, 0x67, 0x61, 0x2d, 0x64, 0x69,
    0x72, 0x65, 0x63, 0x74, 0x2d, 0x6d, 0x30, 0x31,
];

pub(crate) fn write_macho_executable_header(
    bytes: &mut Vec<u8>,
    command_count: usize,
    sizeofcmds: usize,
    isa: MachoIsa,
) {
    write_macho_header_for(
        bytes,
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
    bytes: &mut Vec<u8>,
    command_count: usize,
    sizeofcmds: usize,
    isa: MachoIsa,
) {
    write_macho_header_for(
        bytes,
        6,
        command_count,
        sizeofcmds,
        MACHO_HEADER_FLAGS_NOUNDEFS | MACHO_HEADER_FLAGS_DYLDLINK | MACHO_HEADER_FLAGS_TWOLEVEL,
        isa,
    );
}

pub(crate) fn write_macho_uuid_command(bytes: &mut Vec<u8>) {
    bytes.extend_from_slice(&UUID_COMMAND);
}

fn write_macho_header_for(
    bytes: &mut Vec<u8>,
    file_type: u32,
    command_count: usize,
    sizeofcmds: usize,
    flags: u32,
    isa: MachoIsa,
) {
    let mut header = [0u8; 32];
    header[0..4].copy_from_slice(&0xfeed_facfu32.to_le_bytes());
    header[4..8].copy_from_slice(&isa.cpu_type().to_le_bytes());
    header[8..12].copy_from_slice(&isa.cpu_subtype().to_le_bytes());
    header[12..16].copy_from_slice(&file_type.to_le_bytes());
    header[16..20].copy_from_slice(
        &u32::try_from(command_count)
            .expect("Mach-O command count overflow")
            .to_le_bytes(),
    );
    header[20..24].copy_from_slice(
        &u32::try_from(sizeofcmds)
            .expect("Mach-O load command size overflow")
            .to_le_bytes(),
    );
    header[24..28].copy_from_slice(&flags.to_le_bytes());
    bytes.extend_from_slice(&header);
}
