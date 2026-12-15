use crate::file_layout::constants::{
    MACHO_EXECUTABLE_BUILD_VERSION_COMMAND_SIZE, MACHO_LOAD_DYLINKER_COMMAND_SIZE,
    MACHO_MAIN_COMMAND_SIZE,
};
use crate::file_layout::layout::align_to;
use std::borrow::Cow;

const LOAD_DYLINKER_COMMAND: [u8; MACHO_LOAD_DYLINKER_COMMAND_SIZE] = [
    0x0e, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x0c, 0x00, 0x00, 0x00, b'/', b'u', b's', b'r',
    b'/', b'l', b'i', b'b', b'/', b'd', b'y', b'l', b'd', 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
];

const BUILD_VERSION_COMMAND: [u8; MACHO_EXECUTABLE_BUILD_VERSION_COMMAND_SIZE] = [
    0x32, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0d, 0x00,
    0x00, 0x00, 0x0d, 0x00, 0x01, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
];

pub(crate) fn write_macho_load_dylinker_command(bytes: &mut Vec<u8>) {
    bytes.extend_from_slice(&LOAD_DYLINKER_COMMAND);
}

pub(crate) fn write_macho_main_command(bytes: &mut Vec<u8>, entry_offset: usize) {
    let mut cmd = [0u8; MACHO_MAIN_COMMAND_SIZE];
    cmd[0..4].copy_from_slice(&0x8000_0028u32.to_le_bytes());
    cmd[4..8].copy_from_slice(&(MACHO_MAIN_COMMAND_SIZE as u32).to_le_bytes());
    cmd[8..16].copy_from_slice(
        &u64::try_from(entry_offset)
            .expect("Mach-O entry offset overflow")
            .to_le_bytes(),
    );
    bytes.extend_from_slice(&cmd);
}

pub(crate) fn write_macho_executable_build_version_command(bytes: &mut Vec<u8>) {
    bytes.extend_from_slice(&BUILD_VERSION_COMMAND);
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MachoDylib {
    pub(crate) path: Cow<'static, [u8]>,
    pub(crate) timestamp: u32,
    pub(crate) current_version: u32,
    pub(crate) compatibility_version: u32,
}

impl MachoDylib {
    const fn weak_floor(path: &'static [u8]) -> Self {
        MachoDylib {
            path: Cow::Borrowed(path),
            timestamp: 2,
            current_version: 1 << 16,
            compatibility_version: 1 << 16,
        }
    }

    pub(crate) const LIBSYSTEM: MachoDylib = MachoDylib {
        path: Cow::Borrowed(b"/usr/lib/libSystem.B.dylib"),
        timestamp: 2,
        current_version: 1351 << 16,
        compatibility_version: 1 << 16,
    };
    pub(crate) const LIBOBJC: MachoDylib = MachoDylib::weak_floor(b"/usr/lib/libobjc.A.dylib");
    pub(crate) const FOUNDATION: MachoDylib = MachoDylib::weak_floor(
        b"/System/Library/Frameworks/Foundation.framework/Versions/C/Foundation",
    );
    pub(crate) const APPKIT: MachoDylib =
        MachoDylib::weak_floor(b"/System/Library/Frameworks/AppKit.framework/Versions/C/AppKit");
    pub(crate) const COREGRAPHICS: MachoDylib = MachoDylib::weak_floor(
        b"/System/Library/Frameworks/CoreGraphics.framework/Versions/A/CoreGraphics",
    );

    pub(crate) fn command_size(&self) -> usize {
        align_to(24 + self.path.len() + 1, 8)
    }

    const KNOWN: &'static [MachoDylib] = &[
        Self::LIBSYSTEM,
        Self::LIBOBJC,
        Self::FOUNDATION,
        Self::APPKIT,
        Self::COREGRAPHICS,
    ];

    pub(crate) fn from_install_name(path: Vec<u8>) -> Self {
        for known in Self::KNOWN {
            if known.path.as_ref() == path {
                return known.clone();
            }
        }
        Self {
            path: Cow::Owned(path),
            timestamp: 2,
            current_version: 1 << 16,
            compatibility_version: 1 << 16,
        }
    }
}

pub(crate) fn write_macho_load_dylib_command(bytes: &mut Vec<u8>, dylib: &MachoDylib) {
    write_macho_dylib_command(bytes, dylib, 0xc);
}

pub(crate) fn write_macho_id_dylib_command(bytes: &mut Vec<u8>, dylib: &MachoDylib) {
    write_macho_dylib_command(bytes, dylib, 0xd);
}

fn write_macho_dylib_command(bytes: &mut Vec<u8>, dylib: &MachoDylib, command: u32) {
    let start = bytes.len();
    let command_size = dylib.command_size();
    let mut header = [0u8; 24];
    header[0..4].copy_from_slice(&command.to_le_bytes());
    header[4..8].copy_from_slice(&(command_size as u32).to_le_bytes());
    header[8..12].copy_from_slice(&24u32.to_le_bytes()); // dylib.name str offset (immediately after the header)
    header[12..16].copy_from_slice(&dylib.timestamp.to_le_bytes());
    header[16..20].copy_from_slice(&dylib.current_version.to_le_bytes());
    header[20..24].copy_from_slice(&dylib.compatibility_version.to_le_bytes());
    bytes.extend_from_slice(&header);
    bytes.extend_from_slice(dylib.path.as_ref());
    bytes.push(0);
    bytes.resize(start + command_size, 0);
}

#[cfg(test)]
mod tests;
