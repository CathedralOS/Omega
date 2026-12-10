use crate::file_layout::bytes::{write_u32, write_u64};
use crate::file_layout::constants::{
    MACHO_EXECUTABLE_BUILD_VERSION_COMMAND_SIZE, MACHO_LOAD_DYLINKER_COMMAND_SIZE,
    MACHO_MAIN_COMMAND_SIZE,
};
use crate::file_layout::layout::align_to;
use std::borrow::Cow;

pub(crate) fn write_macho_load_dylinker_command(bytes: &mut Vec<u8>) {
    let start = bytes.len();
    write_u32(bytes, 0xe);
    write_u32(bytes, MACHO_LOAD_DYLINKER_COMMAND_SIZE as u32);
    write_u32(bytes, 12);
    bytes.extend(b"/usr/lib/dyld\0");
    bytes.resize(start + MACHO_LOAD_DYLINKER_COMMAND_SIZE, 0);
}

pub(crate) fn write_macho_main_command(bytes: &mut Vec<u8>, entry_offset: usize) {
    write_u32(bytes, 0x80000028);
    write_u32(bytes, MACHO_MAIN_COMMAND_SIZE as u32);
    write_u64(
        bytes,
        u64::try_from(entry_offset).expect("Mach-O entry offset overflow"),
    );
    write_u64(bytes, 0);
}

pub(crate) fn write_macho_executable_build_version_command(bytes: &mut Vec<u8>) {
    write_u32(bytes, 0x32);
    write_u32(bytes, MACHO_EXECUTABLE_BUILD_VERSION_COMMAND_SIZE as u32);
    write_u32(bytes, 1);
    write_u32(bytes, 13 << 16);
    write_u32(bytes, 13 << 16);
    write_u32(bytes, 1);
    write_u32(bytes, 3);
    write_u32(bytes, 0);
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
    write_u32(bytes, command);
    write_u32(bytes, command_size as u32);
    write_u32(bytes, 24); // dylib.name str offset (immediately after the header)
    write_u32(bytes, dylib.timestamp);
    write_u32(bytes, dylib.current_version);
    write_u32(bytes, dylib.compatibility_version);
    bytes.extend(dylib.path.as_ref());
    bytes.push(0);
    bytes.resize(start + command_size, 0);
}

#[cfg(test)]
mod tests;
