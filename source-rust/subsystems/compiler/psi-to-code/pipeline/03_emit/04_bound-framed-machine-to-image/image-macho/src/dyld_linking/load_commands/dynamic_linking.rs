// Serializes dynamic-linker, entry-point, platform build-version, and dylib
// identity/load commands (`LC_LOAD_DYLINKER`, `LC_MAIN`, `LC_BUILD_VERSION`,
// `LC_LOAD_DYLIB`, `LC_ID_DYLIB`).

use crate::file_layout::constants::{
    MACHO_EXECUTABLE_BUILD_VERSION_COMMAND_SIZE, MACHO_LOAD_DYLINKER_COMMAND_SIZE,
    MACHO_MAIN_COMMAND_SIZE,
};
use crate::file_layout::layout::checked_align_to;
use diagnostics::Diagnostic;
use image::OutputBuffer;
use std::borrow::Cow;

// Pre-encoded `LC_LOAD_DYLINKER` (`0x0e`, size 32, name offset 12,
// `"/usr/lib/dyld\0"` zero-padded to 8-byte alignment).
const LOAD_DYLINKER_COMMAND: [u8; MACHO_LOAD_DYLINKER_COMMAND_SIZE] = [
    0x0e, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x0c, 0x00, 0x00, 0x00, b'/', b'u', b's', b'r',
    b'/', b'l', b'i', b'b', b'/', b'd', b'y', b'l', b'd', 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
];

pub(crate) fn write_macho_load_dylinker_command(output: &mut OutputBuffer) {
    output.write_bytes(&LOAD_DYLINKER_COMMAND);
}

pub(crate) fn write_macho_main_command(
    output: &mut OutputBuffer,
    entry_offset: usize,
    stack_size: u64,
) -> Result<(), Diagnostic> {
    let entry_offset = u64::try_from(entry_offset).map_err(|_| {
        Diagnostic::error("Mach-O LC_MAIN entry offset overflows u64")
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
    })?;
    output.write_u32_le(0x8000_0028); // LC_MAIN
    output.write_u32_le(MACHO_MAIN_COMMAND_SIZE as u32);
    output.write_u64_le(entry_offset);
    output.write_u64_le(stack_size);
    Ok(())
}

pub(crate) fn write_macho_executable_build_version_command(
    output: &mut OutputBuffer,
    platform: target::MachoPlatform,
) {
    // `LC_BUILD_VERSION` (`0x32`, size 32, 1 tool entry: `TOOL_LD` = 3, version 0).
    output.write_u32_le(0x32);
    output.write_u32_le(MACHO_EXECUTABLE_BUILD_VERSION_COMMAND_SIZE as u32);
    output.write_u32_le(platform.build_version_platform_id());
    output.write_u32_le(platform.minos_version());
    output.write_u32_le(platform.sdk_version());
    output.write_u32_le(1); // ntools
    output.write_u32_le(3); // TOOL_LD
    output.write_u32_le(0); // version
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MachoDylib {
    pub(crate) path: Cow<'static, [u8]>, // Non-empty, NUL-free install name bytes.
    pub(crate) timestamp: u32, // Mach-O `dylib.timestamp` (2 matches ld64's fixed sentinel).
    pub(crate) current_version: u32, // Packed `XXXX.YY.ZZ` (`major << 16 | minor << 8 | patch`).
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

    pub(crate) fn command_size(&self) -> Result<usize, Diagnostic> {
        let raw = 24usize
            .checked_add(self.path.len())
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| {
                Diagnostic::error("Mach-O dylib load command size overflows")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
            })?;
        let aligned = checked_align_to(raw, 8).ok_or_else(|| {
            Diagnostic::error("Mach-O dylib load command alignment overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
        })?;
        if u32::try_from(aligned).is_err() {
            return Err(
                Diagnostic::error("Mach-O dylib load command size overflows u32")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed),
            );
        }
        Ok(aligned)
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

pub(crate) fn write_macho_load_dylib_command(
    output: &mut OutputBuffer,
    dylib: &MachoDylib,
) -> Result<(), Diagnostic> {
    write_macho_dylib_command(output, dylib, 0xc) // LC_LOAD_DYLIB
}

pub(crate) fn write_macho_id_dylib_command(
    output: &mut OutputBuffer,
    dylib: &MachoDylib,
) -> Result<(), Diagnostic> {
    write_macho_dylib_command(output, dylib, 0xd) // LC_ID_DYLIB
}

fn write_macho_dylib_command(
    output: &mut OutputBuffer,
    dylib: &MachoDylib,
    command: u32,
) -> Result<(), Diagnostic> {
    let start = output.len();
    let command_size = dylib.command_size()?;
    let command_size_u32 = u32::try_from(command_size).map_err(|_| {
        Diagnostic::error("Mach-O dylib load command size overflows u32")
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
    })?;
    let end = start.checked_add(command_size).ok_or_else(|| {
        Diagnostic::error("Mach-O dylib load command end offset overflows")
            .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
    })?;
    output.write_u32_le(command);
    output.write_u32_le(command_size_u32);
    output.write_u32_le(24); // dylib.name str offset (immediately after the header)
    output.write_u32_le(dylib.timestamp);
    output.write_u32_le(dylib.current_version);
    output.write_u32_le(dylib.compatibility_version);
    output.write_bytes(dylib.path.as_ref());
    output.write_u8(0);
    output.pad_to(end);
    Ok(())
}

#[cfg(test)]
mod tests;
