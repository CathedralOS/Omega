// Zero-`dlopen`, zero-temp-file in-memory native container decoder for
// self-contained Mach-O 64, ELF 64, and PE 64 provider images, paired with
// `InstalledNativeImage` driving `OsCodePlacement` through its full linear W^X
// lifecycle (`wiki/spec/build/executable_installation.md`).
//
// All container parsing is strictly bounds-checked, checked-arithmetic, safe
// Rust (`0` unsafe blocks in decoding). Any ambient import, constructor,
// destructor, TLS section, writable+executable segment, or unresolved external
// relocation is refused fail-closed.

use std::fmt;

use target::TargetProfile;

use crate::code_placement::{
    EntryPinGuard, OsCodePlacement, OsCodePlacementError, StagedPlacementLedger,
};

/// Native container format decoded for in-memory W^X installation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NativeImageContainerFormat {
    MachO64,
    Elf64,
    Pe64,
}

/// Verified exported function entry inside a decoded flat native image.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedNativeExport {
    pub symbol: Box<str>,
    pub offset: usize,
}

/// Contiguous virtual-offset layout of an admitted, self-contained native
/// provider image ready for `OsCodePlacement` materialization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedNativeProviderImage {
    pub format: NativeImageContainerFormat,
    pub target_profile: TargetProfile,
    pub flat_image: Box<[u8]>,
    pub code_range: (usize, usize),
    pub exports: Box<[DecodedNativeExport]>,
}

impl DecodedNativeProviderImage {
    /// Look up a decoded export by its exact symbol name.
    pub fn find_export(&self, symbol: &str) -> Option<&DecodedNativeExport> {
        self.exports
            .iter()
            .find(|export| export.symbol.as_ref() == symbol)
    }
}

/// Exhaustive fail-closed errors for native container decoding and structural
/// admission checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NativeImageDecodeError {
    UnsupportedTargetProfile(TargetProfile),
    EmptyImage,
    InvalidHeader(&'static str),
    TargetMismatch,
    TruncatedTable(&'static str),
    ArithmeticOverflow(&'static str),
    OverlappingRegions(&'static str),
    ForbiddenAmbientImport(&'static str),
    ForbiddenConstructorOrTls(&'static str),
    ForbiddenWritableExecutableSegment,
    ForbiddenRelocation(&'static str),
    ForbiddenUndefinedSymbol,
    MissingCodeSegment,
    NoExports,
    DuplicateExport,
    ExportOutOfCodeRange,
    ExportMisaligned,
    InvalidExportName,
}

impl fmt::Display for NativeImageDecodeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedTargetProfile(profile) => {
                write!(
                    formatter,
                    "target profile {profile:?} has no native container decoder"
                )
            }
            Self::EmptyImage => formatter.write_str("native container image bytes are empty"),
            Self::InvalidHeader(detail) => {
                write!(formatter, "invalid native container header: {detail}")
            }
            Self::TargetMismatch => {
                formatter.write_str("native container CPU/format does not match expected target")
            }
            Self::TruncatedTable(table) => {
                write!(formatter, "truncated native container table: {table}")
            }
            Self::ArithmeticOverflow(field) => {
                write!(formatter, "native container arithmetic overflow in {field}")
            }
            Self::OverlappingRegions(detail) => {
                write!(formatter, "overlapping native container regions: {detail}")
            }
            Self::ForbiddenAmbientImport(detail) => {
                write!(
                    formatter,
                    "native container declares forbidden ambient import: {detail}"
                )
            }
            Self::ForbiddenConstructorOrTls(detail) => write!(
                formatter,
                "native container declares forbidden constructor, destructor, or TLS: {detail}"
            ),
            Self::ForbiddenWritableExecutableSegment => {
                formatter.write_str("native container declares a writable and executable segment")
            }
            Self::ForbiddenRelocation(detail) => {
                write!(
                    formatter,
                    "native container declares unsupported relocation: {detail}"
                )
            }
            Self::ForbiddenUndefinedSymbol => {
                formatter.write_str("native container declares an undefined external symbol")
            }
            Self::MissingCodeSegment => {
                formatter.write_str("native container contains no executable code segment")
            }
            Self::NoExports => {
                formatter.write_str("native container declares no exported functions")
            }
            Self::DuplicateExport => {
                formatter.write_str("native container declares duplicate export symbols")
            }
            Self::ExportOutOfCodeRange => {
                formatter.write_str("native container export offset lies outside executable code")
            }
            Self::ExportMisaligned => {
                formatter.write_str("native container export offset violates instruction alignment")
            }
            Self::InvalidExportName => {
                formatter.write_str("native container export symbol name is empty or invalid UTF-8")
            }
        }
    }
}

impl std::error::Error for NativeImageDecodeError {}

/// Errors produced when decoding, installing, or invoking an
/// `InstalledNativeImage`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NativeImageInstallError {
    Decode(NativeImageDecodeError),
    Placement(OsCodePlacementError),
    UnknownExport,
}

impl fmt::Display for NativeImageInstallError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Decode(error) => write!(formatter, "native image decode failed: {error}"),
            Self::Placement(error) => write!(formatter, "OS code placement failed: {error}"),
            Self::UnknownExport => formatter.write_str("requested export symbol was not found"),
        }
    }
}

impl std::error::Error for NativeImageInstallError {}

#[derive(Clone, Copy)]
struct TargetExpectation {
    format: NativeImageContainerFormat,
    machine_id: u32,
    instruction_alignment: usize,
}

fn target_expectation(
    expected_target: TargetProfile,
) -> Result<TargetExpectation, NativeImageDecodeError> {
    match expected_target {
        TargetProfile::MacosArm64 | TargetProfile::IosArm64 | TargetProfile::IosArm64Simulator => {
            Ok(TargetExpectation {
                format: NativeImageContainerFormat::MachO64,
                machine_id: MACHO_CPU_TYPE_ARM64,
                instruction_alignment: 4,
            })
        }
        TargetProfile::MacosX64 => Ok(TargetExpectation {
            format: NativeImageContainerFormat::MachO64,
            machine_id: MACHO_CPU_TYPE_X86_64,
            instruction_alignment: 1,
        }),
        TargetProfile::LinuxX64 => Ok(TargetExpectation {
            format: NativeImageContainerFormat::Elf64,
            machine_id: u32::from(ELF_MACHINE_X86_64),
            instruction_alignment: 1,
        }),
        TargetProfile::LinuxArm64 => Ok(TargetExpectation {
            format: NativeImageContainerFormat::Elf64,
            machine_id: u32::from(ELF_MACHINE_AARCH64),
            instruction_alignment: 4,
        }),
        TargetProfile::WindowsX64 => Ok(TargetExpectation {
            format: NativeImageContainerFormat::Pe64,
            machine_id: u32::from(PE_MACHINE_AMD64),
            instruction_alignment: 1,
        }),
        TargetProfile::WindowsArm64 => Ok(TargetExpectation {
            format: NativeImageContainerFormat::Pe64,
            machine_id: u32::from(PE_MACHINE_ARM64),
            instruction_alignment: 4,
        }),
        TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64 => Err(NativeImageDecodeError::UnsupportedTargetProfile(
            expected_target,
        )),
    }
}

/// Decode and structurally validate a self-contained Mach-O 64, ELF 64, or PE 64
/// native provider image without touching `dlopen`, `LoadLibrary`, or the
/// filesystem.
pub fn decode_self_contained_native_image(
    expected_target: TargetProfile,
    image_bytes: &[u8],
) -> Result<DecodedNativeProviderImage, NativeImageDecodeError> {
    if image_bytes.is_empty() {
        return Err(NativeImageDecodeError::EmptyImage);
    }
    let expectation = target_expectation(expected_target)?;
    match expectation.format {
        NativeImageContainerFormat::MachO64 => {
            decode_macho64(expected_target, expectation, image_bytes)
        }
        NativeImageContainerFormat::Elf64 => {
            decode_elf64(expected_target, expectation, image_bytes)
        }
        NativeImageContainerFormat::Pe64 => decode_pe64(expected_target, expectation, image_bytes),
    }
}

/// Single argument marshaled across a verified self-contained native provider
/// export in the export's exact declared parameter order.
///
/// Borrowed byte slices (`@[u8]` / `@mutable [u8]`) are passed by pointer to a
/// 16-byte, 8-byte-aligned `{ pointer: u64, length: u64 }` view descriptor
/// matching Omega's `ForeignExportInboundSpec::Plain` ABI.
pub enum NativeExportArg<'bytes> {
    Scalar(u64),
    SharedBytes(&'bytes [u8]),
    MutableBytes(&'bytes mut [u8]),
}

/// Decoded native provider container installed into a live W^X
/// `OsCodePlacement`.
#[derive(Debug)]
pub struct InstalledNativeImage {
    decoded: DecodedNativeProviderImage,
    placement: OsCodePlacement,
}

impl InstalledNativeImage {
    /// Decode `image_bytes` for `expected_target`, compute the final-bytes
    /// BLAKE3 commitment, and drive the full linear `OsCodePlacement` lifecycle
    /// (`allocate_writable -> materialize -> freeze -> validate_frozen_bytes ->
    /// install`).
    pub fn install_from_container(
        expected_target: TargetProfile,
        image_bytes: &[u8],
        ledger: StagedPlacementLedger,
    ) -> Result<Self, NativeImageInstallError> {
        let decoded = decode_self_contained_native_image(expected_target, image_bytes)
            .map_err(NativeImageInstallError::Decode)?;
        let expected_digest = *::wire::crypto::blake3::hash(&decoded.flat_image).as_bytes();
        let writable = OsCodePlacement::allocate_writable(decoded.flat_image.len(), ledger)
            .map_err(NativeImageInstallError::Placement)?;
        let materialized = writable
            .materialize(&decoded.flat_image)
            .map_err(|(_, error)| NativeImageInstallError::Placement(error))?;
        let frozen = materialized
            .freeze()
            .map_err(|(_, error)| NativeImageInstallError::Placement(error))?;
        let validated = frozen
            .validate_frozen_bytes(expected_digest)
            .map_err(|(_, error)| NativeImageInstallError::Placement(error))?;
        let installed = validated
            .install()
            .map_err(|(_, error)| NativeImageInstallError::Placement(error))?;
        Ok(Self {
            decoded,
            placement: installed,
        })
    }

    pub const fn decoded(&self) -> &DecodedNativeProviderImage {
        &self.decoded
    }

    pub const fn placement(&self) -> &OsCodePlacement {
        &self.placement
    }

    pub fn placement_mut(&mut self) -> &mut OsCodePlacement {
        &mut self.placement
    }

    pub fn export_offset(&self, symbol: &str) -> Result<usize, NativeImageInstallError> {
        self.decoded
            .find_export(symbol)
            .map(|export| export.offset)
            .ok_or(NativeImageInstallError::UnknownExport)
    }

    pub fn pin_entry(&mut self) -> Result<EntryPinGuard, OsCodePlacementError> {
        self.placement.pin_entry()
    }

    pub fn invoke_export_u64_0(&mut self, symbol: &str) -> Result<u64, NativeImageInstallError> {
        let entry_offset = self.export_offset(symbol)?;
        self.placement
            .invoke_u64_0(entry_offset)
            .map_err(NativeImageInstallError::Placement)
    }

    pub fn invoke_export_u64_1(
        &mut self,
        symbol: &str,
        argument_0: u64,
    ) -> Result<u64, NativeImageInstallError> {
        let entry_offset = self.export_offset(symbol)?;
        self.placement
            .invoke_u64_1(entry_offset, argument_0)
            .map_err(NativeImageInstallError::Placement)
    }

    pub fn invoke_export_u64_2(
        &mut self,
        symbol: &str,
        argument_0: u64,
        argument_1: u64,
    ) -> Result<u64, NativeImageInstallError> {
        let entry_offset = self.export_offset(symbol)?;
        self.placement
            .invoke_u64_2(entry_offset, argument_0, argument_1)
            .map_err(NativeImageInstallError::Placement)
    }

    pub fn invoke_export_u64_3(
        &mut self,
        symbol: &str,
        argument_0: u64,
        argument_1: u64,
        argument_2: u64,
    ) -> Result<u64, NativeImageInstallError> {
        let entry_offset = self.export_offset(symbol)?;
        self.placement
            .invoke_u64_3(entry_offset, argument_0, argument_1, argument_2)
            .map_err(NativeImageInstallError::Placement)
    }

    pub fn invoke_export_u64_4(
        &mut self,
        symbol: &str,
        argument_0: u64,
        argument_1: u64,
        argument_2: u64,
        argument_3: u64,
    ) -> Result<u64, NativeImageInstallError> {
        let entry_offset = self.export_offset(symbol)?;
        self.placement
            .invoke_u64_4(entry_offset, argument_0, argument_1, argument_2, argument_3)
            .map_err(NativeImageInstallError::Placement)
    }

    pub fn invoke_export_ptr_args(
        &mut self,
        symbol: &str,
        arguments: &[u64],
    ) -> Result<u64, NativeImageInstallError> {
        let entry_offset = self.export_offset(symbol)?;
        self.placement
            .invoke_ptr_args(entry_offset, arguments)
            .map_err(NativeImageInstallError::Placement)
    }

    /// Invoke a verified native export with arguments in the export's exact
    /// declared parameter order (`machine.parameter_order`).
    ///
    /// Matches Omega's `ForeignExportInboundSpec::Plain` native entry bridge
    /// (`driver/image/object_emission.rs`), where each scalar occupies one
    /// register slot and each borrowed byte slice (`@[u8]` / `@mutable [u8]`)
    /// occupies one register slot carrying a pointer to a 16-byte,
    /// 8-byte-aligned `{ pointer: u64, length: u64 }` view descriptor.
    pub fn invoke_export_args(
        &mut self,
        symbol: &str,
        arguments: &mut [NativeExportArg<'_>],
    ) -> Result<u64, NativeImageInstallError> {
        #[repr(C, align(8))]
        #[derive(Clone, Copy)]
        struct NativeByteSliceDescriptor {
            pointer: u64,
            length: u64,
        }

        if arguments.len() > 6 {
            return Err(NativeImageInstallError::Placement(
                OsCodePlacementError::UnsupportedArgumentCount(arguments.len()),
            ));
        }

        let mut descriptors = [NativeByteSliceDescriptor {
            pointer: 0,
            length: 0,
        }; 6];
        let mut raw_arguments = [0u64; 6];
        for (slot_index, argument) in arguments.iter_mut().enumerate() {
            match argument {
                NativeExportArg::Scalar(raw_value) => {
                    raw_arguments[slot_index] = *raw_value;
                }
                NativeExportArg::SharedBytes(bytes) => {
                    descriptors[slot_index] = NativeByteSliceDescriptor {
                        pointer: bytes.as_ptr() as usize as u64,
                        length: bytes.len() as u64,
                    };
                    raw_arguments[slot_index] =
                        (&raw const descriptors[slot_index]) as usize as u64;
                }
                NativeExportArg::MutableBytes(bytes) => {
                    descriptors[slot_index] = NativeByteSliceDescriptor {
                        pointer: bytes.as_mut_ptr() as usize as u64,
                        length: bytes.len() as u64,
                    };
                    raw_arguments[slot_index] =
                        (&raw const descriptors[slot_index]) as usize as u64;
                }
            }
        }

        let entry_offset = self.export_offset(symbol)?;
        self.placement
            .invoke_ptr_args(entry_offset, &raw_arguments[..arguments.len()])
            .map_err(NativeImageInstallError::Placement)
    }

    /// Retire the underlying `OsCodePlacement` back to writable custody (or
    /// quarantine it on incomplete drain / active entry pins).
    pub fn retire(
        self,
        quiescent: bool,
        execute_removed: bool,
        write_restored: bool,
        provider_completed: bool,
    ) -> Result<OsCodePlacement, (Self, OsCodePlacementError)> {
        let Self { decoded, placement } = self;
        match placement.retire(
            quiescent,
            execute_removed,
            write_restored,
            provider_completed,
        ) {
            Ok(writable_placement) => Ok(writable_placement),
            Err((quarantined_placement, error)) => Err((
                Self {
                    decoded,
                    placement: quarantined_placement,
                },
                error,
            )),
        }
    }
}

// --- Common bounded byte readers & validation helpers ---

fn slice_range<'a>(
    bytes: &'a [u8],
    offset: usize,
    length: usize,
    table: &'static str,
) -> Result<&'a [u8], NativeImageDecodeError> {
    let end = offset
        .checked_add(length)
        .ok_or(NativeImageDecodeError::ArithmeticOverflow(table))?;
    bytes
        .get(offset..end)
        .ok_or(NativeImageDecodeError::TruncatedTable(table))
}

fn read_u16_le(
    bytes: &[u8],
    offset: usize,
    table: &'static str,
) -> Result<u16, NativeImageDecodeError> {
    let raw = slice_range(bytes, offset, 2, table)?;
    Ok(u16::from_le_bytes([raw[0], raw[1]]))
}

fn read_u32_le(
    bytes: &[u8],
    offset: usize,
    table: &'static str,
) -> Result<u32, NativeImageDecodeError> {
    let raw = slice_range(bytes, offset, 4, table)?;
    Ok(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))
}

fn read_u64_le(
    bytes: &[u8],
    offset: usize,
    table: &'static str,
) -> Result<u64, NativeImageDecodeError> {
    let raw = slice_range(bytes, offset, 8, table)?;
    Ok(u64::from_le_bytes([
        raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
    ]))
}

fn read_c_string<'a>(
    table_bytes: &'a [u8],
    offset: usize,
    table: &'static str,
) -> Result<&'a str, NativeImageDecodeError> {
    if offset >= table_bytes.len() {
        return Err(NativeImageDecodeError::TruncatedTable(table));
    }
    let tail = &table_bytes[offset..];
    let nul_position = tail
        .iter()
        .position(|&byte| byte == 0)
        .ok_or(NativeImageDecodeError::TruncatedTable(table))?;
    let name_bytes = &tail[..nul_position];
    if name_bytes.is_empty() {
        return Err(NativeImageDecodeError::InvalidExportName);
    }
    std::str::from_utf8(name_bytes).map_err(|_| NativeImageDecodeError::InvalidExportName)
}

fn fixed_ascii_name(raw: &[u8]) -> &[u8] {
    match raw.iter().position(|&byte| byte == 0) {
        Some(end) => &raw[..end],
        None => raw,
    }
}

fn finalize_exports(
    mut raw_exports: Vec<DecodedNativeExport>,
    code_range: (usize, usize),
    instruction_alignment: usize,
) -> Result<Box<[DecodedNativeExport]>, NativeImageDecodeError> {
    if raw_exports.is_empty() {
        return Err(NativeImageDecodeError::NoExports);
    }
    raw_exports.sort_unstable_by(|left, right| left.symbol.cmp(&right.symbol));
    for pair in raw_exports.windows(2) {
        if pair[0].symbol == pair[1].symbol {
            return Err(NativeImageDecodeError::DuplicateExport);
        }
    }
    let (code_start, code_end) = code_range;
    for export in &raw_exports {
        if export.symbol.is_empty() {
            return Err(NativeImageDecodeError::InvalidExportName);
        }
        if export.offset < code_start || export.offset >= code_end {
            return Err(NativeImageDecodeError::ExportOutOfCodeRange);
        }
        if !export.offset.is_multiple_of(instruction_alignment) {
            return Err(NativeImageDecodeError::ExportMisaligned);
        }
    }
    Ok(raw_exports.into_boxed_slice())
}

fn check_non_overlapping_ranges(
    ranges: &mut [(usize, usize)],
    detail: &'static str,
) -> Result<(), NativeImageDecodeError> {
    ranges.sort_unstable();
    for pair in ranges.windows(2) {
        if pair[0].1 > pair[1].0 {
            return Err(NativeImageDecodeError::OverlappingRegions(detail));
        }
    }
    Ok(())
}

// --- Mach-O 64 decoder ---

const MACHO_MAGIC_64: u32 = 0xfeed_facf;
const MACHO_CPU_TYPE_X86_64: u32 = 0x0100_0007;
const MACHO_CPU_TYPE_ARM64: u32 = 0x0100_000c;
const MACHO_FILETYPE_DYLIB: u32 = 6;
const MACHO_FILETYPE_BUNDLE: u32 = 8;

const MACHO_LC_SYMTAB: u32 = 0x02;
const MACHO_LC_UNIXTHREAD: u32 = 0x05;
const MACHO_LC_DYSYMTAB: u32 = 0x0b;
const MACHO_LC_LOAD_DYLIB: u32 = 0x0c;
const MACHO_LC_ID_DYLIB: u32 = 0x0d;
const MACHO_LC_LOAD_DYLINKER: u32 = 0x0e;
const MACHO_LC_ROUTINES: u32 = 0x11;
const MACHO_LC_LOAD_WEAK_DYLIB: u32 = 0x8000_0018;
const MACHO_LC_SEGMENT_64: u32 = 0x19;
const MACHO_LC_ROUTINES_64: u32 = 0x1a;
const MACHO_LC_UUID: u32 = 0x1b;
const MACHO_LC_RPATH: u32 = 0x8000_001c;
const MACHO_LC_CODE_SIGNATURE: u32 = 0x1d;
const MACHO_LC_REEXPORT_DYLIB: u32 = 0x8000_001f;
const MACHO_LC_LAZY_LOAD_DYLIB: u32 = 0x20;
const MACHO_LC_DYLD_INFO: u32 = 0x22;
const MACHO_LC_DYLD_INFO_ONLY: u32 = 0x8000_0022;
const MACHO_LC_LOAD_UPWARD_DYLIB: u32 = 0x8000_0023;
const MACHO_LC_VERSION_MIN_MACOSX: u32 = 0x24;
const MACHO_LC_FUNCTION_STARTS: u32 = 0x26;
const MACHO_LC_MAIN: u32 = 0x8000_0028;
const MACHO_LC_DATA_IN_CODE: u32 = 0x29;
const MACHO_LC_SOURCE_VERSION: u32 = 0x2a;
const MACHO_LC_DYLIB_CODE_SIGN_DRS: u32 = 0x2b;
const MACHO_LC_BUILD_VERSION: u32 = 0x32;
const MACHO_LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;
const MACHO_LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;

const MACHO_VM_PROT_READ: u32 = 1;
const MACHO_VM_PROT_WRITE: u32 = 2;
const MACHO_VM_PROT_EXECUTE: u32 = 4;

const MACHO_SECTION_TYPE_MASK: u32 = 0xff;
const MACHO_S_MOD_INIT_FUNC_POINTERS: u32 = 0x09;
const MACHO_S_MOD_TERM_FUNC_POINTERS: u32 = 0x0a;
const MACHO_S_THREAD_LOCAL_REGULAR: u32 = 0x11;
const MACHO_S_THREAD_LOCAL_ZEROFILL: u32 = 0x12;
const MACHO_S_THREAD_LOCAL_VARIABLES: u32 = 0x13;
const MACHO_S_THREAD_LOCAL_VARIABLE_POINTERS: u32 = 0x14;
const MACHO_S_THREAD_LOCAL_INIT_FUNCTION_POINTERS: u32 = 0x15;
const MACHO_S_INIT_FUNC_OFFSETS: u32 = 0x16;

struct MachoSegmentRecord {
    vmaddr: u64,
    vmsize: u64,
    fileoff: usize,
    filesize: usize,
    is_text: bool,
}

#[derive(Clone, Copy)]
struct MachoSymtabRecord {
    symoff: usize,
    nsyms: usize,
    stroff: usize,
    strsize: usize,
}

fn decode_macho64(
    expected_target: TargetProfile,
    expectation: TargetExpectation,
    image_bytes: &[u8],
) -> Result<DecodedNativeProviderImage, NativeImageDecodeError> {
    if image_bytes.len() < 32 {
        return Err(NativeImageDecodeError::TruncatedTable("mach_header_64"));
    }
    let magic = read_u32_le(image_bytes, 0, "mach_header_64")?;
    if magic != MACHO_MAGIC_64 {
        return Err(NativeImageDecodeError::TargetMismatch);
    }
    let cpu_type = read_u32_le(image_bytes, 4, "mach_header_64")?;
    if cpu_type != expectation.machine_id {
        return Err(NativeImageDecodeError::TargetMismatch);
    }
    let file_type = read_u32_le(image_bytes, 12, "mach_header_64")?;
    if file_type != MACHO_FILETYPE_DYLIB && file_type != MACHO_FILETYPE_BUNDLE {
        return Err(NativeImageDecodeError::InvalidHeader(
            "Mach-O container must be MH_DYLIB or MH_BUNDLE",
        ));
    }
    let command_count = read_u32_le(image_bytes, 16, "mach_header_64")? as usize;
    let commands_size = read_u32_le(image_bytes, 20, "mach_header_64")? as usize;
    let commands_bytes = slice_range(image_bytes, 32, commands_size, "Mach-O load commands")?;

    let mut loadable_segments: Vec<MachoSegmentRecord> = Vec::new();
    let mut text_segment_vmaddr: Option<u64> = None;
    let mut text_section_bounds: Option<(u64, u64)> = None;
    let mut export_trie_range: Option<(usize, usize)> = None;
    let mut dyld_info_export_range: Option<(usize, usize)> = None;
    let mut symtab_record: Option<MachoSymtabRecord> = None;
    let mut seen_darwin_dyld_anchor = false;

    let mut command_cursor = 0usize;
    for _ in 0..command_count {
        let command_id = read_u32_le(commands_bytes, command_cursor, "load_command")?;
        let command_size =
            read_u32_le(commands_bytes, command_cursor + 4, "load_command")? as usize;
        if command_size < 8 || !command_size.is_multiple_of(8) {
            return Err(NativeImageDecodeError::InvalidHeader(
                "Mach-O load command has invalid size or alignment",
            ));
        }
        let command = slice_range(
            commands_bytes,
            command_cursor,
            command_size,
            "Mach-O load command",
        )?;
        match command_id {
            MACHO_LC_LOAD_DYLIB => {
                // Apple's `dyld` requires Mach-O binaries emitted by `image-macho`
                // to carry a single unreferenced `/usr/lib/libSystem.B.dylib`
                // structural anchor even when there are zero imports. Allow at
                // most one such unreferenced anchor (binds, undefined symbols,
                // and relocations remain strictly forbidden) and reject every
                // other `LC_LOAD_DYLIB`.
                if command_size < 24 || seen_darwin_dyld_anchor {
                    return Err(NativeImageDecodeError::ForbiddenAmbientImport(
                        "Mach-O LC_LOAD_DYLIB",
                    ));
                }
                let name_offset = read_u32_le(command, 8, "dylib_command")? as usize;
                if name_offset < 24 || name_offset >= command_size {
                    return Err(NativeImageDecodeError::ForbiddenAmbientImport(
                        "malformed Mach-O LC_LOAD_DYLIB",
                    ));
                }
                let install_name = read_c_string(command, name_offset, "LC_LOAD_DYLIB name")?;
                if install_name != "/usr/lib/libSystem.B.dylib" {
                    return Err(NativeImageDecodeError::ForbiddenAmbientImport(
                        "Mach-O LC_LOAD_DYLIB",
                    ));
                }
                seen_darwin_dyld_anchor = true;
            }
            MACHO_LC_LOAD_WEAK_DYLIB
            | MACHO_LC_REEXPORT_DYLIB
            | MACHO_LC_LAZY_LOAD_DYLIB
            | MACHO_LC_LOAD_UPWARD_DYLIB
            | MACHO_LC_LOAD_DYLINKER
            | MACHO_LC_RPATH => {
                return Err(NativeImageDecodeError::ForbiddenAmbientImport(
                    "Mach-O dylib/dylinker/rpath load command",
                ));
            }
            MACHO_LC_ROUTINES | MACHO_LC_ROUTINES_64 | MACHO_LC_MAIN | MACHO_LC_UNIXTHREAD => {
                return Err(NativeImageDecodeError::ForbiddenConstructorOrTls(
                    "Mach-O initializer or entry-point load command",
                ));
            }
            MACHO_LC_DYLD_CHAINED_FIXUPS => {
                return Err(NativeImageDecodeError::ForbiddenRelocation(
                    "Mach-O LC_DYLD_CHAINED_FIXUPS",
                ));
            }
            MACHO_LC_DYLD_INFO | MACHO_LC_DYLD_INFO_ONLY => {
                if command_size != 48 {
                    return Err(NativeImageDecodeError::InvalidHeader(
                        "malformed LC_DYLD_INFO_ONLY",
                    ));
                }
                let rebase_size = read_u32_le(command, 12, "dyld_info_command")?;
                let bind_size = read_u32_le(command, 20, "dyld_info_command")?;
                let weak_bind_size = read_u32_le(command, 28, "dyld_info_command")?;
                let lazy_bind_size = read_u32_le(command, 36, "dyld_info_command")?;
                let export_offset = read_u32_le(command, 40, "dyld_info_command")? as usize;
                let export_size = read_u32_le(command, 44, "dyld_info_command")? as usize;
                if bind_size != 0 || weak_bind_size != 0 || lazy_bind_size != 0 {
                    return Err(NativeImageDecodeError::ForbiddenAmbientImport(
                        "Mach-O dyld bind stream",
                    ));
                }
                if rebase_size != 0 {
                    return Err(NativeImageDecodeError::ForbiddenRelocation(
                        "Mach-O dyld rebase stream",
                    ));
                }
                if export_size != 0 {
                    dyld_info_export_range = Some((export_offset, export_size));
                }
            }
            MACHO_LC_DYLD_EXPORTS_TRIE => {
                if command_size != 16 {
                    return Err(NativeImageDecodeError::InvalidHeader(
                        "malformed LC_DYLD_EXPORTS_TRIE",
                    ));
                }
                let data_offset = read_u32_le(command, 8, "linkedit_data_command")? as usize;
                let data_size = read_u32_le(command, 12, "linkedit_data_command")? as usize;
                if data_size != 0
                    && export_trie_range
                        .replace((data_offset, data_size))
                        .is_some()
                {
                    return Err(NativeImageDecodeError::InvalidHeader(
                        "duplicate LC_DYLD_EXPORTS_TRIE",
                    ));
                }
            }
            MACHO_LC_SYMTAB => {
                if command_size != 24 {
                    return Err(NativeImageDecodeError::InvalidHeader("malformed LC_SYMTAB"));
                }
                let record = MachoSymtabRecord {
                    symoff: read_u32_le(command, 8, "symtab_command")? as usize,
                    nsyms: read_u32_le(command, 12, "symtab_command")? as usize,
                    stroff: read_u32_le(command, 16, "symtab_command")? as usize,
                    strsize: read_u32_le(command, 20, "symtab_command")? as usize,
                };
                if symtab_record.replace(record).is_some() {
                    return Err(NativeImageDecodeError::InvalidHeader("duplicate LC_SYMTAB"));
                }
            }
            MACHO_LC_DYSYMTAB => {
                if command_size != 80 {
                    return Err(NativeImageDecodeError::InvalidHeader(
                        "malformed LC_DYSYMTAB",
                    ));
                }
                let undefined_symbol_count = read_u32_le(command, 28, "dysymtab_command")?;
                let external_reloc_count = read_u32_le(command, 68, "dysymtab_command")?;
                let local_reloc_count = read_u32_le(command, 76, "dysymtab_command")?;
                if undefined_symbol_count != 0 {
                    return Err(NativeImageDecodeError::ForbiddenUndefinedSymbol);
                }
                if external_reloc_count != 0 || local_reloc_count != 0 {
                    return Err(NativeImageDecodeError::ForbiddenRelocation(
                        "Mach-O dysymtab relocations",
                    ));
                }
            }
            MACHO_LC_SEGMENT_64 => {
                if command_size < 72 {
                    return Err(NativeImageDecodeError::InvalidHeader(
                        "truncated LC_SEGMENT_64",
                    ));
                }
                let segment_name = fixed_ascii_name(&command[8..24]);
                let vmaddr = read_u64_le(command, 24, "segment_command_64")?;
                let vmsize = read_u64_le(command, 32, "segment_command_64")?;
                let fileoff_u64 = read_u64_le(command, 40, "segment_command_64")?;
                let filesize_u64 = read_u64_le(command, 48, "segment_command_64")?;
                let maxprot = read_u32_le(command, 56, "segment_command_64")?;
                let initprot = read_u32_le(command, 60, "segment_command_64")?;
                let section_count = read_u32_le(command, 64, "segment_command_64")? as usize;

                let expected_command_size = section_count
                    .checked_mul(80)
                    .and_then(|bytes| bytes.checked_add(72))
                    .ok_or(NativeImageDecodeError::ArithmeticOverflow(
                        "Mach-O segment section table",
                    ))?;
                if command_size != expected_command_size {
                    return Err(NativeImageDecodeError::InvalidHeader(
                        "Mach-O segment size disagrees with section count",
                    ));
                }
                let init_wx = (initprot & MACHO_VM_PROT_WRITE) != 0
                    && (initprot & MACHO_VM_PROT_EXECUTE) != 0;
                let max_wx =
                    (maxprot & MACHO_VM_PROT_WRITE) != 0 && (maxprot & MACHO_VM_PROT_EXECUTE) != 0;
                if init_wx || max_wx {
                    return Err(NativeImageDecodeError::ForbiddenWritableExecutableSegment);
                }
                if filesize_u64 > vmsize {
                    return Err(NativeImageDecodeError::InvalidHeader(
                        "Mach-O segment filesize exceeds vmsize",
                    ));
                }
                let fileoff = usize::try_from(fileoff_u64)
                    .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("segment fileoff"))?;
                let filesize = usize::try_from(filesize_u64)
                    .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("segment filesize"))?;
                let _ = slice_range(image_bytes, fileoff, filesize, "Mach-O segment data")?;

                for section_index in 0..section_count {
                    let section_start = 72 + section_index * 80;
                    let section = &command[section_start..section_start + 80];
                    let section_name = fixed_ascii_name(&section[0..16]);
                    let section_addr = read_u64_le(section, 32, "section_64")?;
                    let section_size = read_u64_le(section, 40, "section_64")?;
                    let section_offset = read_u32_le(section, 48, "section_64")? as usize;
                    let relocation_count = read_u32_le(section, 60, "section_64")?;
                    let section_flags = read_u32_le(section, 64, "section_64")?;
                    if relocation_count != 0 {
                        return Err(NativeImageDecodeError::ForbiddenRelocation(
                            "Mach-O section relocations",
                        ));
                    }
                    let section_type = section_flags & MACHO_SECTION_TYPE_MASK;
                    if matches!(
                        section_type,
                        MACHO_S_MOD_INIT_FUNC_POINTERS
                            | MACHO_S_MOD_TERM_FUNC_POINTERS
                            | MACHO_S_INIT_FUNC_OFFSETS
                            | MACHO_S_THREAD_LOCAL_REGULAR
                            | MACHO_S_THREAD_LOCAL_ZEROFILL
                            | MACHO_S_THREAD_LOCAL_VARIABLES
                            | MACHO_S_THREAD_LOCAL_VARIABLE_POINTERS
                            | MACHO_S_THREAD_LOCAL_INIT_FUNCTION_POINTERS
                    ) || matches!(
                        section_name,
                        b"__mod_init_func"
                            | b"__mod_term_func"
                            | b"__thread_vars"
                            | b"__thread_data"
                            | b"__thread_bss"
                    ) {
                        return Err(NativeImageDecodeError::ForbiddenConstructorOrTls(
                            "Mach-O constructor, destructor, or TLS section",
                        ));
                    }
                    let section_end = section_addr
                        .checked_add(section_size)
                        .ok_or(NativeImageDecodeError::ArithmeticOverflow("section end"))?;
                    let segment_end = vmaddr
                        .checked_add(vmsize)
                        .ok_or(NativeImageDecodeError::ArithmeticOverflow("segment end"))?;
                    if section_addr < vmaddr || section_end > segment_end {
                        return Err(NativeImageDecodeError::InvalidHeader(
                            "Mach-O section lies outside its segment",
                        ));
                    }
                    if section_name == b"__text" && segment_name == b"__TEXT" {
                        let section_size_usize = usize::try_from(section_size).map_err(|_| {
                            NativeImageDecodeError::ArithmeticOverflow("__text size")
                        })?;
                        let _ = slice_range(
                            image_bytes,
                            section_offset,
                            section_size_usize,
                            "__text section",
                        )?;
                        if text_section_bounds
                            .replace((section_addr, section_size))
                            .is_some()
                        {
                            return Err(NativeImageDecodeError::InvalidHeader(
                                "duplicate __TEXT,__text section",
                            ));
                        }
                    }
                }

                if segment_name == b"__LINKEDIT" {
                    // Metadata-only segment; never mapped into executable flat image.
                } else if segment_name == b"__PAGEZERO" {
                    return Err(NativeImageDecodeError::InvalidHeader(
                        "shared Mach-O image must not include __PAGEZERO",
                    ));
                } else {
                    let is_text = segment_name == b"__TEXT";
                    if is_text {
                        if (initprot & (MACHO_VM_PROT_READ | MACHO_VM_PROT_EXECUTE))
                            != (MACHO_VM_PROT_READ | MACHO_VM_PROT_EXECUTE)
                        {
                            return Err(NativeImageDecodeError::InvalidHeader(
                                "__TEXT segment lacks R-X permissions",
                            ));
                        }
                        if text_segment_vmaddr.replace(vmaddr).is_some() {
                            return Err(NativeImageDecodeError::InvalidHeader(
                                "duplicate __TEXT segment",
                            ));
                        }
                    }
                    loadable_segments.push(MachoSegmentRecord {
                        vmaddr,
                        vmsize,
                        fileoff,
                        filesize,
                        is_text,
                    });
                }
            }
            MACHO_LC_ID_DYLIB
            | MACHO_LC_UUID
            | MACHO_LC_BUILD_VERSION
            | MACHO_LC_VERSION_MIN_MACOSX
            | MACHO_LC_SOURCE_VERSION
            | MACHO_LC_CODE_SIGNATURE
            | MACHO_LC_FUNCTION_STARTS
            | MACHO_LC_DATA_IN_CODE
            | MACHO_LC_DYLIB_CODE_SIGN_DRS => {}
            _ => {
                return Err(NativeImageDecodeError::InvalidHeader(
                    "unsupported Mach-O load command",
                ));
            }
        }
        command_cursor = command_cursor.checked_add(command_size).ok_or(
            NativeImageDecodeError::ArithmeticOverflow("load command cursor"),
        )?;
    }
    if command_cursor != commands_size {
        return Err(NativeImageDecodeError::InvalidHeader(
            "trailing bytes in Mach-O load commands",
        ));
    }

    let base_vmaddr = text_segment_vmaddr.ok_or(NativeImageDecodeError::MissingCodeSegment)?;
    let (text_addr, text_size) =
        text_section_bounds.ok_or(NativeImageDecodeError::MissingCodeSegment)?;
    if text_size == 0 {
        return Err(NativeImageDecodeError::MissingCodeSegment);
    }

    let mut virtual_ranges: Vec<(usize, usize)> = Vec::with_capacity(loadable_segments.len());
    let mut flat_image_size = 0usize;
    for segment in &loadable_segments {
        if segment.vmaddr < base_vmaddr {
            return Err(NativeImageDecodeError::InvalidHeader(
                "Mach-O segment precedes __TEXT base address",
            ));
        }
        let relative_start = usize::try_from(segment.vmaddr - base_vmaddr)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("segment relative start"))?;
        let segment_span = usize::try_from(segment.vmsize)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("segment vmsize"))?;
        let relative_end = relative_start.checked_add(segment_span).ok_or(
            NativeImageDecodeError::ArithmeticOverflow("segment relative end"),
        )?;
        let file_end = relative_start.checked_add(segment.filesize).ok_or(
            NativeImageDecodeError::ArithmeticOverflow("segment file copy end"),
        )?;
        if file_end > relative_end {
            return Err(NativeImageDecodeError::InvalidHeader(
                "Mach-O segment file copy exceeds virtual span",
            ));
        }
        virtual_ranges.push((relative_start, relative_end));
        let effective_end = if segment.is_text && loadable_segments.len() == 1 {
            file_end
        } else {
            relative_end
        };
        flat_image_size = flat_image_size.max(effective_end);
    }
    check_non_overlapping_ranges(&mut virtual_ranges, "Mach-O segments")?;

    let mut flat_image = vec![0u8; flat_image_size];
    for segment in &loadable_segments {
        let relative_start = (segment.vmaddr - base_vmaddr) as usize;
        let source = slice_range(
            image_bytes,
            segment.fileoff,
            segment.filesize,
            "Mach-O segment bytes",
        )?;
        flat_image[relative_start..relative_start + segment.filesize].copy_from_slice(source);
    }

    let code_start = usize::try_from(text_addr - base_vmaddr)
        .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("__text relative start"))?;
    let code_end = code_start
        .checked_add(
            usize::try_from(text_size)
                .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("__text size"))?,
        )
        .ok_or(NativeImageDecodeError::ArithmeticOverflow(
            "__text relative end",
        ))?;
    if code_end > flat_image.len() {
        return Err(NativeImageDecodeError::TruncatedTable("__text flat bounds"));
    }

    // Validate LC_SYMTAB (rejecting any N_UNDF external symbols) and collect
    // N_EXT | N_SECT definitions as fallback if no export trie is present.
    let mut symtab_exports: Vec<DecodedNativeExport> = Vec::new();
    if let Some(symtab) = symtab_record
        && symtab.nsyms > 0
    {
        let symtab_byte_len = symtab
            .nsyms
            .checked_mul(16)
            .ok_or(NativeImageDecodeError::ArithmeticOverflow("nlist_64 table"))?;
        let symtab_bytes = slice_range(image_bytes, symtab.symoff, symtab_byte_len, "LC_SYMTAB")?;
        let strtab_bytes =
            slice_range(image_bytes, symtab.stroff, symtab.strsize, "Mach-O strtab")?;
        for symbol_index in 0..symtab.nsyms {
            let entry_offset = symbol_index * 16;
            let strx = read_u32_le(symtab_bytes, entry_offset, "nlist_64")? as usize;
            let n_type = symtab_bytes[entry_offset + 4];
            let n_value = read_u64_le(symtab_bytes, entry_offset + 8, "nlist_64")?;
            // Skip debug stab symbols.
            if (n_type & 0xe0) != 0 {
                continue;
            }
            let symbol_kind = n_type & 0x0e;
            let is_external = (n_type & 0x01) != 0;
            if symbol_kind == 0x00 {
                return Err(NativeImageDecodeError::ForbiddenUndefinedSymbol);
            }
            if is_external && symbol_kind == 0x0e {
                if n_value < base_vmaddr {
                    return Err(NativeImageDecodeError::ExportOutOfCodeRange);
                }
                let relative_offset = usize::try_from(n_value - base_vmaddr)
                    .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("n_value"))?;
                let name = read_c_string(strtab_bytes, strx, "Mach-O strtab")?;
                symtab_exports.push(DecodedNativeExport {
                    symbol: name.into(),
                    offset: relative_offset,
                });
            }
        }
    }

    let raw_exports = if let Some((trie_offset, trie_size)) =
        export_trie_range.or(dyld_info_export_range)
    {
        let trie_bytes = slice_range(image_bytes, trie_offset, trie_size, "Mach-O export trie")?;
        decode_macho_export_trie(trie_bytes)?
    } else {
        symtab_exports
    };

    let exports = finalize_exports(
        raw_exports,
        (code_start, code_end),
        expectation.instruction_alignment,
    )?;

    Ok(DecodedNativeProviderImage {
        format: NativeImageContainerFormat::MachO64,
        target_profile: expected_target,
        flat_image: flat_image.into_boxed_slice(),
        code_range: (code_start, code_end),
        exports,
    })
}

fn read_uleb128(bytes: &[u8], cursor: &mut usize) -> Result<u64, NativeImageDecodeError> {
    let mut value = 0u64;
    for shift in (0..70).step_by(7) {
        let byte = *bytes
            .get(*cursor)
            .ok_or(NativeImageDecodeError::TruncatedTable(
                "Mach-O export trie ULEB128",
            ))?;
        *cursor += 1;
        if shift == 63 && (byte & 0x7e) != 0 {
            return Err(NativeImageDecodeError::ArithmeticOverflow("ULEB128"));
        }
        value |= u64::from(byte & 0x7f) << shift;
        if (byte & 0x80) == 0 {
            return Ok(value);
        }
    }
    Err(NativeImageDecodeError::ArithmeticOverflow("ULEB128"))
}

struct ExportTrieFrame {
    node_offset: usize,
    edge_start: usize,
    edge_end: usize,
    parent_prefix_len: usize,
}

fn decode_macho_export_trie(
    trie_bytes: &[u8],
) -> Result<Vec<DecodedNativeExport>, NativeImageDecodeError> {
    if trie_bytes.is_empty() {
        return Err(NativeImageDecodeError::TruncatedTable("Mach-O export trie"));
    }
    let mut visited_words = vec![0u64; trie_bytes.len().div_ceil(64)];
    let mut pending = vec![ExportTrieFrame {
        node_offset: 0,
        edge_start: 0,
        edge_end: 0,
        parent_prefix_len: 0,
    }];
    let mut prefix: Vec<u8> = Vec::new();
    let mut exports: Vec<DecodedNativeExport> = Vec::new();

    while let Some(frame) = pending.pop() {
        if frame.node_offset >= trie_bytes.len() {
            return Err(NativeImageDecodeError::TruncatedTable(
                "Mach-O export trie child offset",
            ));
        }
        let word = &mut visited_words[frame.node_offset >> 6];
        let bit = 1u64 << (frame.node_offset & 63);
        if (*word & bit) != 0 {
            return Err(NativeImageDecodeError::InvalidHeader(
                "cycle in Mach-O export trie",
            ));
        }
        *word |= bit;

        prefix.truncate(frame.parent_prefix_len);
        prefix.extend_from_slice(&trie_bytes[frame.edge_start..frame.edge_end]);
        let current_prefix_len = prefix.len();

        let mut cursor = frame.node_offset;
        let terminal_size = usize::try_from(read_uleb128(trie_bytes, &mut cursor)?)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("export terminal size"))?;
        let terminal_end = cursor
            .checked_add(terminal_size)
            .filter(|&end| end <= trie_bytes.len())
            .ok_or(NativeImageDecodeError::TruncatedTable(
                "Mach-O export trie terminal",
            ))?;
        if terminal_size != 0 {
            let flags = read_uleb128(&trie_bytes[..terminal_end], &mut cursor)?;
            if flags != 0 {
                return Err(NativeImageDecodeError::ForbiddenAmbientImport(
                    "non-regular Mach-O export flags (re-export or resolver)",
                ));
            }
            let symbol_offset_u64 = read_uleb128(&trie_bytes[..terminal_end], &mut cursor)?;
            if cursor != terminal_end {
                return Err(NativeImageDecodeError::InvalidHeader(
                    "extra payload in Mach-O export terminal",
                ));
            }
            let symbol_offset = usize::try_from(symbol_offset_u64)
                .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("Mach-O export offset"))?;
            let symbol_name = std::str::from_utf8(&prefix)
                .map_err(|_| NativeImageDecodeError::InvalidExportName)?;
            if symbol_name.is_empty() {
                return Err(NativeImageDecodeError::InvalidExportName);
            }
            exports.push(DecodedNativeExport {
                symbol: symbol_name.into(),
                offset: symbol_offset,
            });
        }
        cursor = terminal_end;
        let child_count = *trie_bytes
            .get(cursor)
            .ok_or(NativeImageDecodeError::TruncatedTable(
                "Mach-O export trie child count",
            ))?;
        cursor += 1;
        for _ in 0..child_count {
            let edge_start = cursor;
            while *trie_bytes
                .get(cursor)
                .ok_or(NativeImageDecodeError::TruncatedTable(
                    "Mach-O export trie edge string",
                ))?
                != 0
            {
                cursor += 1;
            }
            let edge_end = cursor;
            if edge_start == edge_end {
                return Err(NativeImageDecodeError::InvalidHeader(
                    "empty edge label in Mach-O export trie",
                ));
            }
            if current_prefix_len
                .checked_add(edge_end - edge_start)
                .is_none_or(|len| len > trie_bytes.len())
            {
                return Err(NativeImageDecodeError::InvalidHeader(
                    "expanded Mach-O export name exceeds trie size",
                ));
            }
            cursor += 1;
            let child_offset = usize::try_from(read_uleb128(trie_bytes, &mut cursor)?)
                .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("trie child offset"))?;
            pending.push(ExportTrieFrame {
                node_offset: child_offset,
                edge_start,
                edge_end,
                parent_prefix_len: current_prefix_len,
            });
        }
    }

    Ok(exports)
}

// --- ELF 64 decoder ---

const ELF_TYPE_DYN: u16 = 3;
const ELF_MACHINE_X86_64: u16 = 62;
const ELF_MACHINE_AARCH64: u16 = 183;

const ELF_PT_LOAD: u32 = 1;
const ELF_PT_DYNAMIC: u32 = 2;
const ELF_PT_INTERP: u32 = 3;
const ELF_PT_TLS: u32 = 7;
const ELF_PT_GNU_STACK: u32 = 0x6474_e551;

const ELF_PF_X: u32 = 1;
const ELF_PF_W: u32 = 2;
const ELF_PF_R: u32 = 4;

const ELF_SHT_STRTAB: u32 = 3;
const ELF_SHT_DYNSYM: u32 = 11;

const ELF_DT_NULL: i64 = 0;
const ELF_DT_NEEDED: i64 = 1;
const ELF_DT_PLTRELSZ: i64 = 2;
const ELF_DT_HASH: i64 = 4;
const ELF_DT_STRTAB: i64 = 5;
const ELF_DT_SYMTAB: i64 = 6;
const ELF_DT_RELA: i64 = 7;
const ELF_DT_RELASZ: i64 = 8;
const ELF_DT_RELAENT: i64 = 9;
const ELF_DT_STRSZ: i64 = 10;
const ELF_DT_SYMENT: i64 = 11;
const ELF_DT_INIT: i64 = 12;
const ELF_DT_FINI: i64 = 13;
const ELF_DT_REL: i64 = 17;
const ELF_DT_RELSZ: i64 = 18;
const ELF_DT_JMPREL: i64 = 23;
const ELF_DT_INIT_ARRAY: i64 = 25;
const ELF_DT_FINI_ARRAY: i64 = 26;
const ELF_DT_PREINIT_ARRAY: i64 = 32;

const ELF_R_X86_64_RELATIVE: u32 = 8;
const ELF_R_AARCH64_RELATIVE: u32 = 1027;

struct ElfLoadSegment {
    flags: u32,
    file_offset: usize,
    vaddr: u64,
    filesz: usize,
    memsz: usize,
}

fn decode_elf64(
    expected_target: TargetProfile,
    expectation: TargetExpectation,
    image_bytes: &[u8],
) -> Result<DecodedNativeProviderImage, NativeImageDecodeError> {
    if image_bytes.len() < 64 {
        return Err(NativeImageDecodeError::TruncatedTable("Elf64_Ehdr"));
    }
    if &image_bytes[0..4] != b"\x7fELF" {
        return Err(NativeImageDecodeError::TargetMismatch);
    }
    if image_bytes[4] != 2 || image_bytes[5] != 1 || image_bytes[6] != 1 {
        return Err(NativeImageDecodeError::InvalidHeader(
            "ELF container must be 64-bit little-endian version 1",
        ));
    }
    let elf_type = read_u16_le(image_bytes, 16, "Elf64_Ehdr")?;
    if elf_type != ELF_TYPE_DYN {
        return Err(NativeImageDecodeError::InvalidHeader(
            "ELF container must be ET_DYN",
        ));
    }
    let machine = read_u16_le(image_bytes, 18, "Elf64_Ehdr")?;
    if u32::from(machine) != expectation.machine_id {
        return Err(NativeImageDecodeError::TargetMismatch);
    }
    let phoff = usize::try_from(read_u64_le(image_bytes, 32, "Elf64_Ehdr")?)
        .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("e_phoff"))?;
    let shoff = usize::try_from(read_u64_le(image_bytes, 40, "Elf64_Ehdr")?)
        .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("e_shoff"))?;
    let phentsize = read_u16_le(image_bytes, 54, "Elf64_Ehdr")? as usize;
    let phnum = read_u16_le(image_bytes, 56, "Elf64_Ehdr")? as usize;
    let shentsize = read_u16_le(image_bytes, 58, "Elf64_Ehdr")? as usize;
    let shnum = read_u16_le(image_bytes, 60, "Elf64_Ehdr")? as usize;
    if phentsize != 56 || phnum == 0 {
        return Err(NativeImageDecodeError::InvalidHeader(
            "invalid ELF program header table geometry",
        ));
    }
    let ph_table_len =
        phnum
            .checked_mul(phentsize)
            .ok_or(NativeImageDecodeError::ArithmeticOverflow(
                "program headers",
            ))?;
    let ph_table = slice_range(image_bytes, phoff, ph_table_len, "Elf64_Phdr table")?;

    let mut load_segments: Vec<ElfLoadSegment> = Vec::new();
    let mut dynamic_range: Option<(usize, usize)> = None;

    for program_index in 0..phnum {
        let header = &ph_table[program_index * 56..(program_index + 1) * 56];
        let p_type = read_u32_le(header, 0, "Elf64_Phdr")?;
        let p_flags = read_u32_le(header, 4, "Elf64_Phdr")?;
        let p_offset = usize::try_from(read_u64_le(header, 8, "Elf64_Phdr")?)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("p_offset"))?;
        let p_vaddr = read_u64_le(header, 16, "Elf64_Phdr")?;
        let p_filesz = usize::try_from(read_u64_le(header, 32, "Elf64_Phdr")?)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("p_filesz"))?;
        let p_memsz = usize::try_from(read_u64_le(header, 40, "Elf64_Phdr")?)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("p_memsz"))?;

        match p_type {
            ELF_PT_INTERP => {
                return Err(NativeImageDecodeError::ForbiddenAmbientImport(
                    "ELF PT_INTERP",
                ));
            }
            ELF_PT_TLS => {
                return Err(NativeImageDecodeError::ForbiddenConstructorOrTls(
                    "ELF PT_TLS",
                ));
            }
            ELF_PT_GNU_STACK => {
                if (p_flags & ELF_PF_X) != 0 {
                    return Err(NativeImageDecodeError::ForbiddenWritableExecutableSegment);
                }
            }
            ELF_PT_LOAD => {
                if (p_flags & ELF_PF_W) != 0 && (p_flags & ELF_PF_X) != 0 {
                    return Err(NativeImageDecodeError::ForbiddenWritableExecutableSegment);
                }
                if p_filesz > p_memsz {
                    return Err(NativeImageDecodeError::InvalidHeader(
                        "ELF PT_LOAD p_filesz exceeds p_memsz",
                    ));
                }
                let _ = slice_range(image_bytes, p_offset, p_filesz, "ELF PT_LOAD")?;
                load_segments.push(ElfLoadSegment {
                    flags: p_flags,
                    file_offset: p_offset,
                    vaddr: p_vaddr,
                    filesz: p_filesz,
                    memsz: p_memsz,
                });
            }
            ELF_PT_DYNAMIC => {
                let _ = slice_range(image_bytes, p_offset, p_filesz, "ELF PT_DYNAMIC")?;
                dynamic_range = Some((p_offset, p_filesz));
            }
            _ => {}
        }
    }

    if load_segments.is_empty() {
        return Err(NativeImageDecodeError::MissingCodeSegment);
    }

    let base_vaddr = load_segments
        .iter()
        .map(|segment| segment.vaddr)
        .min()
        .ok_or(NativeImageDecodeError::MissingCodeSegment)?;

    let mut virtual_ranges: Vec<(usize, usize)> = Vec::with_capacity(load_segments.len());
    let mut flat_size = 0usize;
    let mut code_range: Option<(usize, usize)> = None;
    for segment in &load_segments {
        let rel_start = usize::try_from(segment.vaddr - base_vaddr)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("ELF vaddr relative"))?;
        let rel_end = rel_start.checked_add(segment.memsz).ok_or(
            NativeImageDecodeError::ArithmeticOverflow("ELF segment end"),
        )?;
        virtual_ranges.push((rel_start, rel_end));
        flat_size = flat_size.max(rel_end);
        if (segment.flags & ELF_PF_X) != 0 && (segment.flags & ELF_PF_R) != 0 && segment.filesz > 0
        {
            let exec_end = rel_start
                .checked_add(segment.filesz)
                .ok_or(NativeImageDecodeError::ArithmeticOverflow("ELF exec end"))?;
            code_range = Some(match code_range {
                None => (rel_start, exec_end),
                Some((existing_start, existing_end)) => {
                    (existing_start.min(rel_start), existing_end.max(exec_end))
                }
            });
        }
    }
    check_non_overlapping_ranges(&mut virtual_ranges, "ELF PT_LOAD segments")?;
    let code_range = code_range.ok_or(NativeImageDecodeError::MissingCodeSegment)?;

    let mut flat_image = vec![0u8; flat_size];
    for segment in &load_segments {
        let rel_start = (segment.vaddr - base_vaddr) as usize;
        let source = slice_range(
            image_bytes,
            segment.file_offset,
            segment.filesz,
            "ELF PT_LOAD bytes",
        )?;
        flat_image[rel_start..rel_start + segment.filesz].copy_from_slice(source);
    }

    // Parse PT_DYNAMIC and enforce zero ambient imports, zero init/fini hooks,
    // and only closed internal relative relocations (if any).
    let mut dt_strtab: Option<u64> = None;
    let mut dt_strsz: Option<usize> = None;
    let mut dt_symtab: Option<u64> = None;
    let mut dt_syment: Option<usize> = None;
    let mut dt_hash: Option<u64> = None;
    let mut dt_rela: Option<u64> = None;
    let mut dt_relasz: usize = 0;
    let mut dt_relaent: usize = 0;
    let mut dt_relsz: usize = 0;
    let mut dt_pltrelsz: usize = 0;
    let mut has_jmprel = false;

    if let Some((dyn_offset, dyn_size)) = dynamic_range {
        if !dyn_size.is_multiple_of(16) {
            return Err(NativeImageDecodeError::InvalidHeader(
                "ELF PT_DYNAMIC size is not a multiple of 16",
            ));
        }
        let dyn_bytes = slice_range(image_bytes, dyn_offset, dyn_size, "PT_DYNAMIC")?;
        for entry_offset in (0..dyn_size).step_by(16) {
            let tag = read_u64_le(dyn_bytes, entry_offset, "Elf64_Dyn")? as i64;
            let value = read_u64_le(dyn_bytes, entry_offset + 8, "Elf64_Dyn")?;
            match tag {
                ELF_DT_NULL => break,
                ELF_DT_NEEDED => {
                    return Err(NativeImageDecodeError::ForbiddenAmbientImport(
                        "ELF DT_NEEDED",
                    ));
                }
                ELF_DT_INIT | ELF_DT_FINI | ELF_DT_INIT_ARRAY | ELF_DT_FINI_ARRAY
                | ELF_DT_PREINIT_ARRAY => {
                    return Err(NativeImageDecodeError::ForbiddenConstructorOrTls(
                        "ELF DT_INIT/DT_FINI/DT_*_ARRAY",
                    ));
                }
                ELF_DT_JMPREL => has_jmprel = true,
                ELF_DT_PLTRELSZ => {
                    dt_pltrelsz = usize::try_from(value)
                        .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("DT_PLTRELSZ"))?;
                }
                ELF_DT_REL => {
                    return Err(NativeImageDecodeError::ForbiddenRelocation("ELF DT_REL"));
                }
                ELF_DT_RELSZ => {
                    dt_relsz = usize::try_from(value)
                        .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("DT_RELSZ"))?;
                }
                ELF_DT_RELA => dt_rela = Some(value),
                ELF_DT_RELASZ => {
                    dt_relasz = usize::try_from(value)
                        .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("DT_RELASZ"))?;
                }
                ELF_DT_RELAENT => {
                    dt_relaent = usize::try_from(value)
                        .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("DT_RELAENT"))?;
                }
                ELF_DT_STRTAB => dt_strtab = Some(value),
                ELF_DT_STRSZ => {
                    dt_strsz = Some(
                        usize::try_from(value)
                            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("DT_STRSZ"))?,
                    );
                }
                ELF_DT_SYMTAB => dt_symtab = Some(value),
                ELF_DT_SYMENT => {
                    dt_syment =
                        Some(usize::try_from(value).map_err(|_| {
                            NativeImageDecodeError::ArithmeticOverflow("DT_SYMENT")
                        })?);
                }
                ELF_DT_HASH => dt_hash = Some(value),
                _ => {}
            }
        }
    }

    if has_jmprel || dt_pltrelsz != 0 {
        return Err(NativeImageDecodeError::ForbiddenAmbientImport(
            "ELF DT_JMPREL/DT_PLTRELSZ",
        ));
    }
    if dt_relsz != 0 {
        return Err(NativeImageDecodeError::ForbiddenRelocation("ELF DT_RELSZ"));
    }
    if dt_relasz != 0 {
        let rela_vaddr = dt_rela.ok_or(NativeImageDecodeError::InvalidHeader(
            "DT_RELASZ present without DT_RELA",
        ))?;
        if dt_relaent != 24 || !dt_relasz.is_multiple_of(24) {
            return Err(NativeImageDecodeError::InvalidHeader(
                "invalid ELF DT_RELA entry size",
            ));
        }
        if rela_vaddr < base_vaddr {
            return Err(NativeImageDecodeError::InvalidHeader(
                "DT_RELA precedes ELF base",
            ));
        }
        let rela_rel = usize::try_from(rela_vaddr - base_vaddr)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("DT_RELA offset"))?;
        let rela_bytes = slice_range(&flat_image, rela_rel, dt_relasz, "ELF DT_RELA")?;
        let expected_relative_type = if expectation.machine_id == u32::from(ELF_MACHINE_X86_64) {
            ELF_R_X86_64_RELATIVE
        } else {
            ELF_R_AARCH64_RELATIVE
        };
        for entry_offset in (0..dt_relasz).step_by(24) {
            let r_offset = read_u64_le(rela_bytes, entry_offset, "Elf64_Rela")?;
            let r_info = read_u64_le(rela_bytes, entry_offset + 8, "Elf64_Rela")?;
            let r_sym = (r_info >> 32) as u32;
            let r_type = (r_info & 0xffff_ffff) as u32;
            if r_sym != 0 || r_type != expected_relative_type {
                return Err(NativeImageDecodeError::ForbiddenRelocation(
                    "unresolved or non-relative ELF relocation",
                ));
            }
            if r_offset < base_vaddr
                || usize::try_from(r_offset - base_vaddr)
                    .ok()
                    .and_then(|offset| offset.checked_add(8))
                    .is_none_or(|end| end > flat_image.len())
            {
                return Err(NativeImageDecodeError::ForbiddenRelocation(
                    "ELF relative relocation out of image bounds",
                ));
            }
        }
    }

    // Extract exported functions from `.dynsym` (preferring section headers when
    // present, falling back to `DT_SYMTAB` + `DT_HASH`).
    let mut raw_exports: Vec<DecodedNativeExport> = Vec::new();
    let mut parsed_dynsym = false;

    if shnum > 0 {
        if shentsize != 64 {
            return Err(NativeImageDecodeError::InvalidHeader(
                "invalid ELF section header size",
            ));
        }
        let sh_table_len =
            shnum
                .checked_mul(shentsize)
                .ok_or(NativeImageDecodeError::ArithmeticOverflow(
                    "section headers",
                ))?;
        let sh_table = slice_range(image_bytes, shoff, sh_table_len, "Elf64_Shdr table")?;
        for section_index in 0..shnum {
            let section = &sh_table[section_index * 64..(section_index + 1) * 64];
            let sh_type = read_u32_le(section, 4, "Elf64_Shdr")?;
            if sh_type != ELF_SHT_DYNSYM {
                continue;
            }
            let dynsym_off = usize::try_from(read_u64_le(section, 24, "Elf64_Shdr")?)
                .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("dynsym offset"))?;
            let dynsym_size = usize::try_from(read_u64_le(section, 32, "Elf64_Shdr")?)
                .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("dynsym size"))?;
            let dynsym_link = read_u32_le(section, 40, "Elf64_Shdr")? as usize;
            let dynsym_entsize = usize::try_from(read_u64_le(section, 56, "Elf64_Shdr")?)
                .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("dynsym entsize"))?;
            if dynsym_entsize != 24 || !dynsym_size.is_multiple_of(24) || dynsym_link >= shnum {
                return Err(NativeImageDecodeError::InvalidHeader(
                    "malformed ELF .dynsym section",
                ));
            }
            let str_section = &sh_table[dynsym_link * 64..(dynsym_link + 1) * 64];
            if read_u32_le(str_section, 4, "Elf64_Shdr")? != ELF_SHT_STRTAB {
                return Err(NativeImageDecodeError::InvalidHeader(
                    "ELF .dynsym link is not SHT_STRTAB",
                ));
            }
            let dynstr_off = usize::try_from(read_u64_le(str_section, 24, "Elf64_Shdr")?)
                .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("dynstr offset"))?;
            let dynstr_size = usize::try_from(read_u64_le(str_section, 32, "Elf64_Shdr")?)
                .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("dynstr size"))?;
            let dynsym_bytes = slice_range(image_bytes, dynsym_off, dynsym_size, ".dynsym")?;
            let dynstr_bytes = slice_range(image_bytes, dynstr_off, dynstr_size, ".dynstr")?;
            collect_elf_dynsym_exports(dynsym_bytes, dynstr_bytes, base_vaddr, &mut raw_exports)?;
            parsed_dynsym = true;
            break;
        }
    }

    if !parsed_dynsym
        && let (Some(symtab_vaddr), Some(strtab_vaddr), Some(strsz), Some(hash_vaddr)) =
            (dt_symtab, dt_strtab, dt_strsz, dt_hash)
    {
        if dt_syment.is_some_and(|entry_size| entry_size != 24) {
            return Err(NativeImageDecodeError::InvalidHeader(
                "ELF DT_SYMENT must be 24",
            ));
        }
        if hash_vaddr < base_vaddr || symtab_vaddr < base_vaddr || strtab_vaddr < base_vaddr {
            return Err(NativeImageDecodeError::InvalidHeader(
                "ELF dynamic table address precedes image base",
            ));
        }
        let hash_rel = usize::try_from(hash_vaddr - base_vaddr)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("DT_HASH"))?;
        let chain_count = read_u32_le(&flat_image, hash_rel + 4, "SysV hash nchain")? as usize;
        let symtab_rel = usize::try_from(symtab_vaddr - base_vaddr)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("DT_SYMTAB"))?;
        let symtab_len = chain_count
            .checked_mul(24)
            .ok_or(NativeImageDecodeError::ArithmeticOverflow("DT_SYMTAB len"))?;
        let strtab_rel = usize::try_from(strtab_vaddr - base_vaddr)
            .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("DT_STRTAB"))?;
        let dynsym_bytes = slice_range(&flat_image, symtab_rel, symtab_len, "DT_SYMTAB")?;
        let dynstr_bytes = slice_range(&flat_image, strtab_rel, strsz, "DT_STRTAB")?;
        collect_elf_dynsym_exports(dynsym_bytes, dynstr_bytes, base_vaddr, &mut raw_exports)?;
    }

    let exports = finalize_exports(raw_exports, code_range, expectation.instruction_alignment)?;

    Ok(DecodedNativeProviderImage {
        format: NativeImageContainerFormat::Elf64,
        target_profile: expected_target,
        flat_image: flat_image.into_boxed_slice(),
        code_range,
        exports,
    })
}

fn collect_elf_dynsym_exports(
    dynsym_bytes: &[u8],
    dynstr_bytes: &[u8],
    base_vaddr: u64,
    exports: &mut Vec<DecodedNativeExport>,
) -> Result<(), NativeImageDecodeError> {
    let symbol_count = dynsym_bytes.len() / 24;
    // Skip symbol 0 (STN_UNDEF).
    for symbol_index in 1..symbol_count {
        let entry_offset = symbol_index * 24;
        let st_name = read_u32_le(dynsym_bytes, entry_offset, "Elf64_Sym")? as usize;
        let st_info = dynsym_bytes[entry_offset + 4];
        let st_shndx = read_u16_le(dynsym_bytes, entry_offset + 6, "Elf64_Sym")?;
        let st_value = read_u64_le(dynsym_bytes, entry_offset + 8, "Elf64_Sym")?;
        if st_shndx == 0 {
            return Err(NativeImageDecodeError::ForbiddenUndefinedSymbol);
        }
        let binding = st_info >> 4;
        let symbol_type = st_info & 0x0f;
        if (binding == 1 || binding == 2) && symbol_type == 2 {
            if st_value < base_vaddr {
                return Err(NativeImageDecodeError::ExportOutOfCodeRange);
            }
            let relative_offset = usize::try_from(st_value - base_vaddr)
                .map_err(|_| NativeImageDecodeError::ArithmeticOverflow("Elf64_Sym st_value"))?;
            let name = read_c_string(dynstr_bytes, st_name, ".dynstr")?;
            exports.push(DecodedNativeExport {
                symbol: name.into(),
                offset: relative_offset,
            });
        }
    }
    Ok(())
}

// --- PE 64 decoder ---

const PE_MACHINE_AMD64: u16 = 0x8664;
const PE_MACHINE_ARM64: u16 = 0xaa64;
const PE_CHARACTERISTICS_DLL: u16 = 0x2000;
const PE32_PLUS_MAGIC: u16 = 0x020b;

const PE_SCN_MEM_EXECUTE: u32 = 0x2000_0000;
const PE_SCN_MEM_READ: u32 = 0x4000_0000;
const PE_SCN_MEM_WRITE: u32 = 0x8000_0000;

fn decode_pe64(
    expected_target: TargetProfile,
    expectation: TargetExpectation,
    image_bytes: &[u8],
) -> Result<DecodedNativeProviderImage, NativeImageDecodeError> {
    if image_bytes.len() < 64 {
        return Err(NativeImageDecodeError::TruncatedTable("DOS header"));
    }
    if &image_bytes[0..2] != b"MZ" {
        return Err(NativeImageDecodeError::TargetMismatch);
    }
    let pe_offset = read_u32_le(image_bytes, 0x3c, "DOS e_lfanew")? as usize;
    let pe_signature = slice_range(image_bytes, pe_offset, 4, "PE signature")?;
    if pe_signature != b"PE\0\0" {
        return Err(NativeImageDecodeError::InvalidHeader(
            "missing PE\\0\\0 signature",
        ));
    }
    let coff_offset = pe_offset
        .checked_add(4)
        .ok_or(NativeImageDecodeError::ArithmeticOverflow("COFF header"))?;
    let coff = slice_range(image_bytes, coff_offset, 20, "COFF header")?;
    let machine = read_u16_le(coff, 0, "COFF Machine")?;
    if u32::from(machine) != expectation.machine_id {
        return Err(NativeImageDecodeError::TargetMismatch);
    }
    let section_count = read_u16_le(coff, 2, "COFF NumberOfSections")? as usize;
    let optional_header_size = read_u16_le(coff, 16, "COFF SizeOfOptionalHeader")? as usize;
    let characteristics = read_u16_le(coff, 18, "COFF Characteristics")?;
    if (characteristics & PE_CHARACTERISTICS_DLL) == 0 {
        return Err(NativeImageDecodeError::InvalidHeader(
            "PE container must set IMAGE_FILE_DLL",
        ));
    }
    if section_count == 0 || optional_header_size < 112 {
        return Err(NativeImageDecodeError::InvalidHeader(
            "invalid PE section count or optional header size",
        ));
    }

    let opt_offset =
        coff_offset
            .checked_add(20)
            .ok_or(NativeImageDecodeError::ArithmeticOverflow(
                "PE optional header",
            ))?;
    let optional = slice_range(
        image_bytes,
        opt_offset,
        optional_header_size,
        "PE32+ optional",
    )?;
    if read_u16_le(optional, 0, "PE optional magic")? != PE32_PLUS_MAGIC {
        return Err(NativeImageDecodeError::InvalidHeader(
            "PE container must be PE32+ (0x20b)",
        ));
    }
    let entry_point_rva = read_u32_le(optional, 16, "AddressOfEntryPoint")?;
    if entry_point_rva != 0 {
        return Err(NativeImageDecodeError::ForbiddenConstructorOrTls(
            "PE non-zero AddressOfEntryPoint (DllMain)",
        ));
    }
    let size_of_image = read_u32_le(optional, 56, "SizeOfImage")? as usize;
    let size_of_headers = read_u32_le(optional, 60, "SizeOfHeaders")? as usize;
    let directory_count = read_u32_le(optional, 108, "NumberOfRvaAndSizes")? as usize;
    let directories_bytes = directory_count
        .checked_mul(8)
        .and_then(|bytes| bytes.checked_add(112))
        .ok_or(NativeImageDecodeError::ArithmeticOverflow(
            "PE data directories",
        ))?;
    if directories_bytes > optional_header_size || directory_count < 10 {
        return Err(NativeImageDecodeError::InvalidHeader(
            "PE data directory table truncated or missing required slots",
        ));
    }

    let read_data_dir = |index: usize| -> Result<(u32, u32), NativeImageDecodeError> {
        if index >= directory_count {
            return Ok((0, 0));
        }
        let dir_offset = 112 + index * 8;
        let rva = read_u32_le(optional, dir_offset, "PE data directory")?;
        let size = read_u32_le(optional, dir_offset + 4, "PE data directory")?;
        Ok((rva, size))
    };

    let (export_rva, export_size) = read_data_dir(0)?;
    let (import_rva, import_size) = read_data_dir(1)?;
    let (tls_rva, tls_size) = read_data_dir(9)?;
    let (bound_import_rva, bound_import_size) = read_data_dir(11)?;
    let (delay_import_rva, delay_import_size) = read_data_dir(13)?;
    let (clr_rva, clr_size) = read_data_dir(14)?;

    if import_rva != 0 || import_size != 0 {
        return Err(NativeImageDecodeError::ForbiddenAmbientImport(
            "PE Import Directory",
        ));
    }
    if bound_import_rva != 0
        || bound_import_size != 0
        || delay_import_rva != 0
        || delay_import_size != 0
        || clr_rva != 0
        || clr_size != 0
    {
        return Err(NativeImageDecodeError::ForbiddenAmbientImport(
            "PE bound/delay/CLR import directory",
        ));
    }
    if tls_rva != 0 || tls_size != 0 {
        return Err(NativeImageDecodeError::ForbiddenConstructorOrTls(
            "PE TLS Directory",
        ));
    }
    if export_rva == 0 || export_size < 40 {
        return Err(NativeImageDecodeError::NoExports);
    }

    let section_table_offset = opt_offset.checked_add(optional_header_size).ok_or(
        NativeImageDecodeError::ArithmeticOverflow("PE section table"),
    )?;
    let section_table_size =
        section_count
            .checked_mul(40)
            .ok_or(NativeImageDecodeError::ArithmeticOverflow(
                "PE section table size",
            ))?;
    let section_table = slice_range(
        image_bytes,
        section_table_offset,
        section_table_size,
        "PE section headers",
    )?;
    if size_of_image == 0 || size_of_headers > size_of_image {
        return Err(NativeImageDecodeError::InvalidHeader(
            "PE SizeOfHeaders exceeds SizeOfImage",
        ));
    }

    let mut flat_image = vec![0u8; size_of_image];
    let header_copy_len = size_of_headers.min(image_bytes.len());
    flat_image[..header_copy_len].copy_from_slice(&image_bytes[..header_copy_len]);

    let mut virtual_ranges: Vec<(usize, usize)> = Vec::with_capacity(section_count);
    let mut code_range: Option<(usize, usize)> = None;

    for section_index in 0..section_count {
        let header = &section_table[section_index * 40..(section_index + 1) * 40];
        let virtual_size = read_u32_le(header, 8, "IMAGE_SECTION_HEADER")? as usize;
        let virtual_address = read_u32_le(header, 12, "IMAGE_SECTION_HEADER")? as usize;
        let raw_size = read_u32_le(header, 16, "IMAGE_SECTION_HEADER")? as usize;
        let raw_pointer = read_u32_le(header, 20, "IMAGE_SECTION_HEADER")? as usize;
        let section_flags = read_u32_le(header, 36, "IMAGE_SECTION_HEADER")?;

        if (section_flags & PE_SCN_MEM_WRITE) != 0 && (section_flags & PE_SCN_MEM_EXECUTE) != 0 {
            return Err(NativeImageDecodeError::ForbiddenWritableExecutableSegment);
        }
        let span = virtual_size.max(raw_size);
        let virtual_end =
            virtual_address
                .checked_add(span)
                .ok_or(NativeImageDecodeError::ArithmeticOverflow(
                    "PE section virtual end",
                ))?;
        if virtual_end > size_of_image {
            return Err(NativeImageDecodeError::InvalidHeader(
                "PE section exceeds SizeOfImage",
            ));
        }
        virtual_ranges.push((virtual_address, virtual_end));

        if raw_size > 0 {
            let raw_bytes = slice_range(image_bytes, raw_pointer, raw_size, "PE section raw data")?;
            let copy_len = if virtual_size == 0 {
                raw_size
            } else {
                virtual_size.min(raw_size)
            };
            flat_image[virtual_address..virtual_address + copy_len]
                .copy_from_slice(&raw_bytes[..copy_len]);
        }

        if (section_flags & PE_SCN_MEM_EXECUTE) != 0
            && (section_flags & PE_SCN_MEM_READ) != 0
            && span > 0
        {
            code_range = Some(match code_range {
                None => (virtual_address, virtual_end),
                Some((existing_start, existing_end)) => (
                    existing_start.min(virtual_address),
                    existing_end.max(virtual_end),
                ),
            });
        }
    }
    check_non_overlapping_ranges(&mut virtual_ranges, "PE sections")?;
    let code_range = code_range.ok_or(NativeImageDecodeError::MissingCodeSegment)?;

    let export_start = export_rva as usize;
    let export_len = export_size as usize;
    let export_end =
        export_start
            .checked_add(export_len)
            .ok_or(NativeImageDecodeError::ArithmeticOverflow(
                "PE export directory",
            ))?;
    let export_dir = slice_range(&flat_image, export_start, export_len, "PE Export Directory")?;

    let function_count = read_u32_le(export_dir, 20, "IMAGE_EXPORT_DIRECTORY")? as usize;
    let name_count = read_u32_le(export_dir, 24, "IMAGE_EXPORT_DIRECTORY")? as usize;
    let functions_rva = read_u32_le(export_dir, 28, "IMAGE_EXPORT_DIRECTORY")? as usize;
    let names_rva = read_u32_le(export_dir, 32, "IMAGE_EXPORT_DIRECTORY")? as usize;
    let ordinals_rva = read_u32_le(export_dir, 36, "IMAGE_EXPORT_DIRECTORY")? as usize;

    if function_count == 0 || name_count == 0 {
        return Err(NativeImageDecodeError::NoExports);
    }
    let functions_bytes = slice_range(
        &flat_image,
        functions_rva,
        function_count
            .checked_mul(4)
            .ok_or(NativeImageDecodeError::ArithmeticOverflow("EAT"))?,
        "PE Export Address Table",
    )?;
    let names_bytes = slice_range(
        &flat_image,
        names_rva,
        name_count
            .checked_mul(4)
            .ok_or(NativeImageDecodeError::ArithmeticOverflow("ENPT"))?,
        "PE Export Name Pointer Table",
    )?;
    let ordinals_bytes = slice_range(
        &flat_image,
        ordinals_rva,
        name_count
            .checked_mul(2)
            .ok_or(NativeImageDecodeError::ArithmeticOverflow("EOT"))?,
        "PE Export Ordinal Table",
    )?;

    let mut raw_exports: Vec<DecodedNativeExport> = Vec::with_capacity(name_count);
    for name_index in 0..name_count {
        let name_rva = read_u32_le(names_bytes, name_index * 4, "ENPT entry")? as usize;
        let ordinal_index = read_u16_le(ordinals_bytes, name_index * 2, "EOT entry")? as usize;
        if ordinal_index >= function_count {
            return Err(NativeImageDecodeError::InvalidHeader(
                "PE export ordinal exceeds AddressOfFunctions",
            ));
        }
        let function_rva = read_u32_le(functions_bytes, ordinal_index * 4, "EAT entry")? as usize;
        if function_rva >= export_start && function_rva < export_end {
            return Err(NativeImageDecodeError::ForbiddenAmbientImport(
                "PE forwarded export",
            ));
        }
        let symbol_name = read_c_string(&flat_image, name_rva, "PE export name")?;
        raw_exports.push(DecodedNativeExport {
            symbol: symbol_name.into(),
            offset: function_rva,
        });
    }

    let exports = finalize_exports(raw_exports, code_range, expectation.instruction_alignment)?;

    Ok(DecodedNativeProviderImage {
        format: NativeImageContainerFormat::Pe64,
        target_profile: expected_target,
        flat_image: flat_image.into_boxed_slice(),
        code_range,
        exports,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    use native_compiler::{SavedProgramTarget, TargetProviderInstallation};
    use optimization_core::OptimizationSelections;
    use psi_authorization::{HostProducerTrust, authorize_terminal_artifact};
    use psi_publication_records::{
        ExportedMachine, PublishedEntryMetadata, TerminalMachineProvenance,
    };
    use semantic_vocabulary::compiler_evaluation::{
        CompilerEvaluationDeclaration, CompilerEvaluationEffects, DeclarationCustody,
    };
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId,
        OperationId, ScalarSecrecy, ScalarType, ValueId,
    };
    use target::{
        ForeignSharedLibraryExportRequest, ForeignSharedLibraryExportTarget,
        ForeignSharedLibraryRequest, NativeApplicationMetadata, TargetProfile,
    };
    use terminal_codec::CanonicalTerminalArtifact;
    use terminal_psi::{
        Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
        ProofCallableAssociation, ProofCallableHeader, ProofDeclarationId, TargetMachineCallable,
        TerminalMachine, TerminalMachineResult, TerminalModule, Terminator, ValueDeclaration,
    };

    fn compile_omega_shared_library(
        profile: TargetProfile,
        export_name: &str,
        add_constant: u64,
    ) -> Vec<u8> {
        let entry_id = MachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(entry_id);
        let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let declare_value = |identifier: u64| ValueDeclaration {
            id: ValueId::new(identifier).unwrap(),
            scalar_type: u64_type,
            qualifications: Default::default(),
            secrecy: ScalarSecrecy::Public,
        };
        let make_operation = |identifier: u64, result: ValueDeclaration, kind: OperationKind| {
            Operation::unsuspended(
                OperationId::new(identifier).unwrap(),
                OperationResult::Scalar(result),
                kind,
            )
        };
        let left = declare_value(1);
        let right = declare_value(2);
        let sum_inputs = declare_value(3);
        let constant_value = declare_value(4);
        let final_sum = declare_value(5);

        let machine = TerminalMachine {
            id: entry_id,
            attachment: None,
            structural_places: Default::default(),
            call_formations: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![Block {
                assembly_exit: None,
                id: BlockId::new(1).unwrap(),
                parameters: vec![left, right].into(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: vec![
                    make_operation(
                        1,
                        sum_inputs,
                        OperationKind::WrappingIntegerAdd {
                            left: left.id,
                            right: right.id,
                        },
                    ),
                    make_operation(
                        2,
                        constant_value,
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(u128::from(add_constant)),
                        },
                    ),
                    make_operation(
                        3,
                        final_sum,
                        OperationKind::WrappingIntegerAdd {
                            left: sum_inputs.id,
                            right: constant_value.id,
                        },
                    ),
                ]
                .into(),
                terminator: Terminator::Return {
                    edge: EdgeId::new(1).unwrap(),
                    value: final_sum.id,
                    cleanup_actions: Vec::new().into(),
                },
            }]
            .into(),
            ranked_scc: None,
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            contract: MachineContract {
                parameter_order: vec![BoundaryParameterKind::Scalar, BoundaryParameterKind::Scalar],
                parameters: vec![left, right],
                result: TerminalMachineResult::Scalar(declare_value(0x100)),
                ..MachineContract::empty(ContractId::new(1).unwrap())
            },
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
        };

        let declaration_id = ProofDeclarationId(0);
        let mut identity_builder = terminal_psi::TerminalIdentityTableBuilder::default();
        let callable_text = identity_builder.intern(export_name);
        module.identities = identity_builder.build();
        let proof_scope = &mut module.scalars.scalar_applications.proof_scope;
        proof_scope
            .callables
            .insert(ProofCallableAssociation::Callable {
                declaration: declaration_id,
                callable: TargetMachineCallable::Machine(entry_id),
            });
        proof_scope.callable_headers.insert(ProofCallableHeader {
            declaration: declaration_id,
            callable: Ok(callable_text),
            package: None,
            product_eligible: true,
            supplies_checked_body: true,
            type_parameter_count: 0,
            compiler_evaluation: Ok(CompilerEvaluationDeclaration {
                name: export_name.into(),
                custody: DeclarationCustody::Toolchain,
                effects: CompilerEvaluationEffects::default(),
                local_terminates: true,
                entry_requires: false,
                linear_carrier: None,
                invocation_refusal: None,
                selections: Ok(Vec::new()),
            }),
            synchronous_invocations: Ok(Vec::new()),
        });
        module.machines = vec![machine];

        let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
        let mut provenance = TerminalMachineProvenance::default();
        provenance.name(entry_id, export_name.to_owned(), None);
        let metadata =
            PublishedEntryMetadata::new(provenance, false, Vec::new(), Ok(Vec::new()), Vec::new())
                .with_exported_machines(vec![ExportedMachine {
                    target: profile.target_name().into(),
                    declaration_path: export_name.into(),
                    machine: entry_id,
                }]);
        let artifact = CanonicalTerminalArtifact::from_parts(module, record, None)
            .unwrap()
            .with_publication(Arc::new(metadata), None)
            .unwrap();
        let identity = artifact.manifest().identity();
        let trust = HostProducerTrust::accept("native-provider-runtime W^X test");
        let program = authorize_terminal_artifact(Arc::new(artifact), Some(&trust)).unwrap();

        let (file_name, library_name) = match profile {
            TargetProfile::MacosArm64 | TargetProfile::MacosX64 => {
                ("libomega_wx_test.dylib", b"omega_wx_test".to_vec())
            }
            TargetProfile::LinuxX64 | TargetProfile::LinuxArm64 => {
                ("libomega_wx_test.so", b"omega_wx_test".to_vec())
            }
            TargetProfile::WindowsX64 | TargetProfile::WindowsArm64 => {
                ("omega_wx_test.dll", b"omega_wx_test.dll".to_vec())
            }
            TargetProfile::UefiX64
            | TargetProfile::CrossPlatformCli
            | TargetProfile::LocalUnchecked
            | TargetProfile::AlphaBootstrap
            | TargetProfile::Wasm32Wasi
            | TargetProfile::Wasm32Freestanding
            | TargetProfile::Wasm32WasiP2
            | TargetProfile::Wasm64Wasi
            | TargetProfile::Wasm64Freestanding
            | TargetProfile::LinuxRiscv64
            | TargetProfile::IosArm64
            | TargetProfile::IosArm64Simulator => {
                unreachable!("test compiles hosted native shared libraries only")
            }
        };

        let application = NativeApplicationMetadata {
            name: Some("omega_wx_test".to_owned()),
            foreign_shared_library: Some(ForeignSharedLibraryRequest {
                library_name,
                file_name: file_name.to_owned(),
                exports: vec![ForeignSharedLibraryExportRequest {
                    declaration_path: export_name.to_owned(),
                    target: ForeignSharedLibraryExportTarget::Function { machine_id: 1 },
                    export_name: export_name.as_bytes().to_vec(),
                    ordinal: None,
                    section: Vec::new(),
                }],
            }),
            ..Default::default()
        };

        let default_opts = OptimizationSelections::default_enabled();
        let target_request = SavedProgramTarget {
            profile,
            installation: TargetProviderInstallation::new(identity, profile, Default::default()),
            requested_boundaries: Vec::new(),
            application,
            optimizations: &default_opts,
            behavior_exclusions: &[],
            x86_features: target::X86FeatureSet::EMPTY,
            x86_scalar_fma_provider: None,
        };
        let prepared = native_compiler::prepare_saved_program(program, target_request)
            .expect("prepare Omega shared library");
        let emission = prepared
            .emit(&[], &Default::default())
            .expect("emit Omega shared library");
        match emission.image.parts().0 {
            native_artifact::RequestedNativeArtifact::Direct(artifact) => {
                artifact.image().output().bytes.to_vec()
            }
            native_artifact::RequestedNativeArtifact::DynamicElf(artifact) => {
                artifact.image().output().bytes.to_vec()
            }
            native_artifact::RequestedNativeArtifact::Wasm(_)
            | native_artifact::RequestedNativeArtifact::Alpha(_)
            | native_artifact::RequestedNativeArtifact::Riscv64(_) => {
                unreachable!("hosted native shared library emits Direct or DynamicElf")
            }
        }
    }

    #[test]
    fn real_omega_compiled_shared_library_executes_and_replaces_without_dlopen() {
        let host_profile = TargetProfile::host();
        let ledger = StagedPlacementLedger::new();

        // Version 1: f(a, b) = a + b + 10
        let image_v1_bytes = compile_omega_shared_library(host_profile, "omega_add_v1", 10);
        let mut installed_v1 = InstalledNativeImage::install_from_container(
            host_profile,
            &image_v1_bytes,
            ledger.clone(),
        )
        .expect("install Omega-compiled v1 shared image without dlopen");
        let v1_capacity = installed_v1.placement().capacity_bytes() as u64;
        let result_v1 = installed_v1
            .invoke_export_u64_2("omega_add_v1", 15, 17)
            .expect("invoke v1 native export");
        assert_eq!(result_v1, 42);

        // Version 2 replacement: f(a, b) = a + b + 100
        let image_v2_bytes = compile_omega_shared_library(host_profile, "omega_add_v2", 100);
        let mut installed_v2 = InstalledNativeImage::install_from_container(
            host_profile,
            &image_v2_bytes,
            ledger.clone(),
        )
        .expect("install Omega-compiled v2 replacement without dlopen");
        let v2_capacity = installed_v2.placement().capacity_bytes() as u64;
        assert_eq!(ledger.snapshot().live_placements, 2);

        // Retire v1 quiescently and reclaim its OS pages.
        let retired_v1 = installed_v1
            .retire(true, true, true, true)
            .expect("quiescently retire v1");
        retired_v1.reclaim();
        assert_eq!(ledger.snapshot().live_placements, 1);
        assert_eq!(ledger.snapshot().reclaimed_placements, 1);
        assert_eq!(ledger.snapshot().reclaimed_bytes, v1_capacity);

        // Invoke replacement v2 and then retire + reclaim it cleanly.
        let result_v2 = installed_v2
            .invoke_export_u64_2("omega_add_v2", 15, 17)
            .expect("invoke v2 replacement export");
        assert_eq!(result_v2, 132);

        let retired_v2 = installed_v2
            .retire(true, true, true, true)
            .expect("quiescently retire v2");
        retired_v2.reclaim();

        let final_accounting = ledger.snapshot();
        assert_eq!(final_accounting.live_placements, 0);
        assert_eq!(final_accounting.live_bytes, 0);
        assert_eq!(final_accounting.quarantined_placements, 0);
        assert_eq!(final_accounting.reclaimed_placements, 2);
        assert_eq!(final_accounting.reclaimed_bytes, v1_capacity + v2_capacity);
    }

    #[test]
    fn cross_target_omega_macho_elf_pe_containers_decode_and_reject_mismatches() {
        let targets = [
            (
                TargetProfile::MacosArm64,
                NativeImageContainerFormat::MachO64,
            ),
            (TargetProfile::MacosX64, NativeImageContainerFormat::MachO64),
            (TargetProfile::LinuxX64, NativeImageContainerFormat::Elf64),
            (TargetProfile::LinuxArm64, NativeImageContainerFormat::Elf64),
            (TargetProfile::WindowsX64, NativeImageContainerFormat::Pe64),
            (
                TargetProfile::WindowsArm64,
                NativeImageContainerFormat::Pe64,
            ),
        ];

        for &(profile, expected_format) in &targets {
            let bytes = compile_omega_shared_library(profile, "cross_add", 7);
            let decoded = decode_self_contained_native_image(profile, &bytes)
                .unwrap_or_else(|error| panic!("decode {profile:?} failed: {error}"));
            assert_eq!(decoded.format, expected_format);
            assert_eq!(decoded.target_profile, profile);
            assert!(decoded.find_export("cross_add").is_some());

            // Target mismatch must always fail closed.
            let wrong_profile = if profile == TargetProfile::MacosArm64 {
                TargetProfile::MacosX64
            } else {
                TargetProfile::MacosArm64
            };
            assert_eq!(
                decode_self_contained_native_image(wrong_profile, &bytes),
                Err(NativeImageDecodeError::TargetMismatch)
            );
        }
    }

    #[test]
    fn macho_decoder_rejects_load_dylib_routines_and_mod_init_func() {
        let mut valid_macho =
            compile_omega_shared_library(TargetProfile::MacosArm64, "clean_fn", 1);
        assert!(
            decode_self_contained_native_image(TargetProfile::MacosArm64, &valid_macho).is_ok()
        );

        // 1. Mutate LC_ID_DYLIB (0x0d) -> LC_LOAD_DYLIB (0x0c)
        let mut with_load_dylib = valid_macho.clone();
        mutate_macho_command_id(&mut with_load_dylib, MACHO_LC_ID_DYLIB, MACHO_LC_LOAD_DYLIB);
        assert!(matches!(
            decode_self_contained_native_image(TargetProfile::MacosArm64, &with_load_dylib),
            Err(NativeImageDecodeError::ForbiddenAmbientImport(_))
        ));

        // 2. Mutate LC_UUID (0x1b) -> LC_ROUTINES_64 (0x1a)
        let mut with_routines = valid_macho.clone();
        mutate_macho_command_id(&mut with_routines, MACHO_LC_UUID, MACHO_LC_ROUTINES_64);
        assert!(matches!(
            decode_self_contained_native_image(TargetProfile::MacosArm64, &with_routines),
            Err(NativeImageDecodeError::ForbiddenConstructorOrTls(_))
        ));

        // 3. Mutate __text section name to __mod_init_func
        let mut with_mod_init = valid_macho.clone();
        let text_sect_pos = with_mod_init
            .windows(16)
            .position(|window| window == b"__text\0\0\0\0\0\0\0\0\0\0")
            .expect("find __text section");
        with_mod_init[text_sect_pos..text_sect_pos + 16].copy_from_slice(b"__mod_init_func\0");
        assert!(matches!(
            decode_self_contained_native_image(TargetProfile::MacosArm64, &with_mod_init),
            Err(NativeImageDecodeError::ForbiddenConstructorOrTls(_))
        ));

        // 4. Mark __TEXT segment initprot as RWX (7)
        let text_seg_pos = valid_macho
            .windows(16)
            .position(|window| window == b"__TEXT\0\0\0\0\0\0\0\0\0\0")
            .expect("find __TEXT segment")
            - 8;
        valid_macho[text_seg_pos + 60..text_seg_pos + 64].copy_from_slice(&7u32.to_le_bytes());
        assert_eq!(
            decode_self_contained_native_image(TargetProfile::MacosArm64, &valid_macho),
            Err(NativeImageDecodeError::ForbiddenWritableExecutableSegment)
        );
    }

    #[test]
    fn elf_decoder_rejects_dt_needed_dt_init_array_and_rwx_pt_load() {
        let valid_elf = compile_omega_shared_library(TargetProfile::LinuxX64, "clean_elf", 2);
        assert!(decode_self_contained_native_image(TargetProfile::LinuxX64, &valid_elf).is_ok());

        // Locate PT_DYNAMIC in the emitted ELF.
        let phoff = u64::from_le_bytes(valid_elf[32..40].try_into().unwrap()) as usize;
        let phnum = u16::from_le_bytes(valid_elf[56..58].try_into().unwrap()) as usize;
        let mut dyn_offset = None;
        let mut first_load_ph = None;
        for index in 0..phnum {
            let ph = phoff + index * 56;
            let p_type = u32::from_le_bytes(valid_elf[ph..ph + 4].try_into().unwrap());
            if p_type == ELF_PT_DYNAMIC {
                dyn_offset = Some(
                    u64::from_le_bytes(valid_elf[ph + 8..ph + 16].try_into().unwrap()) as usize,
                );
            } else if p_type == ELF_PT_LOAD && first_load_ph.is_none() {
                first_load_ph = Some(ph);
            }
        }
        let dyn_off = dyn_offset.expect("PT_DYNAMIC offset");

        // 1. Replace first dynamic tag with DT_NEEDED (1).
        let mut with_needed = valid_elf.clone();
        with_needed[dyn_off..dyn_off + 8].copy_from_slice(&(ELF_DT_NEEDED as u64).to_le_bytes());
        assert!(matches!(
            decode_self_contained_native_image(TargetProfile::LinuxX64, &with_needed),
            Err(NativeImageDecodeError::ForbiddenAmbientImport(_))
        ));

        // 2. Replace first dynamic tag with DT_INIT_ARRAY (25).
        let mut with_init_array = valid_elf.clone();
        with_init_array[dyn_off..dyn_off + 8]
            .copy_from_slice(&(ELF_DT_INIT_ARRAY as u64).to_le_bytes());
        assert!(matches!(
            decode_self_contained_native_image(TargetProfile::LinuxX64, &with_init_array),
            Err(NativeImageDecodeError::ForbiddenConstructorOrTls(_))
        ));

        // 3. Mark first PT_LOAD as PF_R | PF_W | PF_X (7).
        let mut with_rwx = valid_elf;
        let ph = first_load_ph.expect("PT_LOAD");
        with_rwx[ph + 4..ph + 8].copy_from_slice(&7u32.to_le_bytes());
        assert_eq!(
            decode_self_contained_native_image(TargetProfile::LinuxX64, &with_rwx),
            Err(NativeImageDecodeError::ForbiddenWritableExecutableSegment)
        );
    }

    #[test]
    fn pe_decoder_rejects_import_dir_tls_dir_dllmain_and_rwx_section() {
        let valid_pe = compile_omega_shared_library(TargetProfile::WindowsX64, "clean_pe", 3);
        assert!(decode_self_contained_native_image(TargetProfile::WindowsX64, &valid_pe).is_ok());

        let pe_offset = u32::from_le_bytes(valid_pe[0x3c..0x40].try_into().unwrap()) as usize;
        let opt_offset = pe_offset + 24;
        let opt_size =
            u16::from_le_bytes(valid_pe[pe_offset + 20..pe_offset + 22].try_into().unwrap())
                as usize;

        // 1. Non-empty Import Directory (index 1).
        let mut with_imports = valid_pe.clone();
        let import_dir = opt_offset + 112 + 8;
        with_imports[import_dir..import_dir + 4].copy_from_slice(&0x2000u32.to_le_bytes());
        with_imports[import_dir + 4..import_dir + 8].copy_from_slice(&40u32.to_le_bytes());
        assert!(matches!(
            decode_self_contained_native_image(TargetProfile::WindowsX64, &with_imports),
            Err(NativeImageDecodeError::ForbiddenAmbientImport(_))
        ));

        // 2. Non-empty TLS Directory (index 9).
        let mut with_tls = valid_pe.clone();
        let tls_dir = opt_offset + 112 + 9 * 8;
        with_tls[tls_dir..tls_dir + 4].copy_from_slice(&0x2000u32.to_le_bytes());
        with_tls[tls_dir + 4..tls_dir + 8].copy_from_slice(&40u32.to_le_bytes());
        assert!(matches!(
            decode_self_contained_native_image(TargetProfile::WindowsX64, &with_tls),
            Err(NativeImageDecodeError::ForbiddenConstructorOrTls(_))
        ));

        // 3. Non-zero AddressOfEntryPoint (DllMain constructor).
        let mut with_dllmain = valid_pe.clone();
        with_dllmain[opt_offset + 16..opt_offset + 20].copy_from_slice(&0x1000u32.to_le_bytes());
        assert!(matches!(
            decode_self_contained_native_image(TargetProfile::WindowsX64, &with_dllmain),
            Err(NativeImageDecodeError::ForbiddenConstructorOrTls(_))
        ));

        // 4. Writable + executable first section header.
        let mut with_rwx = valid_pe;
        let first_sec = opt_offset + opt_size;
        let flags =
            u32::from_le_bytes(with_rwx[first_sec + 36..first_sec + 40].try_into().unwrap())
                | PE_SCN_MEM_WRITE
                | PE_SCN_MEM_EXECUTE;
        with_rwx[first_sec + 36..first_sec + 40].copy_from_slice(&flags.to_le_bytes());
        assert_eq!(
            decode_self_contained_native_image(TargetProfile::WindowsX64, &with_rwx),
            Err(NativeImageDecodeError::ForbiddenWritableExecutableSegment)
        );
    }

    fn mutate_macho_command_id(bytes: &mut [u8], from_id: u32, to_id: u32) {
        let command_count = u32::from_le_bytes(bytes[16..20].try_into().unwrap()) as usize;
        let mut cursor = 32usize;
        for _ in 0..command_count {
            let cmd = u32::from_le_bytes(bytes[cursor..cursor + 4].try_into().unwrap());
            let cmdsize =
                u32::from_le_bytes(bytes[cursor + 4..cursor + 8].try_into().unwrap()) as usize;
            if cmd == from_id {
                bytes[cursor..cursor + 4].copy_from_slice(&to_id.to_le_bytes());
                return;
            }
            cursor += cmdsize;
        }
        panic!("Mach-O command {from_id:#x} not found");
    }
}
