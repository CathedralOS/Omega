// We prepare and validate hosted `Unit` program entry shims and provide container-level entry
// verification across PE32+, ELF64, and Mach-O 64-bit images.
//
// `prepare` checks installed root stack provisions and dispatches to `physical_entry::prepare` or
// `hosted_program::prepare`. After final image emission, `validate_unit_shim` splits by stack
// custody: `owned_stack` verifies fixed BSS-backed stack switches when `StackDemand` has a
// finite ceiling. `loader_stack` verifies OS entry shims, including Linux
// guarded stacks with separate space for hosted calls.
//
// `pe_entry_points_to`, `elf_entry_points_to`, and `main_points_to` independently parse the
// emitted container headers to confirm the OS loader enters at the exact shim offset and bytes.

mod loader_stack;

mod owned_stack;

use diagnostics::Diagnostic;
use native_object::{
    ObjectPlan, ObjectSymbolHandle, SectionKind, SymbolKind, SymbolPlan, SymbolSection,
};

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct EntryShim {
    pub(crate) surface: EntrySurface,
    pub(crate) symbol: ObjectSymbolHandle, // Function symbol inserted at the end of `.text`.
    pub(crate) offset: usize,              // Byte offset of the shim within `.text`.
    pub(crate) stack: Option<owned_stack::HostedUnitStackPlan>, // Present only for `ProvisionedUnit`.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EntrySurface {
    Physical,
    ProvisionedUnit,
    DarwinReceiver,
    LinuxReceiver,
    LinuxArguments,
    LinuxArm64Receiver,
    WindowsReceiver,
    DarwinUnit,
    DarwinX86_64Unit,
    WindowsUnit,
    WindowsArm64Unit,
    LinuxUnit,
    LinuxArm64Unit,
    HostedCohort,
}

impl EntrySurface {
    pub(crate) const fn shim(self, symbol: ObjectSymbolHandle, offset: usize) -> EntryShim {
        EntryShim {
            surface: self,
            symbol,
            offset,
            stack: None,
        }
    }
}

impl EntryShim {
    pub(crate) const fn symbol_offset(&self) -> (ObjectSymbolHandle, usize) {
        (self.symbol, self.offset)
    }
    pub(crate) fn with_stack(
        mut self,
        demand: crate::StackDemand,
        partitions: crate::entries::hosted_entry_storage::HostedEntryPartitions,
    ) -> Self {
        self.surface = EntrySurface::ProvisionedUnit;
        self.stack = Some(owned_stack::HostedUnitStackPlan { demand, partitions });
        self
    }
}

pub(crate) struct PreparedEntry {
    pub object: ObjectPlan,
    pub text: Vec<u8>,
    pub relocations: native_object::RelocationPlan,
    pub shim: EntryShim,
}

pub(crate) struct PreparedParts<'a> {
    pub object: &'a ObjectPlan,
    pub text_bytes: &'a [u8],
    pub relocations: &'a native_object::RelocationPlan,
    pub entry_shim: Option<&'a EntryShim>,
}

pub(crate) fn prepared_parts<'a>(
    artifact: &'a crate::ObjectArtifact,
    prepared_entry: Option<&'a PreparedEntry>,
) -> PreparedParts<'a> {
    prepared_entry.map_or(
        PreparedParts {
            object: artifact.object(),
            text_bytes: artifact.text_bytes(),
            relocations: artifact.relocations(),
            entry_shim: None,
        },
        |prepared| PreparedParts {
            object: &prepared.object,
            text_bytes: prepared.text.as_slice(),
            relocations: &prepared.relocations,
            entry_shim: Some(&prepared.shim),
        },
    )
}

pub(crate) struct UnitEntryForm {
    pub(crate) name: &'static str,
    pub(crate) surface: EntrySurface,
    pub(crate) header_check: fn(&image::EmittedImageOutput, usize, &[u8]) -> bool,
    pub(crate) header_error: &'static str,
}

pub(crate) fn unit_entry_form(target: target::NativeTarget) -> Option<UnitEntryForm> {
    Some(if target == target::NativeTarget::macos_arm64() {
        UnitEntryForm {
            name: "omega_darwin_unit_entry",
            surface: EntrySurface::DarwinUnit,
            header_check: |output, offset, _expected| {
                main_points_to(&output.bytes, offset, target::NativeTarget::macos_arm64())
            },
            header_error: "Mach-O LC_MAIN does not select the exact Unit entry adapter",
        }
    } else if target == target::NativeTarget::macos_x64() {
        UnitEntryForm {
            name: "omega_darwin_x86_64_unit_entry",
            surface: EntrySurface::DarwinX86_64Unit,
            header_check: |output, offset, _expected| {
                main_points_to(&output.bytes, offset, target::NativeTarget::macos_x64())
            },
            header_error: "Mach-O LC_MAIN does not select the exact Darwin x86-64 Unit entry adapter",
        }
    } else if target == target::NativeTarget::windows_x64() {
        UnitEntryForm {
            name: "omega_windows_unit_entry",
            surface: EntrySurface::WindowsUnit,
            header_check: |output, offset, expected| {
                pe_entry_points_to(
                    &output.bytes,
                    target::NativeTarget::windows_x64(),
                    offset,
                    expected,
                )
            },
            header_error: "PE AddressOfEntryPoint does not select the exact Unit entry adapter",
        }
    } else if target == target::NativeTarget::windows_arm64() {
        UnitEntryForm {
            name: "omega_windows_arm64_unit_entry",
            surface: EntrySurface::WindowsArm64Unit,
            header_check: |output, offset, expected| {
                pe_entry_points_to(
                    &output.bytes,
                    target::NativeTarget::windows_arm64(),
                    offset,
                    expected,
                )
            },
            header_error: "PE AddressOfEntryPoint does not select the exact Windows ARM64 Unit entry adapter",
        }
    } else if target == target::NativeTarget::linux_x64() {
        UnitEntryForm {
            name: "omega_linux_x86_64_unit_entry",
            surface: EntrySurface::LinuxUnit,
            header_check: |output, offset, expected| {
                elf_entry_points_to(
                    &output.bytes,
                    62,
                    output.final_image_layout.text_address,
                    offset,
                    expected,
                )
            },
            header_error: "ELF e_entry does not select the exact Linux x86-64 Unit entry adapter",
        }
    } else if target == target::NativeTarget::linux_arm64() {
        UnitEntryForm {
            name: "omega_linux_arm64_unit_entry",
            surface: EntrySurface::LinuxArm64Unit,
            header_check: |output, offset, expected| {
                elf_entry_points_to(
                    &output.bytes,
                    183,
                    output.final_image_layout.text_address,
                    offset,
                    expected,
                )
            },
            header_error: "ELF e_entry does not select the exact Linux ARM64 Unit entry adapter",
        }
    } else {
        return None;
    })
}

pub(crate) fn prepare(
    artifact: &crate::ObjectArtifact,
) -> Result<Option<PreparedEntry>, Diagnostic> {
    crate::object_artifact::installed_stack::require_installed_root_provision(artifact).map_err(
        |error| {
            Diagnostic::error(error.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
        },
    )?;
    if artifact.physical_entry_binding().is_some() {
        return crate::entries::physical_entry::prepare(artifact).map(Some);
    }
    if artifact.cohort_dispatch.is_some() {
        return crate::hosted_cohort::prepare(artifact);
    }
    crate::hosted_program::prepare(artifact)
}

pub(crate) fn install_entry_shim_metadata(
    object: &mut ObjectPlan,
    offset: usize,
    byte_len: usize,
    name: &str,
    missing_text_section: &impl Fn() -> Diagnostic,
) -> Result<(ObjectSymbolHandle, usize), Diagnostic> {
    let section = object
        .layout
        .sections
        .iter()
        .find(|(_, row)| row.kind == SectionKind::Text)
        .map(|(handle, _)| handle)
        .ok_or_else(missing_text_section)?;
    object.layout.sections.get_mut(section).size = offset + byte_len;
    let symbol = object.layout.symbols.insert(SymbolPlan {
        name: name.into(),
        section: SymbolSection::Section(SectionKind::Text),
        offset,
        size: byte_len,
        kind: SymbolKind::Function,
    });
    object.layout.entry_symbol = symbol;
    Ok((symbol, offset))
}

pub(crate) fn unique_region(
    object: &ObjectPlan,
    symbol: ObjectSymbolHandle,
    offset: usize,
    byte_count: usize,
    output: &image::EmittedImageOutput,
) -> bool {
    let name = native_object::object_symbol_name(object, symbol);
    unique_region_in_slice(
        &output.executable_regions.regions,
        name,
        offset,
        byte_count,
        |region| {
            (
                region.origin,
                region.symbol.as_ref(),
                region.section_offset,
                region.byte_count,
            )
        },
    )
}

fn unique_region_in_slice<R>(
    regions: &[R],
    name: &str,
    offset: usize,
    byte_count: usize,
    fields: impl Fn(&R) -> (image::FinalExecutableRegionOrigin, &str, usize, usize),
) -> bool {
    let matches = |region: &R| {
        let (origin, symbol, section_offset, region_bytes) = fields(region);
        origin == image::FinalExecutableRegionOrigin::CompilerFunction
            && symbol == name
            && section_offset == offset
            && region_bytes == byte_count
    };
    if regions.is_sorted_by_key(|region| fields(region).2) {
        let start = regions.partition_point(|region| fields(region).2 < offset);
        return regions[start..]
            .iter()
            .take_while(|region| fields(region).2 == offset)
            .filter(|region| matches(region))
            .take(2)
            .count()
            == 1;
    }
    regions
        .iter()
        .filter(|region| matches(region))
        .take(2)
        .count()
        == 1
}

// The loader and private-stack checkers must resolve the very same import.
fn exit_thunk_offset(
    object: &ObjectPlan,
    exit: ObjectSymbolHandle,
    output: &image::EmittedImageOutput,
) -> Result<u64, Diagnostic> {
    let name = native_object::object_symbol_name(object, exit);
    let [offset] = super::hosted_receiver::instructions::resolve_import_thunk_addresses(
        &output.executable_regions.regions,
        0,
        &[name.to_owned()],
        &|| {
            Diagnostic::error("expected one ExitProcess thunk")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
        },
        |region| (region.origin, region.symbol.as_ref(), region.section_offset),
    )?;
    Ok(offset)
}

pub(crate) fn validate_unit_shim(
    shim: &EntryShim,
    artifact: &crate::ObjectArtifact,
    object: &ObjectPlan,
    text: &[u8],
    relocations: &native_object::RelocationPlan,
    output: &image::EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let form = unit_entry_form(artifact.target).ok_or_else(|| {
        Diagnostic::error("Unit entry has no mechanics row")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
    })?;
    if shim.surface == EntrySurface::ProvisionedUnit {
        owned_stack::validate(&form, artifact, object, text, shim, output)
    } else {
        loader_stack::validate(&form, artifact, object, text, relocations, shim, output)
    }
}

// Parses PE32+ (`0x20b`) headers to confirm `AddressOfEntryPoint` lands at `.text + shim_offset`
// and that the raw file bytes at `PointerToRawData + shim_offset` match `expected_shim`.
pub(crate) fn pe_entry_points_to(
    bytes: &[u8],
    target: target::NativeTarget,
    shim_offset: usize,
    expected_shim: &[u8],
) -> bool {
    fn word16(bytes: &[u8], offset: usize) -> Option<u16> {
        crate::codec_bytes::u16_at(bytes, offset)
    }
    fn word32(bytes: &[u8], offset: usize) -> Option<u32> {
        crate::codec_bytes::u32_at(bytes, offset)
    }
    let expected_machine = match (target.object_format, target.architecture) {
        (target::ObjectFormat::Coff, target::Architecture::X86_64) => 0x8664,
        (target::ObjectFormat::Coff, target::Architecture::Aarch64) => 0xaa64,
        _ => return false,
    };
    if bytes.get(0..2) != Some(b"MZ") {
        return false;
    }
    let Some(pe) = word32(bytes, 0x3c).and_then(|pe| usize::try_from(pe).ok()) else {
        return false;
    };
    let Some(coff) = pe.checked_add(4) else {
        return false;
    };
    if bytes.get(pe..coff) != Some(b"PE\0\0") {
        return false;
    }
    if word16(bytes, coff) != Some(expected_machine) {
        return false;
    }
    let Some(sections) = word16(bytes, coff + 2) else {
        return false;
    };
    let Some(optional_size) = word16(bytes, coff + 16) else {
        return false;
    };
    let Some(optional) = coff.checked_add(20) else {
        return false;
    };
    if word16(bytes, optional) != Some(0x20b) {
        return false;
    }
    let Some(entry_rva) = word32(bytes, optional + 16) else {
        return false;
    };
    let Some(first_section) = optional.checked_add(usize::from(optional_size)) else {
        return false;
    };
    let Some(sections_end) = usize::from(sections)
        .checked_mul(40)
        .and_then(|size| first_section.checked_add(size))
        .filter(|end| *end <= bytes.len())
    else {
        return false;
    };
    let mut text = None;
    let mut header = first_section;
    while header < sections_end {
        if &bytes[header..header + 8] == b".text\0\0\0" {
            if text.is_some() {
                return false;
            }
            let Some(virtual_address) = word32(bytes, header + 12) else {
                return false;
            };
            let Some(raw_size) = word32(bytes, header + 16) else {
                return false;
            };
            let Some(raw_pointer) = word32(bytes, header + 20) else {
                return false;
            };
            text = Some((virtual_address, raw_size, raw_pointer));
        }
        header += 40;
    }
    let Some((virtual_address, raw_size, raw_pointer)) = text else {
        return false;
    };
    if u64::from(entry_rva) != u64::from(virtual_address).saturating_add(shim_offset as u64) {
        return false;
    }
    let Some(raw_start) = (raw_pointer as usize).checked_add(shim_offset) else {
        return false;
    };
    let Some(raw_end) = raw_start.checked_add(expected_shim.len()) else {
        return false;
    };
    if raw_end - (raw_pointer as usize) > raw_size as usize {
        return false;
    }
    bytes.get(raw_start..raw_end) == Some(expected_shim)
}

// Parses ELF64 little-endian `ET_EXEC` (`e_type == 2`) headers and executable `PT_LOAD`
// segments (`p_type == 1`, `PF_X`) to confirm `e_entry` matches `text_address + shim_offset`
// and the mapped file bytes match `expected_shim`.
pub(crate) fn elf_entry_points_to(
    bytes: &[u8],
    machine: u16,
    text_address: u64,
    shim_offset: usize,
    expected_shim: &[u8],
) -> bool {
    fn word16(bytes: &[u8], offset: usize) -> Option<u16> {
        crate::codec_bytes::u16_at(bytes, offset)
    }
    fn word32(bytes: &[u8], offset: usize) -> Option<u32> {
        crate::codec_bytes::u32_at(bytes, offset)
    }
    fn word64(bytes: &[u8], offset: usize) -> Option<u64> {
        crate::codec_bytes::u64_at(bytes, offset)
    }
    if bytes.get(0..6) != Some(&[0x7f, b'E', b'L', b'F', 2, 1])
        || word16(bytes, 16) != Some(2)
        || word16(bytes, 18) != Some(machine)
    {
        return false;
    }
    let Some(entry) = word64(bytes, 24) else {
        return false;
    };
    if entry != text_address.saturating_add(shim_offset as u64) {
        return false;
    }
    let Some(program_headers) = word64(bytes, 32).and_then(|value| usize::try_from(value).ok())
    else {
        return false;
    };
    let Some(header_size) = word16(bytes, 54).map(usize::from) else {
        return false;
    };
    let Some(header_count) = word16(bytes, 56).map(usize::from) else {
        return false;
    };
    let shim_file_offset = (0..header_count).find_map(|index| {
        let header = program_headers.checked_add(index.checked_mul(header_size)?)?;
        let kind = word32(bytes, header)?;
        if kind != 1 {
            return None;
        }
        let flags = word32(bytes, header.checked_add(4)?)?;
        if flags & 1 == 0 {
            return None;
        }
        let segment_address = word64(bytes, header.checked_add(16)?)?;
        let segment_file_size = word64(bytes, header.checked_add(32)?)?;
        if entry < segment_address || entry >= segment_address.checked_add(segment_file_size)? {
            return None;
        }
        let segment_offset = word64(bytes, header.checked_add(8)?)?;
        let file_offset = segment_offset.checked_add(entry - segment_address)?;
        usize::try_from(file_offset).ok()
    });
    let Some(shim_file_offset) = shim_file_offset else {
        return false;
    };
    let Some(shim_file_end) = shim_file_offset.checked_add(expected_shim.len()) else {
        return false;
    };
    bytes.get(shim_file_offset..shim_file_end) == Some(expected_shim)
}

// Parses 64-bit Mach-O (`0xfeed_facf`) load commands to confirm the unique `LC_MAIN`
// (`0x8000_0028`) entry offset equals `LC_SEGMENT_64` (`0x19`) `__text.offset + shim_offset`.
pub(crate) fn main_points_to(
    bytes: &[u8],
    shim_offset: usize,
    target: target::NativeTarget,
) -> bool {
    fn word(bytes: &[u8], offset: usize) -> Option<u32> {
        crate::codec_bytes::u32_at(bytes, offset)
    }
    let cpu_type = if target == target::NativeTarget::macos_arm64() {
        0x0100_000c
    } else if target == target::NativeTarget::macos_x64() {
        0x0100_0007
    } else {
        return false;
    };
    if word(bytes, 0) != Some(0xfeed_facf) || word(bytes, 4) != Some(cpu_type) {
        return false;
    }
    let Some(count) = word(bytes, 16) else {
        return false;
    };
    let Some(commands_end) = word(bytes, 20)
        .and_then(|size| 32usize.checked_add(size as usize))
        .filter(|end| *end <= bytes.len())
    else {
        return false;
    };
    let mut cursor = 32usize;
    let mut entry = None;
    let mut text = None;
    for _ in 0..count {
        let Some(command) = word(bytes, cursor) else {
            return false;
        };
        let Some(size) = word(bytes, cursor + 4).and_then(|size| usize::try_from(size).ok()) else {
            return false;
        };
        let Some(end) = cursor
            .checked_add(size)
            .filter(|end| size >= 8 && size.is_multiple_of(8) && *end <= commands_end)
        else {
            return false;
        };
        if command == 0x8000_0028 {
            if entry.is_some() || size != 24 {
                return false;
            }
            entry = crate::codec_bytes::u64_at(bytes, cursor + 8);
        } else if command == 0x19 {
            if size < 72 {
                return false;
            }
            let Some(sections) = word(bytes, cursor + 64) else {
                return false;
            };
            if (sections as usize)
                .checked_mul(80)
                .and_then(|total| total.checked_add(72))
                != Some(size)
            {
                return false;
            }
            let mut section = cursor + 72;
            while section < end {
                if &bytes[section..section + 16] == b"__text\0\0\0\0\0\0\0\0\0\0" {
                    if text.is_some() {
                        return false;
                    }
                    text = word(bytes, section + 48).map(u64::from);
                }
                section += 80;
            }
        }
        cursor = end;
    }
    cursor == commands_end
        && entry.is_some()
        && entry == text.and_then(|text| text.checked_add(shim_offset as u64))
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod unique_region_tests {
    use super::unique_region_in_slice;
    use image::FinalExecutableRegionOrigin;

    type Row = (FinalExecutableRegionOrigin, &'static str, usize, usize);

    fn fields(row: &Row) -> (FinalExecutableRegionOrigin, &str, usize, usize) {
        (row.0, row.1, row.2, row.3)
    }

    #[test]
    fn unique_region_in_slice_handles_sorted_duplicates_and_unsorted_tables() {
        let sorted: [Row; 4] = [
            (FinalExecutableRegionOrigin::CompilerFunction, "a", 0, 16),
            (FinalExecutableRegionOrigin::ImportThunk, "entry", 16, 20),
            (
                FinalExecutableRegionOrigin::CompilerFunction,
                "entry",
                16,
                20,
            ),
            (FinalExecutableRegionOrigin::CompilerFunction, "b", 64, 8),
        ];
        assert!(unique_region_in_slice(&sorted, "entry", 16, 20, fields));
        assert!(!unique_region_in_slice(&sorted, "entry", 16, 24, fields));
        assert!(!unique_region_in_slice(&sorted, "missing", 16, 20, fields));

        let sorted_dup: [Row; 2] = [
            (
                FinalExecutableRegionOrigin::CompilerFunction,
                "entry",
                16,
                20,
            ),
            (
                FinalExecutableRegionOrigin::CompilerFunction,
                "entry",
                16,
                20,
            ),
        ];
        assert!(!unique_region_in_slice(
            &sorted_dup,
            "entry",
            16,
            20,
            fields
        ));

        let unsorted: [Row; 2] = [
            (FinalExecutableRegionOrigin::CompilerFunction, "b", 64, 8),
            (
                FinalExecutableRegionOrigin::CompilerFunction,
                "entry",
                16,
                20,
            ),
        ];
        assert!(unique_region_in_slice(&unsorted, "entry", 16, 20, fields));
    }
}
