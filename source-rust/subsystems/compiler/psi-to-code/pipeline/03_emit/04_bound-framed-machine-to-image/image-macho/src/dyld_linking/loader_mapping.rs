// Reparses emitted Mach-O headers, load commands, segments, sections, and
// file-backed bytes to verify the exact loader mapping contract.

use diagnostics::Diagnostic;
use image::FinalImageLayout;

use crate::file_layout::constants::MACHO_EXECUTABLE_BASE;
use crate::isa::MachoIsa;

fn invalid() -> Diagnostic {
    Diagnostic::error("Mach-O loader mapping differs from the supported final image")
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

pub(crate) fn region(bytes: &[u8], offset: usize, count: usize) -> Result<&[u8], Diagnostic> {
    bytes
        .get(offset..offset.checked_add(count).ok_or_else(invalid)?)
        .ok_or_else(invalid)
}

pub(crate) fn word(bytes: &[u8], offset: usize) -> Result<u32, Diagnostic> {
    Ok(u32::from_le_bytes(
        region(bytes, offset, 4)?
            .try_into()
            .map_err(|_| invalid())?,
    ))
}

pub(crate) fn wide(bytes: &[u8], offset: usize) -> Result<u64, Diagnostic> {
    Ok(u64::from_le_bytes(
        region(bytes, offset, 8)?
            .try_into()
            .map_err(|_| invalid())?,
    ))
}

fn end(start: u64, count: u64) -> Result<u64, Diagnostic> {
    start.checked_add(count).ok_or_else(invalid)
}

fn aligned(value: u64, alignment: u64) -> Result<u64, Diagnostic> {
    if alignment == 0 {
        return Err(invalid());
    }
    Ok(end(value, alignment - 1)? & !(alignment - 1))
}

struct Segment<'bytes> {
    sections: &'bytes [u8], // Raw contiguous `section_64` records (80 bytes each).
    address: u64,           // Page-aligned virtual start address (`vmaddr`).
    memory_size: u64,       // Page-aligned virtual span (`vmsize >= file_size`).
    file_offset: u64,       // Page-aligned file offset (`fileoff`).
    file_size: u64,         // File-backed byte count (`filesize`).
}

impl<'bytes> Segment<'bytes> {
    fn read(
        command: &'bytes [u8],
        protection: u32,
        bytes: &[u8],
        page_size: u64,
    ) -> Result<Self, Diagnostic> {
        let count = usize::try_from(word(command, 64)?).map_err(|_| invalid())?;
        let section_bytes = count.checked_mul(80).ok_or_else(invalid)?;
        if command.len() != 72usize.checked_add(section_bytes).ok_or_else(invalid)?
            || word(command, 56)? != protection
            || word(command, 60)? != protection
            || word(command, 68)? != 0
        {
            return Err(invalid());
        }
        let segment = Self {
            sections: region(command, 72, section_bytes)?,
            address: wide(command, 24)?,
            memory_size: wide(command, 32)?,
            file_offset: wide(command, 40)?,
            file_size: wide(command, 48)?,
        };
        debug_assert!(page_size.is_power_of_two());
        let page_mask = page_size - 1;
        if ((segment.address | segment.memory_size | segment.file_offset) & page_mask) != 0
            || segment.file_size > segment.memory_size
            || end(segment.file_offset, segment.file_size)? > bytes.len() as u64
        {
            return Err(invalid());
        }
        end(segment.address, segment.memory_size)?;
        Ok(segment)
    }
}

pub fn validate_macho_loader_mapping(
    bytes: &[u8],
    layout: FinalImageLayout,
    final_text: &[u8],
    final_data: &[u8],
    bss_bytes: usize,
    target: target::NativeTarget,
    stack_size: u64,
) -> Result<(), Diagnostic> {
    validate_macho_container_mapping(
        bytes,
        layout,
        final_text,
        final_data,
        bss_bytes,
        crate::isa::macho_isa_for(target)?,
        crate::Container::Executable { stack_size },
        None,
    )
}

pub(crate) fn validate_macho_container_mapping(
    bytes: &[u8],
    layout: FinalImageLayout,
    final_text: &[u8],
    final_data: &[u8],
    bss_bytes: usize,
    isa: MachoIsa,
    container: crate::Container<'_>,
    expected_platform: Option<target::MachoPlatform>,
) -> Result<(), Diagnostic> {
    let identity = container.identity();
    let page_size = isa.page_size();
    if word(bytes, 0)? != 0xfeed_facf
        || word(bytes, 4)? != isa.cpu_type()
        || word(bytes, 8)? != isa.cpu_subtype()
        || word(bytes, 12)? != if identity.is_some() { 6 } else { 2 }
        || word(bytes, 24)? != if identity.is_some() { 0x85 } else { 0x20_0085 }
        || word(bytes, 28)? != 0
    {
        return Err(invalid());
    }
    let commands_size = usize::try_from(word(bytes, 20)?).map_err(|_| invalid())?;
    let commands = region(bytes, 32, commands_size)?;
    let command_count = usize::try_from(word(bytes, 16)?).map_err(|_| invalid())?;
    if command_count > commands.len() / 8 {
        return Err(invalid());
    }
    let mut segments: [Option<Segment<'_>>; 4] = [None, None, None, None];
    let mut singletons = 0u16;
    let mut dylib_count = 0usize;
    let mut entry_file_offset = None;
    let mut cursor = 0usize;
    for _ in 0..command_count {
        let size = usize::try_from(word(commands, cursor.checked_add(4).ok_or_else(invalid)?)?)
            .map_err(|_| invalid())?;
        if size < 8 || !size.is_multiple_of(8) {
            return Err(invalid());
        }
        let command = region(commands, cursor, size)?;
        match word(command, 0)? {
            0x19 => {
                let (slot, protection) = match region(command, 8, 16)? {
                    b"__PAGEZERO\0\0\0\0\0\0" => (0, 0),
                    b"__TEXT\0\0\0\0\0\0\0\0\0\0" => (1, 5),
                    b"__DATA\0\0\0\0\0\0\0\0\0\0" => (2, 3),
                    b"__LINKEDIT\0\0\0\0\0\0" => (3, 1),
                    _ => return Err(invalid()),
                };
                if segments[slot]
                    .replace(Segment::read(command, protection, bytes, page_size)?)
                    .is_some()
                {
                    return Err(invalid());
                }
            }
            0xc => {
                if size < 32 || word(command, 8)? != 24 || !command[24..].contains(&0) {
                    return Err(invalid());
                }
                dylib_count += 1;
            }
            0xd => {
                let expected = identity.ok_or_else(invalid)?;
                if singletons & (1 << 8) != 0
                    || size != expected.command_size()?
                    || word(command, 8)? != 24
                    || word(command, 12)? != expected.timestamp
                    || word(command, 16)? != expected.current_version
                    || word(command, 20)? != expected.compatibility_version
                    || region(command, 24, expected.path.len())? != expected.path.as_ref()
                    || command[24 + expected.path.len()..]
                        .iter()
                        .any(|byte| *byte != 0)
                {
                    return Err(invalid());
                }
                singletons |= 1 << 8;
            }
            0x8000_0033 => {
                if identity.is_none() || size != 16 || singletons & (1 << 9) != 0 {
                    return Err(invalid());
                }
                let offset = usize::try_from(word(command, 8)?).map_err(|_| invalid())?;
                let count = usize::try_from(word(command, 12)?).map_err(|_| invalid())?;
                if count == 0 {
                    return Err(invalid());
                }
                region(bytes, offset, count)?;
                singletons |= 1 << 9;
            }
            kind => {
                let (bit, expected_size) = match kind {
                    0xe => (0, 32),
                    0x1b => (1, 24),
                    0x32 => (2, 32),
                    0x8000_0028 => (3, 24),
                    0x8000_0022 => (4, 48),
                    0x2 => (5, 24),
                    0xb => (6, 80),
                    0x1d => (7, 16),
                    _ => return Err(invalid()),
                };
                if (identity.is_some() && matches!(kind, 0xe | 0x8000_0028))
                    || size != expected_size
                    || singletons & (1 << bit) != 0
                {
                    return Err(invalid());
                }
                singletons |= 1 << bit;
                if kind == 0x32 {
                    let platform_id = word(command, 8)?;
                    let allowed = match expected_platform {
                        Some(platform) => platform_id == platform.build_version_platform_id(),
                        None => matches!(platform_id, 1 | 2 | 7),
                    };
                    if !allowed {
                        return Err(invalid());
                    }
                }
                if kind == 0xe
                    && (word(command, 8)? != 12 || region(command, 12, 14)? != b"/usr/lib/dyld\0")
                {
                    return Err(invalid());
                }
                if kind == 0x8000_0028 {
                    let stack_size = wide(command, 16)?;
                    if stack_size != container.stack_size()
                        || !stack_size.is_multiple_of(target::LOADER_STACK_HEADROOM_BYTES)
                        || stack_size > i64::MAX as u64
                    {
                        return Err(invalid());
                    }
                    entry_file_offset = Some(wide(command, 8)?);
                }
                if kind == 0x8000_0022 {
                    let rebase_off = usize::try_from(word(command, 8)?).map_err(|_| invalid())?;
                    let rebase_size = usize::try_from(word(command, 12)?).map_err(|_| invalid())?;
                    let bind_off = usize::try_from(word(command, 16)?).map_err(|_| invalid())?;
                    let bind_size = usize::try_from(word(command, 20)?).map_err(|_| invalid())?;
                    region(bytes, rebase_off, rebase_size)?;
                    region(bytes, bind_off, bind_size)?;
                }
                if kind == 0x2 {
                    let symoff = usize::try_from(word(command, 8)?).map_err(|_| invalid())?;
                    let nsyms = usize::try_from(word(command, 12)?).map_err(|_| invalid())?;
                    let stroff = usize::try_from(word(command, 16)?).map_err(|_| invalid())?;
                    let strsize = usize::try_from(word(command, 20)?).map_err(|_| invalid())?;
                    if nsyms == 0 {
                        if symoff != 0 || stroff != 0 || strsize != 0 {
                            return Err(invalid());
                        }
                    } else {
                        let symbol_bytes = nsyms.checked_mul(16).ok_or_else(invalid)?;
                        region(bytes, symoff, symbol_bytes)?;
                        region(bytes, stroff, strsize)?;
                    }
                }
                if kind == 0xb {
                    let nlocal = word(command, 12)?;
                    if word(command, 8)? != 0
                        || word(command, 16)? != nlocal
                        || word(command, 20)? != 0
                        || word(command, 24)? != nlocal
                        || word(command, 28)? != 0
                        || command[32..].iter().any(|byte| *byte != 0)
                    {
                        return Err(invalid());
                    }
                }
                if kind == 0x1d {
                    let code_signature_offset =
                        usize::try_from(word(command, 8)?).map_err(|_| invalid())?;
                    let signature_size =
                        usize::try_from(word(command, 12)?).map_err(|_| invalid())?;
                    if signature_size == 0 {
                        return Err(invalid());
                    }
                    region(bytes, code_signature_offset, signature_size)?;
                }
            }
        }
        cursor = cursor.checked_add(size).ok_or_else(invalid)?;
    }
    // Singleton command presence bitmask: bits 0..=9 map to `LC_LOAD_DYLINKER`,
    // `LC_UUID`, `LC_BUILD_VERSION`, `LC_MAIN`, `LC_DYLD_INFO_ONLY` (optional),
    // `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_CODE_SIGNATURE`, `LC_ID_DYLIB`, and
    // `LC_DYLD_EXPORTS_TRIE`. Dylibs require `0x3e6` (bits 1,2,5,6,7,8,9);
    // executables require `0xef` (bits 0,1,2,3,5,6,7).
    let required_singletons = if identity.is_some() { 0x3e6 } else { 0xef };
    if cursor != commands.len()
        || singletons & required_singletons != required_singletons
        || dylib_count == 0
    {
        return Err(invalid());
    }
    let [pagezero, Some(text), data, Some(linkedit)] = segments else {
        return Err(invalid());
    };
    match (identity, pagezero) {
        (None, Some(pagezero))
            if pagezero.address == 0
                && pagezero.memory_size == MACHO_EXECUTABLE_BASE
                && pagezero.file_offset == 0
                && pagezero.file_size == 0
                && pagezero.sections.is_empty() => {}
        (Some(_), None) => {}
        _ => return Err(invalid()),
    }
    if text.address != MACHO_EXECUTABLE_BASE
        || text.file_offset != 0
        || text.memory_size != text.file_size
        || text.sections.len() != 80
    {
        return Err(invalid());
    }
    let text_file = layout
        .text_address
        .checked_sub(text.address)
        .ok_or_else(invalid)?;
    if text_file != aligned(end(32, commands_size as u64)?, 16)?
        || text.file_size != aligned(end(text_file, final_text.len() as u64)?, page_size)?
    {
        return Err(invalid());
    }
    validate_section(
        text.sections,
        b"__text\0\0\0\0\0\0\0\0\0\0",
        b"__TEXT\0\0\0\0\0\0\0\0\0\0",
        layout.text_address,
        final_text.len() as u64,
        text_file,
        0x8000_0400,
    )?;
    if word(text.sections, 52)? != 2 {
        return Err(invalid());
    }
    compare_file(bytes, text_file, final_text)?;
    if identity.is_none() {
        let entry = entry_file_offset.ok_or_else(invalid)?;
        let entry_align = isa.entry_alignment();
        debug_assert!(entry_align.is_power_of_two());
        if entry < text_file
            || end(entry, entry_align)? > end(text_file, final_text.len() as u64)?
            || (entry & (entry_align - 1)) != 0
        {
            return Err(invalid());
        }
    }
    let text_end = end(text.address, text.memory_size)?;
    let mut mapped_end = text_end;
    let mut file_end = text.file_size;
    if let Some(data) = data {
        if final_data.is_empty() && bss_bytes == 0 {
            return Err(invalid());
        }
        if data.address != text_end
            || data.address != layout.data_address
            || data.file_offset != text.file_size
            || data.file_size != final_data.len() as u64
            || data.sections.len()
                != 80 * (usize::from(!final_data.is_empty()) + usize::from(bss_bytes != 0))
        {
            return Err(invalid());
        }
        let mut sections = data.sections.as_chunks::<80>().0.iter();
        if !final_data.is_empty() {
            let section = sections.next().ok_or_else(invalid)?;
            validate_section(
                section,
                b"__data\0\0\0\0\0\0\0\0\0\0",
                b"__DATA\0\0\0\0\0\0\0\0\0\0",
                data.address,
                data.file_size,
                data.file_offset,
                0,
            )?;
            if word(section, 52)? != 3 {
                return Err(invalid());
            }
        }
        let initialized_end = end(data.address, data.file_size)?;
        let storage_end = if bss_bytes != 0 {
            let section = sections.next().ok_or_else(invalid)?;
            validate_section(
                section,
                b"__bss\0\0\0\0\0\0\0\0\0\0\0",
                b"__DATA\0\0\0\0\0\0\0\0\0\0",
                layout.bss_address,
                bss_bytes as u64,
                0,
                1,
            )?;
            let alignment = 1u64.checked_shl(word(section, 52)?).ok_or_else(invalid)?;
            if layout.bss_address != aligned(initialized_end, alignment)? {
                return Err(invalid());
            }
            let storage_end = end(layout.bss_address, bss_bytes as u64)?;
            // When `__data` ends mid-page, the kernel maps the remainder of that
            // file page into the start of `__bss`; verify those file bytes are zero.
            let mapped_file_end = end(data.address, aligned(data.file_size, page_size)?)?;
            let tail_end = storage_end.min(mapped_file_end);
            if tail_end > layout.bss_address {
                let tail_offset = end(data.file_offset, layout.bss_address - data.address)?;
                let tail = region(
                    bytes,
                    usize::try_from(tail_offset).map_err(|_| invalid())?,
                    usize::try_from(tail_end - layout.bss_address).map_err(|_| invalid())?,
                )?;
                if tail.iter().any(|byte| *byte != 0) {
                    return Err(invalid());
                }
            }
            storage_end
        } else {
            initialized_end
        };
        mapped_end = end(data.address, data.memory_size)?;
        let required_end = aligned(storage_end, page_size)?;
        if mapped_end < required_end || (bss_bytes != 0 && mapped_end != required_end) {
            return Err(invalid());
        }
        compare_file(bytes, data.file_offset, final_data)?;
        file_end = end(data.file_offset, data.file_size)?;
    } else if !final_data.is_empty() || bss_bytes != 0 {
        return Err(invalid());
    }
    if linkedit.address != mapped_end
        || !linkedit.sections.is_empty()
        || linkedit.file_offset != aligned(file_end, page_size)?
        || end(linkedit.file_offset, linkedit.file_size)? != bytes.len() as u64
        || linkedit.memory_size != aligned(linkedit.file_size, page_size)?
    {
        return Err(invalid());
    }
    Ok(())
}

fn validate_section(
    section: &[u8],
    name: &[u8; 16],
    segment: &[u8; 16],
    address: u64,
    size: u64,
    file_offset: u64,
    flags: u32,
) -> Result<(), Diagnostic> {
    if region(section, 0, 16)? != name
        || region(section, 16, 16)? != segment
        || wide(section, 32)? != address
        || wide(section, 40)? != size
        || u64::from(word(section, 48)?) != file_offset
        || word(section, 64)? != flags
        || word(section, 56)? != 0
        || word(section, 60)? != 0
        || section[68..].iter().any(|byte| *byte != 0)
    {
        return Err(invalid());
    }
    Ok(())
}

fn compare_file(bytes: &[u8], offset: u64, expected: &[u8]) -> Result<(), Diagnostic> {
    if region(
        bytes,
        usize::try_from(offset).map_err(|_| invalid())?,
        expected.len(),
    )? != expected
    {
        return Err(invalid());
    }
    Ok(())
}
