// Zero-allocation, fail-closed in-place binary image verifier for ELF64, PE32+,
// and Mach-O 64-bit containers (`#![forbid(unsafe_code)]`, Mark 3 M25 win:
// `wiki/drafts/designs/mark3/30_m25_psi_opts_deadlock_eval_objverify.md`).
//
// We walk container headers, program/section tables, and Mach-O load commands
// directly over `&[u8]` with zero heap allocations and no hard section/segment
// caps, checking magic/architecture, file and virtual bounds, power-of-two
// alignment, W^X enforcement, pairwise non-overlapping virtual and file ranges,
// entry-point containment inside executable bytes, and Mach-O `LC_CODE_SIGNATURE`
// superblob magic (`0xFADE_0CC0`).

#![forbid(unsafe_code)]

use std::fmt;
use target::Architecture;

/// Container format recognized by [`verify_binary_image`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifiedImageFormat {
    Elf64,
    Pe64,
    Macho64,
}

/// Summary returned when an emitted binary image passes all structural checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedImageSummary {
    pub format: VerifiedImageFormat,
    pub architecture: Architecture,
    pub region_count: usize,
    pub entry_point: u64,
    pub image_byte_count: usize,
}

/// Fail-closed structural verification error (zero heap allocations).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImageVerificationError {
    TruncatedHeader,
    InvalidMagic,
    UnsupportedMachine,
    InvalidHeaderLayout,
    OutOfBoundsRegion,
    InvalidAlignment,
    WriteExecuteViolation,
    OverlappingRegions,
    InvalidEntryPoint,
    InvalidCodeSignature,
}

impl fmt::Display for ImageVerificationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let message = match self {
            Self::TruncatedHeader => "binary image header is truncated",
            Self::InvalidMagic => "binary image magic bytes are invalid",
            Self::UnsupportedMachine => "binary image targets an unsupported architecture",
            Self::InvalidHeaderLayout => "binary image header table geometry is invalid",
            Self::OutOfBoundsRegion => {
                "binary image section or segment exceeds file or image bounds"
            }
            Self::InvalidAlignment => "binary image section or segment alignment is invalid",
            Self::WriteExecuteViolation => {
                "binary image maps a region both writable and executable"
            }
            Self::OverlappingRegions => "binary image contains overlapping sections or segments",
            Self::InvalidEntryPoint => "binary image entry point lies outside executable code",
            Self::InvalidCodeSignature => "Mach-O code signature command or superblob is invalid",
        };
        formatter.write_str(message)
    }
}

impl std::error::Error for ImageVerificationError {}

#[inline]
fn read_field<const WIDTH: usize>(
    bytes: &[u8],
    offset: usize,
) -> Result<&[u8; WIDTH], ImageVerificationError> {
    bytes
        .get(offset..)
        .and_then(|tail| tail.first_chunk())
        .ok_or(ImageVerificationError::TruncatedHeader)
}

#[inline]
fn read_u16_le(bytes: &[u8], offset: usize) -> Result<u16, ImageVerificationError> {
    Ok(u16::from_le_bytes(*read_field(bytes, offset)?))
}

#[inline]
fn read_u32_le(bytes: &[u8], offset: usize) -> Result<u32, ImageVerificationError> {
    Ok(u32::from_le_bytes(*read_field(bytes, offset)?))
}

#[inline]
fn read_u32_be(bytes: &[u8], offset: usize) -> Result<u32, ImageVerificationError> {
    Ok(u32::from_be_bytes(*read_field(bytes, offset)?))
}

#[inline]
fn read_u64_le(bytes: &[u8], offset: usize) -> Result<u64, ImageVerificationError> {
    Ok(u64::from_le_bytes(*read_field(bytes, offset)?))
}

#[inline]
fn ranges_overlap(start_a: u64, len_a: u64, start_b: u64, len_b: u64) -> bool {
    if len_a == 0 || len_b == 0 {
        return false;
    }
    let end_a = start_a.saturating_add(len_a);
    let end_b = start_b.saturating_add(len_b);
    start_a < end_b && start_b < end_a
}

/// Auto-detect ELF64, PE32+, or Mach-O 64-bit from magic bytes and verify in place.
pub fn verify_binary_image(bytes: &[u8]) -> Result<VerifiedImageSummary, ImageVerificationError> {
    if bytes.len() < 4 {
        return Err(ImageVerificationError::TruncatedHeader);
    }
    if bytes.starts_with(b"\x7fELF") {
        verify_elf64_image(bytes)
    } else if bytes.starts_with(b"MZ") {
        verify_pe64_image(bytes)
    } else if read_u32_le(bytes, 0)? == 0xfeed_facf {
        verify_macho64_image(bytes)
    } else {
        Err(ImageVerificationError::InvalidMagic)
    }
}

/// Verify an ELF64 executable (`ET_EXEC`) or shared library (`ET_DYN`) in place.
pub fn verify_elf64_image(bytes: &[u8]) -> Result<VerifiedImageSummary, ImageVerificationError> {
    if bytes.len() < 64 {
        return Err(ImageVerificationError::TruncatedHeader);
    }
    if &bytes[0..4] != b"\x7fELF" {
        return Err(ImageVerificationError::InvalidMagic);
    }
    // ELFCLASS64 = 2, ELFDATA2LSB = 1, EV_CURRENT = 1.
    if bytes[4] != 2 || bytes[5] != 1 || bytes[6] != 1 {
        return Err(ImageVerificationError::InvalidHeaderLayout);
    }
    let e_type = read_u16_le(bytes, 16)?;
    if e_type != 2 && e_type != 3 {
        return Err(ImageVerificationError::InvalidHeaderLayout);
    }
    let architecture = match read_u16_le(bytes, 18)? {
        62 => Architecture::X86_64,
        183 => Architecture::Aarch64,
        243 => {
            // Only the scalar LP64D executable ABI is admitted. The flags
            // describe the calling convention even for integer-only images.
            if e_type != 2 || read_u32_le(bytes, 48)? != 0x4 {
                return Err(ImageVerificationError::InvalidHeaderLayout);
            }
            Architecture::Riscv64
        }
        _ => return Err(ImageVerificationError::UnsupportedMachine),
    };
    let e_entry = read_u64_le(bytes, 24)?;
    if matches!(architecture, Architecture::Aarch64 | Architecture::Riscv64)
        && !e_entry.is_multiple_of(4)
    {
        return Err(ImageVerificationError::InvalidEntryPoint);
    }
    let e_phoff = usize::try_from(read_u64_le(bytes, 32)?)
        .map_err(|_| ImageVerificationError::OutOfBoundsRegion)?;
    let e_shoff = usize::try_from(read_u64_le(bytes, 40)?)
        .map_err(|_| ImageVerificationError::OutOfBoundsRegion)?;
    let e_ehsize = usize::from(read_u16_le(bytes, 52)?);
    let e_phentsize = usize::from(read_u16_le(bytes, 54)?);
    let e_phnum = usize::from(read_u16_le(bytes, 56)?);
    let e_shentsize = usize::from(read_u16_le(bytes, 58)?);
    let e_shnum = usize::from(read_u16_le(bytes, 60)?);

    if e_ehsize < 64 || e_phnum == 0 || e_phentsize != 56 || e_phoff < e_ehsize {
        return Err(ImageVerificationError::InvalidHeaderLayout);
    }
    let ph_table_end = e_phoff
        .checked_add(
            e_phnum
                .checked_mul(e_phentsize)
                .ok_or(ImageVerificationError::OutOfBoundsRegion)?,
        )
        .ok_or(ImageVerificationError::OutOfBoundsRegion)?;
    if ph_table_end > bytes.len() {
        return Err(ImageVerificationError::OutOfBoundsRegion);
    }

    let mut load_count = 0usize;
    // On fixed-width 32-bit instruction ISAs (AArch64 and scalar LP64D RISC-V
    // without RVC) require a full 4-byte instruction word inside `p_filesz` so
    // `e_entry` cannot straddle into zero-fill BSS.
    let entry_width = if matches!(architecture, Architecture::Aarch64 | Architecture::Riscv64) {
        4
    } else {
        1
    };
    // Shared libraries (`ET_DYN == 3`) may omit an entry point (`e_entry == 0`).
    let mut entry_covered = e_type == 3 && e_entry == 0;
    let file_len = bytes.len() as u64;
    for index in 0..e_phnum {
        let ph = e_phoff + index * e_phentsize;
        let p_type = read_u32_le(bytes, ph)?;
        if p_type != 1 {
            continue;
        }
        load_count += 1;
        let p_flags = read_u32_le(bytes, ph + 4)?;
        let p_offset = read_u64_le(bytes, ph + 8)?;
        let p_vaddr = read_u64_le(bytes, ph + 16)?;
        let p_filesz = read_u64_le(bytes, ph + 32)?;
        let p_memsz = read_u64_le(bytes, ph + 40)?;
        let p_align = read_u64_le(bytes, ph + 48)?;

        // W^X: PF_W = 2, PF_X = 1.
        if (p_flags & 2) != 0 && (p_flags & 1) != 0 {
            return Err(ImageVerificationError::WriteExecuteViolation);
        }
        if p_filesz > p_memsz
            || p_offset
                .checked_add(p_filesz)
                .is_none_or(|end| end > file_len)
            || p_vaddr.checked_add(p_memsz).is_none()
        {
            return Err(ImageVerificationError::OutOfBoundsRegion);
        }
        // Linux ELF targets require 64 KiB (`0x1_0000`) PT_LOAD alignment and
        // segment separation (`wiki/spec/build/configuration.md`).
        if p_align != 0x1_0000 {
            return Err(ImageVerificationError::InvalidAlignment);
        }
        // ELF requires `p_offset ≡ p_vaddr (mod p_align)` so the loader can
        // mmap file pages directly at `p_vaddr`.
        if (p_offset & (p_align - 1)) != (p_vaddr & (p_align - 1)) {
            return Err(ImageVerificationError::InvalidAlignment);
        }
        if (p_flags & 1) != 0
            && e_entry >= p_vaddr
            && p_filesz.saturating_sub(e_entry - p_vaddr) >= entry_width
        {
            entry_covered = true;
        }
        // Pairwise non-overlap check against earlier PT_LOAD segments (zero allocation).
        for earlier in 0..index {
            let prev = e_phoff + earlier * e_phentsize;
            if read_u32_le(bytes, prev)? != 1 {
                continue;
            }
            let prev_offset = read_u64_le(bytes, prev + 8)?;
            let prev_vaddr = read_u64_le(bytes, prev + 16)?;
            let prev_filesz = read_u64_le(bytes, prev + 32)?;
            let prev_memsz = read_u64_le(bytes, prev + 40)?;
            if ranges_overlap(p_vaddr, p_memsz, prev_vaddr, prev_memsz)
                || ranges_overlap(p_offset, p_filesz, prev_offset, prev_filesz)
            {
                return Err(ImageVerificationError::OverlappingRegions);
            }
        }
    }
    if load_count == 0 {
        return Err(ImageVerificationError::InvalidHeaderLayout);
    }
    if !entry_covered {
        return Err(ImageVerificationError::InvalidEntryPoint);
    }

    if e_shnum > 0 {
        if e_shentsize != 64 || e_shoff < e_ehsize {
            return Err(ImageVerificationError::InvalidHeaderLayout);
        }
        let sh_table_end = e_shoff
            .checked_add(
                e_shnum
                    .checked_mul(e_shentsize)
                    .ok_or(ImageVerificationError::OutOfBoundsRegion)?,
            )
            .ok_or(ImageVerificationError::OutOfBoundsRegion)?;
        if sh_table_end > bytes.len() {
            return Err(ImageVerificationError::OutOfBoundsRegion);
        }
        for index in 0..e_shnum {
            let sh = e_shoff + index * e_shentsize;
            let sh_type = read_u32_le(bytes, sh + 4)?;
            let sh_offset = read_u64_le(bytes, sh + 24)?;
            let sh_size = read_u64_le(bytes, sh + 32)?;
            // `SHT_NOBITS == 8` (e.g. `.bss`) occupies no file bytes.
            if sh_type != 8
                && sh_offset
                    .checked_add(sh_size)
                    .is_none_or(|end| end > file_len)
            {
                return Err(ImageVerificationError::OutOfBoundsRegion);
            }
        }
    }

    Ok(VerifiedImageSummary {
        format: VerifiedImageFormat::Elf64,
        architecture,
        region_count: load_count,
        entry_point: e_entry,
        image_byte_count: bytes.len(),
    })
}

/// Verify a PE32+ executable or DLL image in place.
pub fn verify_pe64_image(bytes: &[u8]) -> Result<VerifiedImageSummary, ImageVerificationError> {
    if bytes.len() < 0x40 {
        return Err(ImageVerificationError::TruncatedHeader);
    }
    if &bytes[0..2] != b"MZ" {
        return Err(ImageVerificationError::InvalidMagic);
    }
    let pe_offset = read_u32_le(bytes, 0x3c)? as usize;
    if bytes.get(pe_offset..pe_offset.saturating_add(4)) != Some(b"PE\0\0") {
        return Err(ImageVerificationError::InvalidMagic);
    }
    let coff = pe_offset
        .checked_add(4)
        .ok_or(ImageVerificationError::OutOfBoundsRegion)?;
    let architecture = match read_u16_le(bytes, coff)? {
        0x8664 => Architecture::X86_64,
        0xaa64 => Architecture::Aarch64,
        _ => return Err(ImageVerificationError::UnsupportedMachine),
    };
    let section_count = usize::from(read_u16_le(bytes, coff + 2)?);
    let optional_size = usize::from(read_u16_le(bytes, coff + 16)?);
    let coff_characteristics = read_u16_le(bytes, coff + 18)?;
    if section_count == 0 || optional_size < 112 {
        return Err(ImageVerificationError::InvalidHeaderLayout);
    }
    let optional = coff
        .checked_add(20)
        .ok_or(ImageVerificationError::OutOfBoundsRegion)?;
    if read_u16_le(bytes, optional)? != 0x020b {
        return Err(ImageVerificationError::InvalidMagic);
    }
    let entry_rva = read_u32_le(bytes, optional + 16)?;
    let section_alignment = read_u32_le(bytes, optional + 32)?;
    let file_alignment = read_u32_le(bytes, optional + 36)?;
    let size_of_image = read_u32_le(bytes, optional + 56)?;
    let size_of_headers = read_u32_le(bytes, optional + 60)?;

    if !section_alignment.is_power_of_two()
        || !file_alignment.is_power_of_two()
        || section_alignment < file_alignment
    {
        return Err(ImageVerificationError::InvalidAlignment);
    }
    if (size_of_headers as usize) > bytes.len() || size_of_image < size_of_headers {
        return Err(ImageVerificationError::OutOfBoundsRegion);
    }

    let sections_offset = optional
        .checked_add(optional_size)
        .ok_or(ImageVerificationError::OutOfBoundsRegion)?;
    let sections_end = sections_offset
        .checked_add(
            section_count
                .checked_mul(40)
                .ok_or(ImageVerificationError::OutOfBoundsRegion)?,
        )
        .ok_or(ImageVerificationError::OutOfBoundsRegion)?;
    if sections_end > size_of_headers as usize || sections_end > bytes.len() {
        return Err(ImageVerificationError::OutOfBoundsRegion);
    }

    let file_len = bytes.len() as u64;
    if architecture == Architecture::Aarch64 && entry_rva != 0 && !entry_rva.is_multiple_of(4) {
        return Err(ImageVerificationError::InvalidEntryPoint);
    }
    let entry_width = if architecture == Architecture::Aarch64 {
        4
    } else {
        1
    };
    // IMAGE_FILE_DLL = 0x2000: only DLLs may omit an entry point (`entry_rva == 0`).
    let mut entry_covered = (coff_characteristics & 0x2000) != 0 && entry_rva == 0;
    for index in 0..section_count {
        let header = sections_offset + index * 40;
        let virtual_size = u64::from(read_u32_le(bytes, header + 8)?);
        let virtual_address = u64::from(read_u32_le(bytes, header + 12)?);
        let raw_size = u64::from(read_u32_le(bytes, header + 16)?);
        let raw_offset = u64::from(read_u32_le(bytes, header + 20)?);
        let characteristics = read_u32_le(bytes, header + 36)?;

        // W^X: IMAGE_SCN_MEM_WRITE = 0x8000_0000, IMAGE_SCN_MEM_EXECUTE = 0x2000_0000.
        if (characteristics & 0x8000_0000) != 0 && (characteristics & 0x2000_0000) != 0 {
            return Err(ImageVerificationError::WriteExecuteViolation);
        }
        if (virtual_address & u64::from(section_alignment - 1)) != 0 {
            return Err(ImageVerificationError::InvalidAlignment);
        }
        let span_rva = virtual_size.max(raw_size);
        if virtual_address < u64::from(size_of_headers)
            || virtual_address
                .checked_add(span_rva)
                .is_none_or(|end| end > u64::from(size_of_image))
        {
            return Err(ImageVerificationError::OutOfBoundsRegion);
        }
        if raw_size > 0 {
            if (raw_size & u64::from(file_alignment - 1)) != 0
                || (raw_offset & u64::from(file_alignment - 1)) != 0
            {
                return Err(ImageVerificationError::InvalidAlignment);
            }
            if raw_offset < u64::from(size_of_headers)
                || raw_offset
                    .checked_add(raw_size)
                    .is_none_or(|end| end > file_len)
            {
                return Err(ImageVerificationError::OutOfBoundsRegion);
            }
        }
        // Check against the initialized bytes mapped by the loader (bounded by
        // `virtual_size` when non-zero, and by `raw_size` on disk) so entry
        // cannot land in file-alignment padding past `virtual_size` or straddle
        // a fixed-width ARM64 instruction word.
        let initialized_span = if virtual_size == 0 {
            raw_size
        } else {
            raw_size.min(virtual_size)
        };
        if (characteristics & 0x2000_0000) != 0
            && u64::from(entry_rva) >= virtual_address
            && initialized_span.saturating_sub(u64::from(entry_rva) - virtual_address)
                >= entry_width
        {
            entry_covered = true;
        }
        for earlier in 0..index {
            let prev = sections_offset + earlier * 40;
            let prev_vsize = u64::from(read_u32_le(bytes, prev + 8)?);
            let prev_vaddr = u64::from(read_u32_le(bytes, prev + 12)?);
            let prev_rsize = u64::from(read_u32_le(bytes, prev + 16)?);
            let prev_roff = u64::from(read_u32_le(bytes, prev + 20)?);
            if ranges_overlap(
                virtual_address,
                span_rva,
                prev_vaddr,
                prev_vsize.max(prev_rsize),
            ) || ranges_overlap(raw_offset, raw_size, prev_roff, prev_rsize)
            {
                return Err(ImageVerificationError::OverlappingRegions);
            }
        }
    }
    if !entry_covered {
        return Err(ImageVerificationError::InvalidEntryPoint);
    }

    Ok(VerifiedImageSummary {
        format: VerifiedImageFormat::Pe64,
        architecture,
        region_count: section_count,
        entry_point: u64::from(entry_rva),
        image_byte_count: bytes.len(),
    })
}

/// Verify a 64-bit Mach-O executable (`MH_EXECUTE`) or dylib (`MH_DYLIB`) in place.
pub fn verify_macho64_image(bytes: &[u8]) -> Result<VerifiedImageSummary, ImageVerificationError> {
    if bytes.len() < 32 {
        return Err(ImageVerificationError::TruncatedHeader);
    }
    if read_u32_le(bytes, 0)? != 0xfeed_facf {
        return Err(ImageVerificationError::InvalidMagic);
    }
    let architecture = match read_u32_le(bytes, 4)? {
        0x0100_000c => Architecture::Aarch64,
        0x0100_0007 => Architecture::X86_64,
        _ => return Err(ImageVerificationError::UnsupportedMachine),
    };
    let filetype = read_u32_le(bytes, 12)?;
    if filetype != 2 && filetype != 6 {
        return Err(ImageVerificationError::InvalidHeaderLayout);
    }
    let command_count = read_u32_le(bytes, 16)? as usize;
    let sizeofcmds = read_u32_le(bytes, 20)? as usize;
    let commands_end = 32usize
        .checked_add(sizeofcmds)
        .ok_or(ImageVerificationError::OutOfBoundsRegion)?;
    if command_count == 0 || commands_end > bytes.len() {
        return Err(ImageVerificationError::OutOfBoundsRegion);
    }

    let file_len = bytes.len() as u64;
    let mut segment_count = 0usize;
    let mut entry_offset: Option<u64> = None;
    let mut has_codesig = false;
    let mut cursor = 32usize;
    for _ in 0..command_count {
        if cursor + 8 > commands_end {
            return Err(ImageVerificationError::OutOfBoundsRegion);
        }
        let command = read_u32_le(bytes, cursor)?;
        let cmdsize = read_u32_le(bytes, cursor + 4)? as usize;
        if cmdsize < 8 || (cmdsize & 7) != 0 {
            return Err(ImageVerificationError::InvalidHeaderLayout);
        }
        let cmd_end = cursor
            .checked_add(cmdsize)
            .ok_or(ImageVerificationError::OutOfBoundsRegion)?;
        if cmd_end > commands_end {
            return Err(ImageVerificationError::OutOfBoundsRegion);
        }

        match command {
            // LC_SEGMENT_64
            0x19 => {
                if cmdsize < 72 {
                    return Err(ImageVerificationError::InvalidHeaderLayout);
                }
                segment_count += 1;
                let vmaddr = read_u64_le(bytes, cursor + 24)?;
                let vmsize = read_u64_le(bytes, cursor + 32)?;
                let fileoff = read_u64_le(bytes, cursor + 40)?;
                let filesize = read_u64_le(bytes, cursor + 48)?;
                let maxprot = read_u32_le(bytes, cursor + 56)?;
                let initprot = read_u32_le(bytes, cursor + 60)?;
                let nsects = read_u32_le(bytes, cursor + 64)? as usize;

                // W^X: VM_PROT_WRITE = 2, VM_PROT_EXECUTE = 4 (check both initprot and maxprot).
                if ((initprot & 2) != 0 && (initprot & 4) != 0)
                    || ((maxprot & 2) != 0 && (maxprot & 4) != 0)
                {
                    return Err(ImageVerificationError::WriteExecuteViolation);
                }
                if (initprot & !maxprot) != 0 {
                    return Err(ImageVerificationError::InvalidHeaderLayout);
                }
                if filesize > vmsize
                    || fileoff
                        .checked_add(filesize)
                        .is_none_or(|end| end > file_len)
                    || vmaddr.checked_add(vmsize).is_none()
                {
                    return Err(ImageVerificationError::OutOfBoundsRegion);
                }
                let expected_cmdsize = 72usize
                    .checked_add(
                        nsects
                            .checked_mul(80)
                            .ok_or(ImageVerificationError::OutOfBoundsRegion)?,
                    )
                    .ok_or(ImageVerificationError::OutOfBoundsRegion)?;
                if expected_cmdsize != cmdsize {
                    return Err(ImageVerificationError::InvalidHeaderLayout);
                }
                for sect_index in 0..nsects {
                    let sect = cursor + 72 + sect_index * 80;
                    let sect_address = read_u64_le(bytes, sect + 32)?;
                    let sect_size = read_u64_le(bytes, sect + 40)?;
                    let sect_offset = u64::from(read_u32_le(bytes, sect + 48)?);
                    let sect_flags = read_u32_le(bytes, sect + 64)?;
                    // `S_ZEROFILL == 1` sections occupy no file bytes.
                    let is_zerofill = (sect_flags & 0xff) == 1;
                    if sect_address < vmaddr
                        || sect_address
                            .checked_add(sect_size)
                            .is_none_or(|end| end > vmaddr + vmsize)
                    {
                        return Err(ImageVerificationError::OutOfBoundsRegion);
                    }
                    if !is_zerofill
                        && sect_size > 0
                        && (sect_offset < fileoff
                            || sect_offset
                                .checked_add(sect_size)
                                .is_none_or(|end| end > fileoff + filesize))
                    {
                        return Err(ImageVerificationError::OutOfBoundsRegion);
                    }
                }
                // Pairwise non-overlap against earlier LC_SEGMENT_64 commands (zero allocation).
                let mut prev_cursor = 32usize;
                while prev_cursor < cursor {
                    let prev_cmd = read_u32_le(bytes, prev_cursor)?;
                    let prev_size = read_u32_le(bytes, prev_cursor + 4)? as usize;
                    if prev_cmd == 0x19 {
                        let prev_vmaddr = read_u64_le(bytes, prev_cursor + 24)?;
                        let prev_vmsize = read_u64_le(bytes, prev_cursor + 32)?;
                        let prev_fileoff = read_u64_le(bytes, prev_cursor + 40)?;
                        let prev_filesize = read_u64_le(bytes, prev_cursor + 48)?;
                        if ranges_overlap(vmaddr, vmsize, prev_vmaddr, prev_vmsize)
                            || ranges_overlap(fileoff, filesize, prev_fileoff, prev_filesize)
                        {
                            return Err(ImageVerificationError::OverlappingRegions);
                        }
                    }
                    prev_cursor += prev_size;
                }
            }
            // LC_MAIN
            0x8000_0028 => {
                if cmdsize < 24 {
                    return Err(ImageVerificationError::InvalidHeaderLayout);
                }
                if entry_offset
                    .replace(read_u64_le(bytes, cursor + 8)?)
                    .is_some()
                {
                    return Err(ImageVerificationError::InvalidEntryPoint);
                }
            }
            // LC_CODE_SIGNATURE
            0x1d => {
                if cmdsize < 16 || has_codesig {
                    return Err(ImageVerificationError::InvalidCodeSignature);
                }
                let dataoff = read_u32_le(bytes, cursor + 8)? as usize;
                let datasize = read_u32_le(bytes, cursor + 12)? as usize;
                if datasize < 12
                    || dataoff
                        .checked_add(datasize)
                        .is_none_or(|end| end > bytes.len())
                {
                    return Err(ImageVerificationError::InvalidCodeSignature);
                }
                // CS_MAGIC_EMBEDDED_SIGNATURE = 0xFADE_0CC0 (big-endian), followed by SuperBlob
                // length and BlobIndex entry count (8 bytes per index entry after the 12-byte header).
                let superblob_len = read_u32_be(bytes, dataoff + 4)? as usize;
                let blob_count = read_u32_be(bytes, dataoff + 8)? as usize;
                let index_end = 12usize
                    .checked_add(
                        blob_count
                            .checked_mul(8)
                            .ok_or(ImageVerificationError::InvalidCodeSignature)?,
                    )
                    .ok_or(ImageVerificationError::InvalidCodeSignature)?;
                if read_u32_be(bytes, dataoff)? != 0xfade_0cc0
                    || superblob_len < index_end
                    || superblob_len > datasize
                {
                    return Err(ImageVerificationError::InvalidCodeSignature);
                }
                has_codesig = true;
            }
            0x2 | 0xb | 0xc | 0xd | 0xe | 0x1b | 0x32 | 0x8000_0022 | 0x8000_0033 => {}
            _ => return Err(ImageVerificationError::InvalidHeaderLayout),
        }
        cursor = cmd_end;
    }

    if segment_count == 0 || cursor != commands_end {
        return Err(ImageVerificationError::InvalidHeaderLayout);
    }
    // macOS on Apple Silicon refuses to execute unsigned ARM64 Mach-O binaries.
    if architecture == Architecture::Aarch64 && !has_codesig {
        return Err(ImageVerificationError::InvalidCodeSignature);
    }

    if let Some(entry) = entry_offset {
        if architecture == Architecture::Aarch64 && !entry.is_multiple_of(4) {
            return Err(ImageVerificationError::InvalidEntryPoint);
        }
        let entry_width = if architecture == Architecture::Aarch64 {
            4
        } else {
            1
        };
        let mut entry_covered = false;
        let mut seg_cursor = 32usize;
        for _ in 0..command_count {
            let command = read_u32_le(bytes, seg_cursor)?;
            let cmdsize = read_u32_le(bytes, seg_cursor + 4)? as usize;
            if command == 0x19 {
                let fileoff = read_u64_le(bytes, seg_cursor + 40)?;
                let filesize = read_u64_le(bytes, seg_cursor + 48)?;
                let initprot = read_u32_le(bytes, seg_cursor + 60)?;
                if (initprot & 4) != 0
                    && entry >= fileoff
                    && (fileoff != 0 || entry >= commands_end as u64)
                    && filesize.saturating_sub(entry - fileoff) >= entry_width
                {
                    entry_covered = true;
                    break;
                }
            }
            seg_cursor += cmdsize;
        }
        if !entry_covered {
            return Err(ImageVerificationError::InvalidEntryPoint);
        }
    } else if filetype == 2 {
        return Err(ImageVerificationError::InvalidEntryPoint);
    }

    Ok(VerifiedImageSummary {
        format: VerifiedImageFormat::Macho64,
        architecture,
        region_count: segment_count,
        entry_point: entry_offset.unwrap_or(0),
        image_byte_count: bytes.len(),
    })
}

#[cfg(test)]
mod tests {
    use super::{
        ImageVerificationError, VerifiedImageFormat, verify_binary_image, verify_elf64_image,
        verify_macho64_image, verify_pe64_image,
    };
    use target::Architecture;

    fn write_u16_le(byte_buffer: &mut [u8], off: usize, value: u16) {
        byte_buffer[off..off + 2].copy_from_slice(&value.to_le_bytes());
    }

    fn write_u32_le(byte_buffer: &mut [u8], off: usize, value: u32) {
        byte_buffer[off..off + 4].copy_from_slice(&value.to_le_bytes());
    }

    fn write_u32_be(byte_buffer: &mut [u8], off: usize, value: u32) {
        byte_buffer[off..off + 4].copy_from_slice(&value.to_be_bytes());
    }

    fn write_u64_le(byte_buffer: &mut [u8], off: usize, value: u64) {
        byte_buffer[off..off + 8].copy_from_slice(&value.to_le_bytes());
    }

    fn minimal_elf64_x64() -> Vec<u8> {
        let mut bytes = vec![0u8; 0x2000];
        bytes[0..4].copy_from_slice(b"\x7fELF");
        bytes[4] = 2;
        bytes[5] = 1;
        bytes[6] = 1;
        write_u16_le(&mut bytes, 16, 2); // ET_EXEC
        write_u16_le(&mut bytes, 18, 62); // EM_X86_64
        write_u32_le(&mut bytes, 20, 1);
        write_u64_le(&mut bytes, 24, 0x40_1000); // e_entry
        write_u64_le(&mut bytes, 32, 64); // e_phoff
        write_u16_le(&mut bytes, 52, 64); // e_ehsize
        write_u16_le(&mut bytes, 54, 56); // e_phentsize
        write_u16_le(&mut bytes, 56, 2); // e_phnum
        // PT_LOAD[0]: RX at 0x1000..0x2000 -> 0x401000 (64 KiB aligned)
        write_u32_le(&mut bytes, 64, 1);
        write_u32_le(&mut bytes, 64 + 4, 5); // PF_R | PF_X
        write_u64_le(&mut bytes, 64 + 8, 0x1000);
        write_u64_le(&mut bytes, 64 + 16, 0x40_1000);
        write_u64_le(&mut bytes, 64 + 24, 0x40_1000);
        write_u64_le(&mut bytes, 64 + 32, 0x1000);
        write_u64_le(&mut bytes, 64 + 40, 0x1000);
        write_u64_le(&mut bytes, 64 + 48, 0x1_0000);
        // PT_LOAD[1]: RW BSS-only at 0x412000 (64 KiB aligned, matching p_offset % 64 KiB)
        write_u32_le(&mut bytes, 120, 1);
        write_u32_le(&mut bytes, 120 + 4, 6); // PF_R | PF_W
        write_u64_le(&mut bytes, 120 + 8, 0x2000);
        write_u64_le(&mut bytes, 120 + 16, 0x41_2000);
        write_u64_le(&mut bytes, 120 + 24, 0x41_2000);
        write_u64_le(&mut bytes, 120 + 32, 0);
        write_u64_le(&mut bytes, 120 + 40, 0x1000);
        write_u64_le(&mut bytes, 120 + 48, 0x1_0000);
        bytes
    }

    fn minimal_pe64_x64() -> Vec<u8> {
        let mut bytes = vec![0u8; 0x600];
        bytes[0..2].copy_from_slice(b"MZ");
        write_u32_le(&mut bytes, 0x3c, 0x80);
        bytes[0x80..0x84].copy_from_slice(b"PE\0\0");
        write_u16_le(&mut bytes, 0x84, 0x8664);
        write_u16_le(&mut bytes, 0x86, 2); // 2 sections
        write_u16_le(&mut bytes, 0x94, 240); // SizeOfOptionalHeader
        let opt = 0x98;
        write_u16_le(&mut bytes, opt, 0x020b);
        write_u32_le(&mut bytes, opt + 16, 0x1000); // entry RVA
        write_u32_le(&mut bytes, opt + 32, 0x1000); // SectionAlignment
        write_u32_le(&mut bytes, opt + 36, 0x200); // FileAlignment
        write_u32_le(&mut bytes, opt + 56, 0x3000); // SizeOfImage
        write_u32_le(&mut bytes, opt + 60, 0x200); // SizeOfHeaders
        let sect0 = opt + 240;
        write_u32_le(&mut bytes, sect0 + 8, 0x200);
        write_u32_le(&mut bytes, sect0 + 12, 0x1000);
        write_u32_le(&mut bytes, sect0 + 16, 0x200);
        write_u32_le(&mut bytes, sect0 + 20, 0x200);
        write_u32_le(&mut bytes, sect0 + 36, 0x6000_0020); // RX
        let sect1 = sect0 + 40;
        write_u32_le(&mut bytes, sect1 + 8, 0x200);
        write_u32_le(&mut bytes, sect1 + 12, 0x2000);
        write_u32_le(&mut bytes, sect1 + 16, 0x200);
        write_u32_le(&mut bytes, sect1 + 20, 0x400);
        write_u32_le(&mut bytes, sect1 + 36, 0xc000_0040); // RW
        bytes
    }

    fn minimal_macho64_arm64() -> Vec<u8> {
        let mut bytes = vec![0u8; 0x8000];
        write_u32_le(&mut bytes, 0, 0xfeed_facf);
        write_u32_le(&mut bytes, 4, 0x0100_000c); // ARM64
        write_u32_le(&mut bytes, 12, 2); // MH_EXECUTE
        write_u32_le(&mut bytes, 16, 3); // 3 load commands
        write_u32_le(&mut bytes, 20, 72 + 24 + 16);
        // LC_SEGMENT_64 (__TEXT) at 32
        write_u32_le(&mut bytes, 32, 0x19);
        write_u32_le(&mut bytes, 36, 72);
        write_u64_le(&mut bytes, 32 + 24, 0x1_0000_0000);
        write_u64_le(&mut bytes, 32 + 32, 0x4000);
        write_u64_le(&mut bytes, 32 + 40, 0);
        write_u64_le(&mut bytes, 32 + 48, 0x4000);
        write_u32_le(&mut bytes, 32 + 56, 5); // maxprot R | X
        write_u32_le(&mut bytes, 32 + 60, 5); // initprot R | X
        // LC_MAIN at 104
        write_u32_le(&mut bytes, 104, 0x8000_0028);
        write_u32_le(&mut bytes, 108, 24);
        write_u64_le(&mut bytes, 112, 0x200);
        // LC_CODE_SIGNATURE at 128
        write_u32_le(&mut bytes, 128, 0x1d);
        write_u32_le(&mut bytes, 132, 16);
        write_u32_le(&mut bytes, 136, 0x4000);
        write_u32_le(&mut bytes, 140, 0x100);
        write_u32_be(&mut bytes, 0x4000, 0xfade_0cc0);
        write_u32_be(&mut bytes, 0x4004, 0x100);
        bytes
    }

    #[test]
    fn verifies_exact_shared_views_without_allocating() {
        for mut bytes in [
            minimal_elf64_x64(),
            minimal_pe64_x64(),
            minimal_macho64_arm64(),
        ] {
            let length = bytes.len();
            bytes.insert(0, 0);
            let image = crate::ImageBytes::from(bytes);
            let view = image.slice(1..);
            let truncated = view.slice(..length / 4);
            let before = crate::test_allocations::count();
            let valid = verify_binary_image(std::hint::black_box(&view));
            let damaged = verify_binary_image(std::hint::black_box(&truncated));
            assert_eq!(before, crate::test_allocations::count());
            assert_eq!(valid.unwrap().image_byte_count, length);
            assert!(damaged.is_err());
        }
    }

    #[test]
    fn accepts_valid_elf_pe_and_macho_and_rejects_tampered_twins() {
        let elf = minimal_elf64_x64();
        let elf_summary = verify_binary_image(&elf).unwrap();
        assert_eq!(elf_summary.format, VerifiedImageFormat::Elf64);
        assert_eq!(elf_summary.architecture, Architecture::X86_64);
        assert_eq!(elf_summary.region_count, 2);

        let mut elf_wx = elf.clone();
        write_u32_le(&mut elf_wx, 64 + 4, 7); // PF_R | PF_W | PF_X
        assert_eq!(
            verify_elf64_image(&elf_wx),
            Err(ImageVerificationError::WriteExecuteViolation)
        );

        // ELF PT_LOAD with 4 KiB alignment instead of 64 KiB is rejected.
        let mut elf_4k_align = elf.clone();
        write_u64_le(&mut elf_4k_align, 64 + 48, 0x1000);
        assert_eq!(
            verify_elf64_image(&elf_4k_align),
            Err(ImageVerificationError::InvalidAlignment)
        );

        // ELF entry in uninitialized zero-fill tail (p_filesz < offset < p_memsz) is rejected.
        let mut elf_bss_entry = elf.clone();
        write_u64_le(&mut elf_bss_entry, 64 + 32, 0x100); // p_filesz
        write_u64_le(&mut elf_bss_entry, 24, 0x40_1200); // e_entry past p_filesz
        assert_eq!(
            verify_elf64_image(&elf_bss_entry),
            Err(ImageVerificationError::InvalidEntryPoint)
        );

        let pe = minimal_pe64_x64();
        let pe_summary = verify_binary_image(&pe).unwrap();
        assert_eq!(pe_summary.format, VerifiedImageFormat::Pe64);
        assert_eq!(pe_summary.architecture, Architecture::X86_64);

        let mut pe_overlap = pe.clone();
        write_u32_le(&mut pe_overlap, 0x98 + 240 + 40 + 12, 0x1000); // overlap RVA
        assert_eq!(
            verify_pe64_image(&pe_overlap),
            Err(ImageVerificationError::OverlappingRegions)
        );

        // Non-DLL PE with entry_rva == 0 is rejected; DLL (IMAGE_FILE_DLL) with entry_rva == 0 passes.
        let mut pe_zero_entry = pe.clone();
        write_u32_le(&mut pe_zero_entry, 0x98 + 16, 0);
        assert_eq!(
            verify_pe64_image(&pe_zero_entry),
            Err(ImageVerificationError::InvalidEntryPoint)
        );
        write_u16_le(&mut pe_zero_entry, 0x84 + 18, 0x2000); // IMAGE_FILE_DLL
        assert!(verify_pe64_image(&pe_zero_entry).is_ok());

        // PE section mapped inside header virtual range (RVA 0 < SizeOfHeaders) is rejected.
        let mut pe_header_rva = pe.clone();
        write_u32_le(&mut pe_header_rva, 0x98 + 240 + 12, 0);
        assert_eq!(
            verify_pe64_image(&pe_header_rva),
            Err(ImageVerificationError::OutOfBoundsRegion)
        );

        let macho = minimal_macho64_arm64();
        let macho_summary = verify_binary_image(&macho).unwrap();
        assert_eq!(macho_summary.format, VerifiedImageFormat::Macho64);
        assert_eq!(macho_summary.architecture, Architecture::Aarch64);

        let mut macho_bad_sig = macho.clone();
        write_u32_be(&mut macho_bad_sig, 0x4000, 0xdead_beef);
        assert_eq!(
            verify_macho64_image(&macho_bad_sig),
            Err(ImageVerificationError::InvalidCodeSignature)
        );

        // Mach-O maxprot W^X violation is rejected even when initprot is RX.
        let mut macho_maxprot_wx = macho.clone();
        write_u32_le(&mut macho_maxprot_wx, 32 + 56, 7);
        assert_eq!(
            verify_macho64_image(&macho_maxprot_wx),
            Err(ImageVerificationError::WriteExecuteViolation)
        );

        // Mach-O trailing unread bytes inside sizeofcmds are rejected.
        let mut macho_trailing_cmds = macho.clone();
        write_u32_le(&mut macho_trailing_cmds, 20, 72 + 24 + 16 + 8);
        assert_eq!(
            verify_macho64_image(&macho_trailing_cmds),
            Err(ImageVerificationError::InvalidHeaderLayout)
        );

        // Mach-O ARM64 without LC_CODE_SIGNATURE is rejected.
        let mut macho_unsigned_arm64 = macho.clone();
        write_u32_le(&mut macho_unsigned_arm64, 16, 2);
        write_u32_le(&mut macho_unsigned_arm64, 20, 72 + 24);
        assert_eq!(
            verify_macho64_image(&macho_unsigned_arm64),
            Err(ImageVerificationError::InvalidCodeSignature)
        );

        // Mach-O SuperBlob length exceeding LC_CODE_SIGNATURE datasize is rejected.
        let mut macho_bad_sb_len = macho.clone();
        write_u32_be(&mut macho_bad_sb_len, 0x4004, 0x200);
        assert_eq!(
            verify_macho64_image(&macho_bad_sb_len),
            Err(ImageVerificationError::InvalidCodeSignature)
        );
    }

    #[test]
    fn enforces_entry_word_alignment_header_bounds_and_macho_prot_and_superblob_invariants() {
        // ELF64: e_phoff inside the 64-byte ELF header is rejected.
        let mut elf_bad_phoff = minimal_elf64_x64();
        write_u64_le(&mut elf_bad_phoff, 32, 32);
        assert_eq!(
            verify_elf64_image(&elf_bad_phoff),
            Err(ImageVerificationError::InvalidHeaderLayout)
        );

        // ELF64 RISC-V 64 LP64D requires a full 4-byte instruction inside p_filesz.
        let mut elf_rv64 = minimal_elf64_x64();
        write_u16_le(&mut elf_rv64, 18, 243); // EM_RISCV
        write_u32_le(&mut elf_rv64, 48, 0x4); // EF_RISCV_FLOAT_ABI_DOUBLE
        write_u64_le(&mut elf_rv64, 64 + 32, 6); // p_filesz = 6 bytes
        write_u64_le(&mut elf_rv64, 24, 0x40_1000); // 6 bytes remain >= 4
        assert!(verify_elf64_image(&elf_rv64).is_ok());
        write_u64_le(&mut elf_rv64, 24, 0x40_1004); // only 2 bytes remain < 4
        assert_eq!(
            verify_elf64_image(&elf_rv64),
            Err(ImageVerificationError::InvalidEntryPoint)
        );

        // PE32+: entry past VirtualSize in file-alignment padding is rejected.
        let mut pe_pad_entry = minimal_pe64_x64();
        let sect0 = 0x98 + 240;
        write_u32_le(&mut pe_pad_entry, sect0 + 8, 8); // VirtualSize = 8, SizeOfRawData = 0x200
        write_u32_le(&mut pe_pad_entry, 0x98 + 16, 0x1004);
        assert!(verify_pe64_image(&pe_pad_entry).is_ok());
        write_u32_le(&mut pe_pad_entry, 0x98 + 16, 0x1008);
        assert_eq!(
            verify_pe64_image(&pe_pad_entry),
            Err(ImageVerificationError::InvalidEntryPoint)
        );

        // PE32+ ARM64: entry must be 4-byte aligned and leave a full 4-byte instruction.
        let mut pe_arm64 = minimal_pe64_x64();
        write_u16_le(&mut pe_arm64, 0x84, 0xaa64);
        write_u32_le(&mut pe_arm64, sect0 + 8, 6); // VirtualSize = 6
        write_u32_le(&mut pe_arm64, 0x98 + 16, 0x1000);
        assert!(verify_pe64_image(&pe_arm64).is_ok());
        write_u32_le(&mut pe_arm64, 0x98 + 16, 0x1002); // misaligned
        assert_eq!(
            verify_pe64_image(&pe_arm64),
            Err(ImageVerificationError::InvalidEntryPoint)
        );
        write_u32_le(&mut pe_arm64, 0x98 + 16, 0x1004); // only 2 bytes left
        assert_eq!(
            verify_pe64_image(&pe_arm64),
            Err(ImageVerificationError::InvalidEntryPoint)
        );

        // Mach-O ARM64: misaligned entry, entry inside header/load commands, and straddling entry are rejected.
        let macho = minimal_macho64_arm64();
        let mut macho_unaligned = macho.clone();
        write_u64_le(&mut macho_unaligned, 112, 0x202);
        assert_eq!(
            verify_macho64_image(&macho_unaligned),
            Err(ImageVerificationError::InvalidEntryPoint)
        );
        let mut macho_in_header = macho.clone();
        write_u64_le(&mut macho_in_header, 112, 0x20); // inside commands (0..144)
        assert_eq!(
            verify_macho64_image(&macho_in_header),
            Err(ImageVerificationError::InvalidEntryPoint)
        );
        let mut macho_straddle = macho.clone();
        write_u64_le(&mut macho_straddle, 32 + 48, 0x202); // filesize = 0x202
        write_u64_le(&mut macho_straddle, 112, 0x200); // only 2 bytes left
        assert_eq!(
            verify_macho64_image(&macho_straddle),
            Err(ImageVerificationError::InvalidEntryPoint)
        );

        // Mach-O: initprot exceeding maxprot is rejected.
        let mut macho_bad_prot = macho.clone();
        write_u32_le(&mut macho_bad_prot, 32 + 56, 1); // maxprot = R
        write_u32_le(&mut macho_bad_prot, 32 + 60, 5); // initprot = R | X
        assert_eq!(
            verify_macho64_image(&macho_bad_prot),
            Err(ImageVerificationError::InvalidHeaderLayout)
        );

        // Mach-O: SuperBlob blob_count overflowing superblob_len is rejected.
        let mut macho_bad_count = macho.clone();
        write_u32_be(&mut macho_bad_count, 0x4004, 12); // superblob_len = 12
        write_u32_be(&mut macho_bad_count, 0x4008, 1); // 1 blob requires 20 bytes
        assert_eq!(
            verify_macho64_image(&macho_bad_count),
            Err(ImageVerificationError::InvalidCodeSignature)
        );
    }
}
