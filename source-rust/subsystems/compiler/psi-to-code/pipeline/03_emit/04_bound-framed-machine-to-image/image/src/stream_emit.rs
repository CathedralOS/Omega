// Single-pass pre-sized `OutputBuffer` and flat 12-byte `Fixup` array for
// streaming container emission (Mark 3 streaming emission win).
//
// Container emitters (`image-elf`, `image-pe`, `image-macho`) allocate one exact
// `OutputBuffer` up front, stream headers, load commands, sections, and tables
// directly into it without intermediate `Vec<u8>` copies, record relocations and
// deferred field patches as 12-byte POD `Fixup` records, and resolve all fixups
// in one linear in-place pass before handing the backing bytes off to
// `ImageBytes` in O(1).

use diagnostics::Diagnostic;
use native_object::RelocationKind;
use target::Architecture;

use crate::relocations::{
    architecture_name, kind_architecture, patch_aarch64_add_page_offset, patch_aarch64_adrp,
    patch_aarch64_branch26, relocation_field_geometry,
};
use crate::{
    FinalImage, FinalImageLayout, FinalImageSection, ImageBytes, final_image_imports_symbol,
    final_image_symbol_address, final_image_symbol_name, patch_bytes,
};

/// Compact 1-byte relocation or deferred-field patch kind for flat [`Fixup`] arrays.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FixupKind {
    /// 64-bit little-endian absolute virtual address.
    Absolute64 = 0,
    /// x86-64 32-bit PC-relative displacement (`target - (site_address + 4)`).
    X86_64Relative32 = 1,
    /// AArch64 ADRP 21-bit page-relative immediate.
    Aarch64Page21 = 2,
    /// AArch64 ADD 12-bit page-offset immediate.
    Aarch64PageOffset12 = 3,
    /// AArch64 B/BL 26-bit PC-relative branch immediate.
    Aarch64Branch26 = 4,
    /// Direct 32-bit little-endian value patch (e.g. PE export RVA or header field).
    PatchU32Le = 5,
    /// Direct 64-bit little-endian value patch (e.g. header or table entry).
    PatchU64Le = 6,
}

impl FixupKind {
    #[inline]
    pub const fn from_relocation_kind(kind: RelocationKind) -> Self {
        match kind {
            RelocationKind::Absolute64 => Self::Absolute64,
            RelocationKind::X86_64Relative32 => Self::X86_64Relative32,
            RelocationKind::Aarch64Page21 => Self::Aarch64Page21,
            RelocationKind::Aarch64PageOffset12 => Self::Aarch64PageOffset12,
            RelocationKind::Aarch64Branch26 => Self::Aarch64Branch26,
        }
    }
}

/// Compact 1-byte section selector for flat [`Fixup`] records.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FixupSection {
    /// Raw container byte offset (no section virtual base).
    Container = 0,
    /// `.text` / `__TEXT,__text` section.
    Text = 1,
    /// `.data` / `__DATA,__data` section.
    Data = 2,
}

impl FixupSection {
    #[inline]
    pub const fn index(self) -> usize {
        self as usize
    }
}

/// Flat 12-byte POD fixup record (5.33 records per 64-byte cache line).
///
/// `patch_offset` is the exact byte offset inside [`OutputBuffer`] to overwrite.
/// For ISA relocations and [`FixupKind::PatchU64Le`], `target_id` indexes into
/// the buffer's flat `targets` address array; for [`FixupKind::PatchU32Le`],
/// `target_id` carries the 32-bit little-endian value directly inline.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fixup {
    pub patch_offset: u32, // Exact byte offset inside `OutputBuffer::bytes` (limits containers to 4 GiB).
    pub target_id: u32, // Index into `OutputBuffer::targets`, or inline `u32` value for `PatchU32Le`.
    pub kind: FixupKind,
    pub section: FixupSection,
    pub flags: u16, // Reserved; currently zero-initialized by all emitters.
}

// Lock the 12-byte POD layout so adding a field or padding cannot silently
// bloat the flat fixup array.
const _: () = assert!(std::mem::size_of::<Fixup>() == 12);
const _: () = assert!(std::mem::align_of::<Fixup>() == 4);

/// Single-pass pre-sized byte stream paired with a flat 12-byte [`Fixup`] array.
#[derive(Debug, Clone, Default)]
pub struct OutputBuffer {
    bytes: Vec<u8>, // Pre-sized container byte stream; handed to `ImageBytes` without copying.
    fixups: Vec<Fixup>,
    targets: Vec<u64>, // Resolved 64-bit target addresses/values indexed by `Fixup::target_id`.
}

impl OutputBuffer {
    /// Create an empty buffer without pre-allocation.
    #[inline]
    pub const fn new() -> Self {
        Self {
            bytes: Vec::new(),
            fixups: Vec::new(),
            targets: Vec::new(),
        }
    }

    /// Pre-allocate exact byte capacity for a single-pass container emission.
    #[inline]
    pub fn with_exact_capacity(byte_capacity: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(byte_capacity),
            fixups: Vec::new(),
            targets: Vec::new(),
        }
    }

    /// Pre-allocate exact byte capacity and flat [`Fixup`] capacity up front.
    #[inline]
    pub fn with_capacity(byte_capacity: usize, fixup_capacity: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(byte_capacity),
            fixups: Vec::with_capacity(fixup_capacity),
            targets: Vec::with_capacity(fixup_capacity),
        }
    }

    /// Allocate a zero-initialized container buffer of exact `byte_len` for
    /// fixed-offset fragment emission (e.g. dynamic ELF).
    #[inline]
    pub fn with_zeroed(byte_len: usize) -> Self {
        Self {
            bytes: vec![0u8; byte_len],
            fixups: Vec::new(),
            targets: Vec::new(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.bytes.capacity()
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    #[inline]
    pub fn as_mut_bytes(&mut self) -> &mut [u8] {
        &mut self.bytes
    }

    #[inline]
    pub fn fixups(&self) -> &[Fixup] {
        &self.fixups
    }

    #[inline]
    pub fn fixup_count(&self) -> usize {
        self.fixups.len()
    }

    #[inline]
    pub fn write_u8(&mut self, value: u8) {
        self.bytes.push(value);
    }

    #[inline]
    pub fn write_u16_le(&mut self, value: u16) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    pub fn write_u32_le(&mut self, value: u32) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    pub fn write_u64_le(&mut self, value: u64) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    pub fn write_bytes(&mut self, source: &[u8]) {
        self.bytes.extend_from_slice(source);
    }

    #[inline]
    pub fn write_zeros(&mut self, count: usize) {
        if count > 0 {
            let new_len = self
                .bytes
                .len()
                .checked_add(count)
                .expect("OutputBuffer::write_zeros length overflow");
            self.bytes.resize(new_len, 0);
        }
    }

    /// Zero-pad the stream up to `target_offset` (no-op if already at `target_offset`).
    #[inline]
    pub fn pad_to(&mut self, target_offset: usize) {
        assert!(
            target_offset >= self.bytes.len(),
            "OutputBuffer::pad_to target {target_offset} precedes current len {}",
            self.bytes.len()
        );
        if target_offset > self.bytes.len() {
            self.bytes.resize(target_offset, 0);
        }
    }

    /// Write a fixed-width 8-byte NUL-padded ASCII name (PE section headers).
    #[inline]
    pub fn write_fixed_string_8(&mut self, value: &str) {
        let mut field = [0u8; 8];
        let source = value.as_bytes();
        let copy_len = source.len().min(field.len());
        field[..copy_len].copy_from_slice(&source[..copy_len]);
        self.bytes.extend_from_slice(&field);
    }

    /// Write a fixed-width 16-byte NUL-padded ASCII name (Mach-O segment/section names).
    #[inline]
    pub fn write_fixed_string_16(&mut self, value: &str) {
        let source = value.as_bytes();
        assert!(
            source.len() <= 16,
            "fixed 16-byte string is longer than 16 bytes"
        );
        let mut field = [0u8; 16];
        field[..source.len()].copy_from_slice(source);
        self.bytes.extend_from_slice(&field);
    }

    /// Write `source` at fixed `offset` inside a pre-sized buffer. Returns `None`
    /// if `offset..offset + source.len()` is out of bounds.
    #[inline]
    pub fn write_at(&mut self, offset: usize, source: &[u8]) -> Option<std::ops::Range<usize>> {
        let end = offset.checked_add(source.len())?;
        let destination = self.bytes.get_mut(offset..end)?;
        destination.copy_from_slice(source);
        Some(offset..end)
    }

    /// Append a raw 12-byte [`Fixup`] record.
    #[inline]
    pub fn push_fixup(&mut self, fixup: Fixup) {
        self.fixups.push(fixup);
    }

    /// Record a deferred 32-bit little-endian patch at `patch_offset`.
    pub fn record_u32_patch(&mut self, patch_offset: usize, value: u32) -> Result<(), Diagnostic> {
        let offset = u32::try_from(patch_offset).map_err(|_| {
            Diagnostic::error("OutputBuffer u32 fixup offset exceeds 4 GiB")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
        self.fixups.push(Fixup {
            patch_offset: offset,
            target_id: value,
            kind: FixupKind::PatchU32Le,
            section: FixupSection::Container,
            flags: 0,
        });
        Ok(())
    }

    /// Record a deferred 64-bit little-endian patch at `patch_offset`.
    pub fn record_u64_patch(&mut self, patch_offset: usize, value: u64) -> Result<(), Diagnostic> {
        let offset = u32::try_from(patch_offset).map_err(|_| {
            Diagnostic::error("OutputBuffer u64 fixup offset exceeds 4 GiB")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
        let target_id = u32::try_from(self.targets.len()).map_err(|_| {
            Diagnostic::error("OutputBuffer fixup target table exceeds u32::MAX")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
        self.targets.push(value);
        self.fixups.push(Fixup {
            patch_offset: offset,
            target_id,
            kind: FixupKind::PatchU64Le,
            section: FixupSection::Container,
            flags: 0,
        });
        Ok(())
    }

    /// Translate all relocations in `image` into flat 12-byte [`Fixup`] records
    /// anchored at `text_file_offset` and `data_file_offset` inside this buffer.
    ///
    /// Performs the exact symbol, addend, architecture, and section validation
    /// required by `apply_relocations`, failing closed with identical diagnostics.
    pub fn record_final_image_relocations(
        &mut self,
        image: &FinalImage,
        layout: &FinalImageLayout,
        text_file_offset: usize,
        data_file_offset: usize,
        output_name: &str,
    ) -> Result<(), Diagnostic> {
        let relocation_count = image.relocation_table.relocations.len();
        if relocation_count == 0 {
            return Ok(());
        }
        self.fixups.reserve(relocation_count);
        self.targets.reserve(relocation_count);

        let architecture = image.target.architecture;
        let isa = architecture_name(architecture);

        for (_, relocation) in image.relocation_table.relocations.iter() {
            let Some(symbol_address) =
                final_image_symbol_address(image, relocation.symbol_handle, layout)
            else {
                let symbol_name = final_image_symbol_name(image, relocation.symbol_handle);
                if final_image_imports_symbol(image, relocation.symbol_handle) {
                    return Err(Diagnostic::error(format!(
                        "{output_name} cannot import `{symbol_name}` yet; use syscalls or add dynamic binding"
                    ))
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }

                return Err(Diagnostic::error(format!(
                    "{output_name} relocation references unknown symbol `{symbol_name}`"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
            };

            let relocation_target = symbol_address
                .checked_add_signed(relocation.addend)
                .ok_or_else(|| {
                    Diagnostic::error(format!(
                        "{output_name} {isa} relocation target overflows after addend {}",
                        relocation.addend
                    ))
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;

            if let Some(kind_architecture) = kind_architecture(relocation.kind)
                && kind_architecture != architecture
            {
                return Err(Diagnostic::error(format!(
                    "{output_name} {isa} image received {} relocation",
                    architecture_name(kind_architecture)
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
            }

            let (section, section_file_offset, section_len, section_name) = match relocation.kind {
                RelocationKind::Aarch64Page21
                | RelocationKind::Aarch64PageOffset12
                | RelocationKind::Aarch64Branch26 => {
                    if relocation.section != FinalImageSection::Text {
                        return Err(Diagnostic::error(format!(
                            "{output_name} {isa} instruction relocation targets non-text section {:?}",
                            relocation.section
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        ));
                    }
                    (
                        FixupSection::Text,
                        text_file_offset,
                        image.memory.text.len(),
                        ".text",
                    )
                }
                RelocationKind::Absolute64 => match relocation.section {
                    FinalImageSection::Text => (
                        FixupSection::Text,
                        text_file_offset,
                        image.memory.text.len(),
                        ".text",
                    ),
                    FinalImageSection::Data => (
                        FixupSection::Data,
                        data_file_offset,
                        image.memory.data.len(),
                        ".data",
                    ),
                    section @ (FinalImageSection::Bss | FinalImageSection::None) => {
                        return Err(Diagnostic::error(format!(
                            "{output_name} {isa} absolute relocation targets non-materialized section {section:?}"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        ));
                    }
                },
                RelocationKind::X86_64Relative32 => {
                    if layout.section_address(relocation.section).is_none() {
                        return Err(Diagnostic::error(format!(
                            "{output_name} {isa} relative relocation has no section"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        ));
                    }
                    match relocation.section {
                        FinalImageSection::Text => (
                            FixupSection::Text,
                            text_file_offset,
                            image.memory.text.len(),
                            ".text",
                        ),
                        FinalImageSection::Data => (
                            FixupSection::Data,
                            data_file_offset,
                            image.memory.data.len(),
                            ".data",
                        ),
                        section @ (FinalImageSection::Bss | FinalImageSection::None) => {
                            return Err(Diagnostic::error(format!(
                                "{output_name} {isa} relative relocation targets non-materialized section {section:?}"
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                            ));
                        }
                    }
                }
            };

            let patch_width = relocation_field_geometry(relocation.kind).byte_width;
            if relocation
                .offset
                .checked_add(patch_width)
                .is_none_or(|end| end > section_len)
            {
                return Err(Diagnostic::error(format!(
                    "{output_name} {isa} relocation at {section_name} offset {}+{patch_width} exceeds section length {section_len}",
                    relocation.offset
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
            }

            let patch_offset_usize = section_file_offset
                .checked_add(relocation.offset)
                .ok_or_else(|| {
                    Diagnostic::error(format!(
                        "{output_name} {isa} relocation patch offset overflows"
                    ))
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
            let patch_offset = u32::try_from(patch_offset_usize).map_err(|_| {
                Diagnostic::error(format!(
                    "{output_name} {isa} relocation patch offset exceeds 4 GiB"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
            })?;
            let target_id = u32::try_from(self.targets.len()).map_err(|_| {
                Diagnostic::error(format!(
                    "{output_name} {isa} fixup target table exceeds u32::MAX"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
            })?;
            self.targets.push(relocation_target);
            self.fixups.push(Fixup {
                patch_offset,
                target_id,
                kind: FixupKind::from_relocation_kind(relocation.kind),
                section,
                flags: 0,
            });
        }

        Ok(())
    }

    /// Apply every recorded 12-byte [`Fixup`] in one linear in-place pass over
    /// `self.bytes`, using exact `[container, text, data]` file-offset and
    /// virtual-address bases.
    pub fn apply_fixups(
        &mut self,
        architecture: Architecture,
        section_file_offsets: [usize; 3],
        section_vaddrs: [u64; 3],
        output_name: &str,
    ) -> Result<(), Diagnostic> {
        if self.fixups.is_empty() {
            return Ok(());
        }
        let isa = architecture_name(architecture);

        for index in 0..self.fixups.len() {
            let fixup = self.fixups[index];
            let patch_offset = fixup.patch_offset as usize;
            let section_index = fixup.section.index();
            let section_file_offset = section_file_offsets[section_index];
            let section_address = section_vaddrs[section_index];

            match fixup.kind {
                FixupKind::PatchU32Le => {
                    patch_bytes::write_u32(&mut self.bytes, patch_offset, fixup.target_id, isa)?;
                }
                FixupKind::PatchU64Le => {
                    let target = self.target_at(fixup.target_id, output_name)?;
                    patch_bytes::write_u64(&mut self.bytes, patch_offset, target, isa)?;
                }
                FixupKind::Absolute64 => {
                    let target = self.target_at(fixup.target_id, output_name)?;
                    patch_bytes::write_u64(&mut self.bytes, patch_offset, target, isa)?;
                }
                FixupKind::X86_64Relative32 => {
                    if architecture != Architecture::X86_64 {
                        return Err(Diagnostic::error(format!(
                            "{output_name} {isa} image received x86_64 relocation"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        ));
                    }
                    let target = self.target_at(fixup.target_id, output_name)?;
                    let section_offset =
                        patch_offset
                            .checked_sub(section_file_offset)
                            .ok_or_else(|| {
                                Diagnostic::error(format!(
                                    "{output_name} {isa} relative relocation precedes section start"
                                ))
                                .with_refusal_kind(
                                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                                )
                            })? as u64;
                    let relocation_address = section_address
                        .checked_add(section_offset)
                        .and_then(|address| address.checked_add(4))
                        .ok_or_else(|| {
                            Diagnostic::error(format!(
                                "{output_name} {isa} relative relocation origin overflows"
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                            )
                        })?;
                    let delta = i128::from(target) - i128::from(relocation_address);
                    let value = i32::try_from(delta).map_err(|_| {
                        Diagnostic::error(format!(
                            "{output_name} {isa} relative relocation is out of range: {delta} byte(s)"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        )
                    })?;
                    patch_bytes::write_i32(&mut self.bytes, patch_offset, value, isa)?;
                }
                FixupKind::Aarch64Page21 => {
                    if architecture != Architecture::Aarch64 {
                        return Err(Diagnostic::error(format!(
                            "{output_name} {isa} image received AArch64 relocation"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        ));
                    }
                    let target = self.target_at(fixup.target_id, output_name)?;
                    let section_offset =
                        patch_offset
                            .checked_sub(section_file_offset)
                            .ok_or_else(|| {
                                Diagnostic::error(format!(
                                    "{output_name} {isa} ADRP relocation precedes section start"
                                ))
                                .with_refusal_kind(
                                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                                )
                            })? as u64;
                    let instruction_address =
                        section_address.checked_add(section_offset).ok_or_else(|| {
                            Diagnostic::error(format!(
                                "{output_name} {isa} ADRP instruction address overflows"
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                            )
                        })?;
                    patch_aarch64_adrp(
                        &mut self.bytes,
                        patch_offset,
                        section_offset,
                        instruction_address,
                        target,
                        isa,
                    )?;
                }
                FixupKind::Aarch64PageOffset12 => {
                    if architecture != Architecture::Aarch64 {
                        return Err(Diagnostic::error(format!(
                            "{output_name} {isa} image received AArch64 relocation"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        ));
                    }
                    let target = self.target_at(fixup.target_id, output_name)?;
                    let section_offset =
                        patch_offset
                            .checked_sub(section_file_offset)
                            .ok_or_else(|| {
                                Diagnostic::error(format!(
                                "{output_name} {isa} page-offset relocation precedes section start"
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                            )
                            })? as u64;
                    patch_aarch64_add_page_offset(
                        &mut self.bytes,
                        patch_offset,
                        section_offset,
                        target,
                        isa,
                    )?;
                }
                FixupKind::Aarch64Branch26 => {
                    if architecture != Architecture::Aarch64 {
                        return Err(Diagnostic::error(format!(
                            "{output_name} {isa} image received AArch64 relocation"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        ));
                    }
                    let target = self.target_at(fixup.target_id, output_name)?;
                    let section_offset =
                        patch_offset
                            .checked_sub(section_file_offset)
                            .ok_or_else(|| {
                                Diagnostic::error(format!(
                                    "{output_name} {isa} branch relocation precedes section start"
                                ))
                                .with_refusal_kind(
                                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                                )
                            })? as u64;
                    let instruction_address =
                        section_address.checked_add(section_offset).ok_or_else(|| {
                            Diagnostic::error(format!(
                                "{output_name} {isa} branch instruction address overflows"
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                            )
                        })?;
                    patch_aarch64_branch26(
                        &mut self.bytes,
                        patch_offset,
                        section_offset,
                        instruction_address,
                        target,
                        isa,
                    )?;
                }
            }
        }

        Ok(())
    }

    #[inline]
    fn target_at(&self, target_id: u32, output_name: &str) -> Result<u64, Diagnostic> {
        self.targets
            .get(target_id as usize)
            .copied()
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "{output_name} fixup target index {target_id} is out of bounds"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
            })
    }

    #[inline]
    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    #[inline]
    pub fn into_image_bytes(self) -> ImageBytes {
        ImageBytes::from(self.bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::{Fixup, FixupKind, FixupSection, OutputBuffer};
    use crate::{
        FinalImage, FinalImageLayout, FinalImageMemory, FinalImageRelocation, FinalImageSection,
        FinalImageSymbol, apply_relocations,
    };
    use arena::Handle;
    use native_object::{RelocationKind, SymbolKind};
    use target::{Architecture, NativeTarget};

    #[test]
    fn fixup_is_exact_12_bytes_and_copy() {
        assert_eq!(std::mem::size_of::<Fixup>(), 12);
        assert_eq!(std::mem::align_of::<Fixup>(), 4);
        let original = Fixup {
            patch_offset: 64,
            target_id: 3,
            kind: FixupKind::X86_64Relative32,
            section: FixupSection::Text,
            flags: 0,
        };
        let copied = original;
        assert_eq!(original, copied);
    }

    #[test]
    fn output_buffer_single_pass_matches_apply_relocations_x86_64_and_aarch64() {
        // 1. x86-64: Relative32 + Absolute64 + PatchU32Le + PatchU64Le without reallocation.
        let target = NativeTarget::linux_x64();
        let mut image = FinalImage::with_capacity(
            target,
            FinalImageMemory {
                text: vec![0xe8, 0, 0, 0, 0, 0xc3, 0x90, 0x90],
                data: vec![0; 16],
                bss_size: 0,
                bss_alignment: 8,
            },
            Handle::invalid(),
            2,
            0,
            2,
        );
        let callee = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "callee".to_owned(),
            section: FinalImageSection::Text,
            offset: 6,
            size: 2,
            kind: SymbolKind::Function,
        });
        let data_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "global".to_owned(),
            section: FinalImageSection::Data,
            offset: 8,
            size: 8,
            kind: SymbolKind::Object,
        });
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Text,
                offset: 1,
                byte_width: 4,
                symbol_handle: callee,
                addend: 0,
                kind: RelocationKind::X86_64Relative32,
            });
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 0,
                byte_width: 8,
                symbol_handle: data_sym,
                addend: 4,
                kind: RelocationKind::Absolute64,
            });
        let layout = FinalImageLayout {
            text_address: 0x40_1000,
            data_address: 0x40_2000,
            bss_address: 0x40_3000,
        };

        let mut reference = image.clone();
        apply_relocations(&mut reference, &layout, "reference").expect("reference relocations");

        let header_size = 64usize;
        let text_offset = header_size;
        let data_offset = text_offset + image.memory.text.len();
        let total_size = data_offset + image.memory.data.len();

        let mut buffer = OutputBuffer::with_capacity(total_size, 4);
        let initial_ptr = buffer.as_bytes().as_ptr();
        buffer.write_zeros(header_size);
        buffer.record_u32_patch(8, 0x1234_5678).unwrap();
        buffer.record_u64_patch(16, 0x1122_3344_5566_7788).unwrap();
        buffer.write_bytes(&image.memory.text);
        buffer.write_bytes(&image.memory.data);
        buffer
            .record_final_image_relocations(&image, &layout, text_offset, data_offset, "stream")
            .expect("record relocations");
        buffer
            .apply_fixups(
                Architecture::X86_64,
                [0, text_offset, data_offset],
                [0, layout.text_address, layout.data_address],
                "stream",
            )
            .expect("apply fixups");

        assert_eq!(buffer.len(), total_size);
        assert_eq!(
            buffer.as_bytes().as_ptr(),
            initial_ptr,
            "pre-sized OutputBuffer must not reallocate"
        );
        assert_eq!(
            &buffer.as_bytes()[text_offset..data_offset],
            reference.memory.text.as_slice()
        );
        assert_eq!(
            &buffer.as_bytes()[data_offset..total_size],
            reference.memory.data.as_slice()
        );
        assert_eq!(&buffer.as_bytes()[8..12], &0x1234_5678u32.to_le_bytes());
        assert_eq!(
            &buffer.as_bytes()[16..24],
            &0x1122_3344_5566_7788u64.to_le_bytes()
        );

        // 2. AArch64: ADRP + ADD pageoff12 + BL branch26 parity.
        let arm_target = NativeTarget::linux_arm64();
        let mut arm_text = Vec::with_capacity(16);
        arm_text.extend_from_slice(&0x9000_0000u32.to_le_bytes());
        arm_text.extend_from_slice(&0x9100_0000u32.to_le_bytes());
        arm_text.extend_from_slice(&0x9400_0000u32.to_le_bytes());
        arm_text.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
        let mut arm_image = FinalImage::with_capacity(
            arm_target,
            FinalImageMemory {
                text: arm_text,
                data: vec![0; 16],
                bss_size: 0,
                bss_alignment: 8,
            },
            Handle::invalid(),
            2,
            0,
            3,
        );
        let arm_fn = arm_image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "arm_callee".to_owned(),
            section: FinalImageSection::Text,
            offset: 12,
            size: 4,
            kind: SymbolKind::Function,
        });
        let arm_data = arm_image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "arm_data".to_owned(),
            section: FinalImageSection::Data,
            offset: 0,
            size: 16,
            kind: SymbolKind::Object,
        });
        arm_image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Text,
                offset: 0,
                byte_width: 4,
                symbol_handle: arm_data,
                addend: 0x345,
                kind: RelocationKind::Aarch64Page21,
            });
        arm_image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Text,
                offset: 4,
                byte_width: 4,
                symbol_handle: arm_data,
                addend: 0x345,
                kind: RelocationKind::Aarch64PageOffset12,
            });
        arm_image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Text,
                offset: 8,
                byte_width: 4,
                symbol_handle: arm_fn,
                addend: 0,
                kind: RelocationKind::Aarch64Branch26,
            });
        let arm_layout = FinalImageLayout {
            text_address: 0x1_0000_4000,
            data_address: 0x1_0000_8000,
            bss_address: 0x1_0000_c000,
        };
        let mut arm_ref = arm_image.clone();
        apply_relocations(&mut arm_ref, &arm_layout, "arm_ref").expect("arm ref");

        let mut arm_buf = OutputBuffer::with_capacity(64 + arm_image.memory.text.len(), 3);
        arm_buf.write_zeros(64);
        arm_buf.write_bytes(&arm_image.memory.text);
        arm_buf
            .record_final_image_relocations(&arm_image, &arm_layout, 64, 0, "arm_stream")
            .expect("arm record");
        arm_buf
            .apply_fixups(
                Architecture::Aarch64,
                [0, 64, 0],
                [0, arm_layout.text_address, arm_layout.data_address],
                "arm_stream",
            )
            .expect("arm apply");
        assert_eq!(&arm_buf.as_bytes()[64..], arm_ref.memory.text.as_slice());
    }

    #[test]
    fn output_buffer_rejects_arch_mismatch_and_out_of_bounds_fixups() {
        let mut buffer = OutputBuffer::with_exact_capacity(16);
        buffer.write_zeros(16);
        buffer.push_fixup(Fixup {
            patch_offset: 0,
            target_id: 0,
            kind: FixupKind::X86_64Relative32,
            section: FixupSection::Text,
            flags: 0,
        });
        assert!(
            buffer
                .apply_fixups(Architecture::Aarch64, [0, 0, 0], [0, 0x1000, 0], "test")
                .is_err()
        );

        let mut out_of_bounds = OutputBuffer::with_exact_capacity(4);
        out_of_bounds.write_zeros(4);
        out_of_bounds.record_u32_patch(2, 0xdead_beef).unwrap();
        assert!(
            out_of_bounds
                .apply_fixups(Architecture::X86_64, [0, 0, 0], [0, 0, 0], "test")
                .is_err()
        );
    }

    #[test]
    fn record_final_image_relocations_rejects_cross_section_and_straddling_offsets() {
        let layout = FinalImageLayout {
            text_address: 0x40_1000,
            data_address: 0x40_2000,
            bss_address: 0x40_3000,
        };
        let make_image = |text_len: usize, data_len: usize, section, offset, kind, byte_width| {
            let mut image = FinalImage::with_capacity(
                NativeTarget::linux_x64(),
                FinalImageMemory {
                    text: vec![0x90; text_len],
                    data: vec![0xaa; data_len],
                    bss_size: 0,
                    bss_alignment: 8,
                },
                Handle::invalid(),
                1,
                0,
                1,
            );
            let target_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
                name: "target".to_owned(),
                section: FinalImageSection::Text,
                offset: 0,
                size: 4,
                kind: SymbolKind::Function,
            });
            image
                .relocation_table
                .relocations
                .insert(FinalImageRelocation {
                    section,
                    offset,
                    byte_width,
                    symbol_handle: target_symbol,
                    addend: 0,
                    kind,
                });
            image
        };

        // Positive: exact end-aligned relocations in .text (offset 4, width 4) and .data (offset 0, width 8) succeed.
        let valid_text = make_image(
            8,
            8,
            FinalImageSection::Text,
            4,
            RelocationKind::X86_64Relative32,
            4,
        );
        let mut buffer = OutputBuffer::with_exact_capacity(16);
        buffer.write_bytes(&valid_text.memory.text);
        buffer.write_bytes(&valid_text.memory.data);
        buffer
            .record_final_image_relocations(&valid_text, &layout, 0, 8, "valid")
            .expect("in-bounds end-aligned .text relocation must succeed");
        buffer
            .apply_fixups(
                Architecture::X86_64,
                [0, 0, 8],
                [0, layout.text_address, layout.data_address],
                "valid",
            )
            .expect("apply valid fixup");
        assert_eq!(&buffer.as_bytes()[8..16], &[0xaa; 8]);

        // Negative: .text relocation straddling into adjacent .data bytes must fail closed.
        let straddling_text = make_image(
            8,
            8,
            FinalImageSection::Text,
            6,
            RelocationKind::X86_64Relative32,
            4,
        );
        let mut buffer = OutputBuffer::with_exact_capacity(16);
        buffer.write_bytes(&straddling_text.memory.text);
        buffer.write_bytes(&straddling_text.memory.data);
        assert!(
            buffer
                .record_final_image_relocations(&straddling_text, &layout, 0, 8, "straddle")
                .is_err()
        );
        assert_eq!(&buffer.as_bytes()[8..16], &[0xaa; 8]);

        // Negative: .text relocation starting past .text inside .data must fail closed.
        let spillover_text = make_image(
            8,
            8,
            FinalImageSection::Text,
            8,
            RelocationKind::X86_64Relative32,
            4,
        );
        let mut buffer = OutputBuffer::with_exact_capacity(16);
        buffer.write_bytes(&spillover_text.memory.text);
        buffer.write_bytes(&spillover_text.memory.data);
        assert!(
            buffer
                .record_final_image_relocations(&spillover_text, &layout, 0, 8, "spillover")
                .is_err()
        );

        // Negative: .data relocation when .data is empty must fail closed even if container bytes follow.
        let empty_data = make_image(
            8,
            0,
            FinalImageSection::Data,
            0,
            RelocationKind::Absolute64,
            8,
        );
        let mut buffer = OutputBuffer::with_exact_capacity(16);
        buffer.write_zeros(16);
        assert!(
            buffer
                .record_final_image_relocations(&empty_data, &layout, 0, 8, "empty-data")
                .is_err()
        );
    }
}
