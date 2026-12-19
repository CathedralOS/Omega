// Architecture-checked in-place relocation patcher for `FinalImage` and single
// source of truth (`relocation_field_geometry`) for relocation bitfield masks.
//
// We resolve each relocation's symbol address against `FinalImageLayout`,
// verify architecture and section compatibility, compute relative deltas in
// `i128` so `u64` differences exceeding `2^63` cannot wrap into valid signed
// range, and patch the exact bitfield in place. Both `relocation_envelope` and
// `sliding_window` reuse `relocation_field_geometry` and the AArch64 patchers
// defined here.

use crate::{
    FinalImage, FinalImageLayout, FinalImageSection, final_image_imports_symbol,
    final_image_symbol_address, final_image_symbol_name, patch_bytes,
};
use diagnostics::Diagnostic;
use native_object::RelocationKind;
use target::Architecture;

pub fn apply_relocations(
    image: &mut FinalImage,
    layout: &FinalImageLayout,
    output_name: &str,
) -> Result<(), Diagnostic> {
    if image.relocation_table.relocations.is_empty() {
        return Ok(());
    }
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
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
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
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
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

        match relocation.kind {
            RelocationKind::Absolute64 => {
                let section = relocation.section;
                let section_bytes = image.memory.initialized_section_mut(section).ok_or_else(|| {
                    Diagnostic::error(format!(
                        "{output_name} {isa} absolute relocation targets non-materialized section {section:?}"
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
                })?;
                patch_bytes::write_u64(section_bytes, relocation.offset, relocation_target, isa)?;
            }
            RelocationKind::X86_64Relative32 => {
                let section = relocation.section;
                let section_address = layout.section_address(section).ok_or_else(|| {
                    Diagnostic::error(format!(
                        "{output_name} {isa} relative relocation has no section"
                    ))
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
                let relocation_offset = u64::try_from(relocation.offset).map_err(|_| {
                    Diagnostic::error(format!(
                        "{output_name} {isa} relative relocation offset overflows u64"
                    ))
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
                let relocation_address = section_address
                    .checked_add(relocation_offset)
                    .and_then(|address| address.checked_add(4))
                    .ok_or_else(|| {
                        Diagnostic::error(format!(
                            "{output_name} {isa} relative relocation origin overflows"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        )
                    })?;
                // Widen to `i128` before subtracting so a `u64` distance above
                // `2^63` fails out-of-range instead of wrapping into `i32`.
                let delta = i128::from(relocation_target) - i128::from(relocation_address);
                let value = i32::try_from(delta).map_err(|_| {
                    Diagnostic::error(format!(
                        "{output_name} {isa} relative relocation is out of range: {delta} byte(s)"
                    ))
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
                let section_bytes = image.memory.initialized_section_mut(section).ok_or_else(|| {
                    Diagnostic::error(format!(
                        "{output_name} {isa} relative relocation targets non-materialized section {section:?}"
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
                })?;
                patch_bytes::write_i32(section_bytes, relocation.offset, value, isa)?;
            }
            RelocationKind::Aarch64Page21 => {
                require_text_relocation(output_name, isa, relocation.section)?;
                let relocation_offset = u64::try_from(relocation.offset).map_err(|_| {
                    Diagnostic::error(format!(
                        "{output_name} {isa} ADRP relocation offset overflows u64"
                    ))
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
                let instruction_address = layout
                    .text_address
                    .checked_add(relocation_offset)
                    .ok_or_else(|| {
                        Diagnostic::error(format!(
                            "{output_name} {isa} ADRP instruction address overflows"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        )
                    })?;
                patch_aarch64_adrp(
                    &mut image.memory.text,
                    relocation.offset,
                    relocation_offset,
                    instruction_address,
                    relocation_target,
                    isa,
                )?;
            }
            RelocationKind::Aarch64PageOffset12 => {
                require_text_relocation(output_name, isa, relocation.section)?;
                let relocation_offset = u64::try_from(relocation.offset).map_err(|_| {
                    Diagnostic::error(format!(
                        "{output_name} {isa} page-offset relocation offset overflows u64"
                    ))
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
                patch_aarch64_add_page_offset(
                    &mut image.memory.text,
                    relocation.offset,
                    relocation_offset,
                    relocation_target,
                    isa,
                )?;
            }
            RelocationKind::Aarch64Branch26 => {
                require_text_relocation(output_name, isa, relocation.section)?;
                let relocation_offset = u64::try_from(relocation.offset).map_err(|_| {
                    Diagnostic::error(format!(
                        "{output_name} {isa} branch relocation offset overflows u64"
                    ))
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
                let instruction_address = layout
                    .text_address
                    .checked_add(relocation_offset)
                    .ok_or_else(|| {
                        Diagnostic::error(format!(
                            "{output_name} {isa} branch instruction address overflows"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        )
                    })?;
                patch_aarch64_branch26(
                    &mut image.memory.text,
                    relocation.offset,
                    relocation_offset,
                    instruction_address,
                    relocation_target,
                    isa,
                )?;
            }
        }
    }

    Ok(())
}

pub fn validate_relative_relocation_target(
    kind: RelocationKind,
    section_bytes: &[u8],
    field_offset: usize,
    section_address: u64,
    expected_target: u64,
) -> Result<(), Diagnostic> {
    // x86-64 RIP-relative displacements measure from the end of the 4-byte
    // immediate (`origin_bias = 4`), whereas AArch64 `B`/`BL` measures from
    // the branch instruction itself (`origin_bias = 0`).
    let (displacement, origin_bias) = match kind {
        RelocationKind::X86_64Relative32 => (
            i64::from(
                patch_bytes::read_u32(section_bytes, field_offset, "relative target")? as i32,
            ),
            4,
        ),
        RelocationKind::Aarch64Branch26 => {
            if (field_offset & 3) != 0 || (section_address & 3) != 0 {
                return Err(Diagnostic::error(
                    "AArch64 branch relocation is not instruction-aligned",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
            }
            let word = patch_bytes::read_u32(section_bytes, field_offset, "relative target")?;
            let mask = relocation_field_geometry(kind).mask as u32;
            let immediate = ((word & mask) << 6) as i32 >> 6;
            (i64::from(immediate) * 4, 0)
        }
        RelocationKind::Aarch64Page21
        | RelocationKind::Aarch64PageOffset12
        | RelocationKind::Absolute64 => {
            return Err(
                Diagnostic::error("entry body call has no relative target field")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ),
            );
        }
    };
    let origin = section_address
        .checked_add(u64::try_from(field_offset).map_err(|_| {
            Diagnostic::error("relative target field exceeds u64")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?)
        .and_then(|address| address.checked_add(origin_bias))
        .ok_or_else(|| {
            Diagnostic::error("relative target origin overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
    if origin.checked_add_signed(displacement) != Some(expected_target) {
        return Err(Diagnostic::error(
            "relative field does not resolve to its exact selected target",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    Ok(())
}

pub(crate) const fn kind_architecture(kind: RelocationKind) -> Option<Architecture> {
    match kind {
        RelocationKind::Aarch64Page21
        | RelocationKind::Aarch64PageOffset12
        | RelocationKind::Aarch64Branch26 => Some(Architecture::Aarch64),
        RelocationKind::X86_64Relative32 => Some(Architecture::X86_64),
        RelocationKind::Absolute64 => None,
    }
}

pub(crate) const fn architecture_name(architecture: Architecture) -> &'static str {
    match architecture {
        Architecture::Aarch64 => "AArch64",
        Architecture::X86_64 => "x86_64",
        Architecture::Wasm32 => "wasm32",
        Architecture::Wasm64 => "wasm64",
        Architecture::Alpha => "alpha",
        Architecture::Riscv64 => "riscv64",
    }
}

pub(crate) struct RelocationFieldGeometry {
    pub byte_width: usize, // Width of the patched word or slot in bytes.
    pub mask: u64,         // Little-endian bitmask of mutable instruction/slot bits.
}

// Single source of truth for mutable bitfields shared by patchers and the
// post-patch envelope verifier:
// - AArch64 ADRP: `immlo` in bits 30:29 and `immhi` in bits 23:5 (`0x60ff_ffe0`).
// - AArch64 ADD imm12: bits 21:10 (`0x003f_fc00`).
// - AArch64 B/BL imm26: bits 25:0 (`0x03ff_ffff`).
pub(crate) const fn relocation_field_geometry(kind: RelocationKind) -> RelocationFieldGeometry {
    match kind {
        RelocationKind::Aarch64Page21 => RelocationFieldGeometry {
            byte_width: 4,
            mask: 0x60ff_ffe0,
        },
        RelocationKind::Aarch64PageOffset12 => RelocationFieldGeometry {
            byte_width: 4,
            mask: 0x003f_fc00,
        },
        RelocationKind::Aarch64Branch26 => RelocationFieldGeometry {
            byte_width: 4,
            mask: 0x03ff_ffff,
        },
        RelocationKind::Absolute64 => RelocationFieldGeometry {
            byte_width: 8,
            mask: u64::MAX,
        },
        RelocationKind::X86_64Relative32 => RelocationFieldGeometry {
            byte_width: 4,
            mask: 0xffff_ffff,
        },
    }
}

fn require_text_relocation(
    output_name: &str,
    isa: &str,
    section: FinalImageSection,
) -> Result<(), Diagnostic> {
    if section == FinalImageSection::Text {
        Ok(())
    } else {
        Err(Diagnostic::error(format!(
            "{output_name} {isa} instruction relocation targets non-text section {section:?}"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed))
    }
}

pub(crate) fn patch_aarch64_adrp(
    text: &mut [u8],
    offset: usize,
    section_offset: u64,
    instruction_address: u64,
    symbol_address: u64,
    isa: &str,
) -> Result<(), Diagnostic> {
    if (section_offset & 3) != 0 || (instruction_address & 3) != 0 {
        return Err(
            Diagnostic::error("AArch64 ADRP relocation is not instruction-aligned")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed),
        );
    }
    let instruction_page = instruction_address & !0xfff;
    let symbol_page = symbol_address & !0xfff;
    // Compute page delta in `i128` so high-bit target addresses cannot wrap
    // into the signed 21-bit ADRP page range `[-2^20, 2^20)`.
    let page_delta = (i128::from(symbol_page) - i128::from(instruction_page)) >> 12;

    if !(-(1i128 << 20)..(1i128 << 20)).contains(&page_delta) {
        return Err(Diagnostic::error(format!(
            "AArch64 ADRP relocation is out of range: {page_delta} page(s)"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }

    let immediate = (page_delta as u32) & 0x1f_ffff;
    let immediate_low = immediate & 0b11;
    let immediate_high = (immediate >> 2) & 0x7ffff;
    let mask = relocation_field_geometry(RelocationKind::Aarch64Page21).mask as u32;
    let mut instruction = patch_bytes::read_u32(text, offset, isa)?;
    instruction &= !mask;
    instruction |= (immediate_low << 29) | (immediate_high << 5);
    patch_bytes::write_u32(text, offset, instruction, isa)
}

pub(crate) fn patch_aarch64_add_page_offset(
    text: &mut [u8],
    offset: usize,
    section_offset: u64,
    symbol_address: u64,
    isa: &str,
) -> Result<(), Diagnostic> {
    let mut instruction = patch_bytes::read_u32(text, offset, isa)?;
    if (section_offset & 3) != 0 {
        return Err(
            Diagnostic::error("AArch64 page-offset relocation is not instruction-aligned")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed),
        );
    }
    let page_offset = (symbol_address & 0xfff) as u32;
    let mask = relocation_field_geometry(RelocationKind::Aarch64PageOffset12).mask as u32;
    instruction &= !mask;
    instruction |= page_offset << 10;
    patch_bytes::write_u32(text, offset, instruction, isa)
}

pub(crate) fn patch_aarch64_branch26(
    text: &mut [u8],
    offset: usize,
    section_offset: u64,
    instruction_address: u64,
    symbol_address: u64,
    isa: &str,
) -> Result<(), Diagnostic> {
    if (section_offset & 3) != 0 || (instruction_address & 3) != 0 {
        return Err(
            Diagnostic::error("AArch64 branch relocation is not instruction-aligned")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed),
        );
    }
    // Compute byte delta in `i128` so high-bit targets cannot wrap into the
    // signed 26-bit instruction-count range `[-2^25, 2^25)`.
    let byte_delta = i128::from(symbol_address) - i128::from(instruction_address);
    if (byte_delta & 3) != 0 {
        return Err(Diagnostic::error(
            "AArch64 branch relocation target is not instruction-aligned",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    let immediate = byte_delta >> 2;
    if !(-(1i128 << 25)..(1i128 << 25)).contains(&immediate) {
        return Err(Diagnostic::error(format!(
            "AArch64 branch relocation is out of range: {immediate} instruction(s)"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }

    let mask = relocation_field_geometry(RelocationKind::Aarch64Branch26).mask as u32;
    let mut instruction = patch_bytes::read_u32(text, offset, isa)?;
    instruction &= !mask;
    instruction |= (immediate as u32) & 0x03ff_ffff;
    patch_bytes::write_u32(text, offset, instruction, isa)
}

#[cfg(test)]
mod tests;
