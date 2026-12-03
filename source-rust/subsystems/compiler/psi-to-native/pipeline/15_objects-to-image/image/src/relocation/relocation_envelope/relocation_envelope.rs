/*
We prove after relocation patching that only declared relocation bitfields
changed between the compiler-encoded bytes and the final relocated bytes. For
`.text`, we derive per-byte bitmasks directly from `relocation_field_geometry`
so the patcher and the envelope verifier share a single source of truth; for
`.data`, we verify that changes occur exclusively inside non-overlapping,
eight-byte-aligned `Absolute64` slots.
*/

use crate::relocations::relocation_field_geometry;
use diagnostics::Diagnostic;
use native_object::{RelocationKind, RelocationPlan, SectionKind};

pub fn validate_final_initialized_data_relocation_envelope(
    encoded_data_bytes: &[u8],
    final_data_bytes: &[u8],
    relocations: &RelocationPlan,
) -> Result<(), Diagnostic> {
    if final_data_bytes.len() != encoded_data_bytes.len() {
        return Err(Diagnostic::error(format!(
            "relocated initialized data has {} byte(s), expected exactly {}",
            final_data_bytes.len(),
            encoded_data_bytes.len()
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }

    let mut mutable_bytes = vec![false; encoded_data_bytes.len()];
    for (_, relocation) in relocations.records() {
        if relocation.section != SectionKind::Data {
            continue;
        }
        if relocation.kind != RelocationKind::Absolute64 || relocation.byte_width != 8 {
            return Err(Diagnostic::error(format!(
                "initialized-data relocation at byte {} must be an Absolute64 width-8 slot",
                relocation.offset
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        if relocation.offset % 8 != 0 {
            return Err(Diagnostic::error(format!(
                "initialized-data Absolute64 relocation at byte {} is not eight-byte aligned",
                relocation.offset
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        let end = relocation
            .offset
            .checked_add(8)
            .filter(|end| *end <= mutable_bytes.len())
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "initialized-data relocation at byte {} exceeds encoded data",
                    relocation.offset
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
            })?;
        if mutable_bytes[relocation.offset..end]
            .iter()
            .any(|mutable| *mutable)
        {
            return Err(Diagnostic::error(format!(
                "initialized-data relocation at byte {} overlaps another relocation slot",
                relocation.offset
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        mutable_bytes[relocation.offset..end].fill(true);
    }

    for (offset, ((encoded, final_byte), mutable)) in encoded_data_bytes
        .iter()
        .zip(final_data_bytes)
        .zip(&mutable_bytes)
        .enumerate()
    {
        if !mutable && encoded != final_byte {
            return Err(Diagnostic::error(format!(
                "final initialized-data byte {offset} changed outside a declared Absolute64 relocation slot"
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
    }
    Ok(())
}

pub fn validate_final_text_relocation_envelope(
    encoded_text_bytes: &[u8],
    final_text_bytes: &[u8],
    relocations: &RelocationPlan,
) -> Result<(), Diagnostic> {
    if final_text_bytes.len() < encoded_text_bytes.len() {
        return Err(Diagnostic::error(format!(
            "relocated .text truncated compiler code from {} to {} byte(s)",
            encoded_text_bytes.len(),
            final_text_bytes.len()
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    let final_compiler_text = &final_text_bytes[..encoded_text_bytes.len()];
    let mut mutable_bits = vec![0u8; encoded_text_bytes.len()];
    for (_, relocation) in relocations.records() {
        if relocation.section != SectionKind::Text {
            continue;
        }
        let geometry = relocation_field_geometry(relocation.kind);
        if relocation.byte_width != geometry.byte_width {
            return Err(Diagnostic::error(format!(
                "text relocation at byte {} has width {}, expected {} for {:?}",
                relocation.offset, relocation.byte_width, geometry.byte_width, relocation.kind
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        let mask_bytes = geometry.mask.to_le_bytes();
        let masks = &mask_bytes[..geometry.byte_width];
        let end = relocation
            .offset
            .checked_add(geometry.byte_width)
            .filter(|end| *end <= mutable_bits.len())
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "text relocation at byte {} exceeds encoded .text",
                    relocation.offset
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
            })?;
        if mutable_bits[relocation.offset..end]
            .iter()
            .any(|mask| *mask != 0)
        {
            return Err(Diagnostic::error(format!(
                "text relocation at byte {} overlaps another relocation field",
                relocation.offset
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        mutable_bits[relocation.offset..end].copy_from_slice(masks);
    }

    for (offset, ((encoded, final_byte), mutable_mask)) in encoded_text_bytes
        .iter()
        .zip(final_compiler_text)
        .zip(&mutable_bits)
        .enumerate()
    {
        let changed_bits = encoded ^ final_byte;
        if changed_bits & !mutable_mask != 0 {
            return Err(Diagnostic::error(format!(
                "final compiler .text byte {offset} changed outside its declared relocation field"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests;
