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

fn verify_unchanged_span(
    encoded: &[u8],
    final_bytes: &[u8],
    start: usize,
    end: usize,
    format_error: impl FnOnce(usize) -> String,
) -> Result<(), Diagnostic> {
    if encoded[start..end] != final_bytes[start..end] {
        let rel = encoded[start..end]
            .iter()
            .zip(&final_bytes[start..end])
            .position(|(a, b)| a != b)
            .expect("unequal slices differ at some byte");
        return Err(Diagnostic::error(format_error(start + rel))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    Ok(())
}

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

    let mut offsets = Vec::new();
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
            .filter(|end| *end <= encoded_data_bytes.len())
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "initialized-data relocation at byte {} exceeds encoded data",
                    relocation.offset
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
            })?;
        debug_assert_eq!(end, relocation.offset + 8);
        offsets.push(relocation.offset);
    }

    if !offsets.is_sorted() {
        offsets.sort_unstable();
    }
    let mut cursor = 0usize;
    for offset in offsets {
        if offset < cursor {
            return Err(Diagnostic::error(format!(
                "initialized-data relocation at byte {offset} overlaps another relocation slot"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        verify_unchanged_span(
            encoded_data_bytes,
            final_data_bytes,
            cursor,
            offset,
            |pos| {
                format!(
                    "final initialized-data byte {pos} changed outside a declared Absolute64 relocation slot"
                )
            },
        )?;
        cursor = offset + 8;
    }
    verify_unchanged_span(
        encoded_data_bytes,
        final_data_bytes,
        cursor,
        encoded_data_bytes.len(),
        |pos| {
            format!(
                "final initialized-data byte {pos} changed outside a declared Absolute64 relocation slot"
            )
        },
    )?;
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
    let mut spans = Vec::new();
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
        let end = relocation
            .offset
            .checked_add(geometry.byte_width)
            .filter(|end| *end <= encoded_text_bytes.len())
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "text relocation at byte {} exceeds encoded .text",
                    relocation.offset
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
            })?;
        spans.push((relocation.offset, end, geometry.mask));
    }

    if !spans.is_sorted_by_key(|&(offset, _, _)| offset) {
        spans.sort_unstable_by_key(|&(offset, _, _)| offset);
    }
    let mut cursor = 0usize;
    for (offset, end, mask) in spans {
        if offset < cursor {
            return Err(Diagnostic::error(format!(
                "text relocation at byte {offset} overlaps another relocation field"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        verify_unchanged_span(
            encoded_text_bytes,
            final_compiler_text,
            cursor,
            offset,
            |pos| {
                format!(
                    "final compiler .text byte {pos} changed outside its declared relocation field"
                )
            },
        )?;
        let mask_bytes = mask.to_le_bytes();
        for (i, byte_offset) in (offset..end).enumerate() {
            let changed_bits = encoded_text_bytes[byte_offset] ^ final_compiler_text[byte_offset];
            if changed_bits & !mask_bytes[i] != 0 {
                return Err(Diagnostic::error(format!(
                    "final compiler .text byte {byte_offset} changed outside its declared relocation field"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
            }
        }
        cursor = end;
    }
    verify_unchanged_span(
        encoded_text_bytes,
        final_compiler_text,
        cursor,
        encoded_text_bytes.len(),
        |pos| {
            format!("final compiler .text byte {pos} changed outside its declared relocation field")
        },
    )?;

    Ok(())
}

#[cfg(test)]
mod tests;
