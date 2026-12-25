// Post-relocation envelope verification proving that only declared relocation
// bitfields changed between compiler-encoded bytes and final relocated bytes.
//
// For `.text`, we derive per-byte bitmasks directly from
// `relocation_field_geometry` so the in-place patchers and the envelope
// verifier share a single source of truth; for `.data`, we verify that
// mutations occur exclusively inside non-overlapping, eight-byte-aligned
// `Absolute64` slots.

// `.text` and `.data` envelopes are intentionally asymmetric: `.text` checks
// only the compiler-encoded prefix (`..encoded_text_bytes.len()`) because PE
// and Mach-O append import thunks after compiler code, whereas `.data` locks
// exact byte length (`final_data_bytes.len() == encoded_data_bytes.len()`).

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
            .position(|(left, right)| left != right)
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

    let mut in_order = true;
    let mut previous_offset: Option<usize> = None;
    let mut data_relocation_count = 0usize;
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
        if previous_offset.is_some_and(|prev| relocation.offset < prev) {
            in_order = false;
        }
        previous_offset = Some(relocation.offset);
        data_relocation_count += 1;
    }

    if data_relocation_count == 0 {
        return verify_unchanged_span(
            encoded_data_bytes,
            final_data_bytes,
            0,
            encoded_data_bytes.len(),
            |position| {
                format!(
                    "final initialized-data byte {position} changed outside a declared Absolute64 relocation slot"
                )
            },
        );
    }

    fn check_data_offsets(
        encoded_data_bytes: &[u8],
        final_data_bytes: &[u8],
        offsets: impl Iterator<Item = usize>,
    ) -> Result<(), Diagnostic> {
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
                |position| {
                    format!(
                        "final initialized-data byte {position} changed outside a declared Absolute64 relocation slot"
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
            |position| {
                format!(
                    "final initialized-data byte {position} changed outside a declared Absolute64 relocation slot"
                )
            },
        )
    }

    // Fast-path already-ordered relocation plans without allocating a scratch
    // Vec; fall back to sorting a copy only when records arrive out of order.
    if in_order {
        let ordered = relocations
            .records()
            .filter(|(_, relocation)| relocation.section == SectionKind::Data)
            .map(|(_, relocation)| relocation.offset);
        check_data_offsets(encoded_data_bytes, final_data_bytes, ordered)?;
    } else {
        let mut offsets = Vec::with_capacity(data_relocation_count);
        for (_, relocation) in relocations.records() {
            if relocation.section == SectionKind::Data {
                offsets.push(relocation.offset);
            }
        }
        offsets.sort_unstable();
        check_data_offsets(encoded_data_bytes, final_data_bytes, offsets.into_iter())?;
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
    // Check only the compiler-encoded prefix; container writers may append
    // import thunks after compiler code.
    let final_compiler_text = &final_text_bytes[..encoded_text_bytes.len()];
    let mut in_order = true;
    let mut previous_offset: Option<usize> = None;
    let mut text_relocation_count = 0usize;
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
        debug_assert_eq!(end, relocation.offset + geometry.byte_width);
        if previous_offset.is_some_and(|prev| relocation.offset < prev) {
            in_order = false;
        }
        previous_offset = Some(relocation.offset);
        text_relocation_count += 1;
    }

    if text_relocation_count == 0 {
        return verify_unchanged_span(
            encoded_text_bytes,
            final_compiler_text,
            0,
            encoded_text_bytes.len(),
            |position| {
                format!(
                    "final compiler .text byte {position} changed outside its declared relocation field"
                )
            },
        );
    }

    fn check_text_spans(
        encoded_text_bytes: &[u8],
        final_compiler_text: &[u8],
        spans: impl Iterator<Item = (usize, usize, u64)>,
    ) -> Result<(), Diagnostic> {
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
                |position| {
                    format!(
                        "final compiler .text byte {position} changed outside its declared relocation field"
                    )
                },
            )?;
            let mask_bytes = mask.to_le_bytes();
            for (mask_index, byte_offset) in (offset..end).enumerate() {
                let changed_bits =
                    encoded_text_bytes[byte_offset] ^ final_compiler_text[byte_offset];
                if changed_bits & !mask_bytes[mask_index] != 0 {
                    return Err(Diagnostic::error(format!(
                        "final compiler .text byte {byte_offset} changed outside its declared relocation field"
                    ))
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }
            }
            cursor = end;
        }
        verify_unchanged_span(
            encoded_text_bytes,
            final_compiler_text,
            cursor,
            encoded_text_bytes.len(),
            |position| {
                format!(
                    "final compiler .text byte {position} changed outside its declared relocation field"
                )
            },
        )
    }

    // Fast-path already-ordered relocation plans without allocating a scratch
    // Vec; fall back to sorting a copy only when records arrive out of order.
    if in_order {
        let ordered = relocations
            .records()
            .filter(|(_, relocation)| relocation.section == SectionKind::Text)
            .map(|(_, relocation)| {
                let geometry = relocation_field_geometry(relocation.kind);
                (
                    relocation.offset,
                    relocation.offset + geometry.byte_width,
                    geometry.mask,
                )
            });
        check_text_spans(encoded_text_bytes, final_compiler_text, ordered)?;
    } else {
        let mut spans = Vec::with_capacity(text_relocation_count);
        for (_, relocation) in relocations.records() {
            if relocation.section == SectionKind::Text {
                let geometry = relocation_field_geometry(relocation.kind);
                spans.push((
                    relocation.offset,
                    relocation.offset + geometry.byte_width,
                    geometry.mask,
                ));
            }
        }
        spans.sort_unstable_by_key(|&(offset, _, _)| offset);
        check_text_spans(encoded_text_bytes, final_compiler_text, spans.into_iter())?;
    }

    Ok(())
}

#[cfg(test)]
mod tests;
