// Bounds-checked little-endian scalar reads and writes shared by every
// relocation patcher (`relocations`, `sliding_window`, and `stream_emit`).
//
// We route all instruction and slot byte patching through `relocation_range`
// so an out-of-bounds or `usize`-overflowing relocation offset always surfaces
// an `ImageRelocationOrLayoutFailed` diagnostic instead of panicking on a
// slice index.

use std::ops::Range;

use diagnostics::Diagnostic;

pub(crate) fn read_u32(
    bytes: &[u8],
    offset: usize,
    relocation_name: &str,
) -> Result<u32, Diagnostic> {
    let slice = &bytes[relocation_range(bytes.len(), offset, 4, relocation_name)?];
    Ok(u32::from_le_bytes(
        slice.try_into().expect("u32 relocation slice has length 4"),
    ))
}

pub(crate) fn write_u32(
    bytes: &mut [u8],
    offset: usize,
    value: u32,
    relocation_name: &str,
) -> Result<(), Diagnostic> {
    write_bytes(bytes, offset, &value.to_le_bytes(), relocation_name)
}

pub(crate) fn write_u64(
    bytes: &mut [u8],
    offset: usize,
    value: u64,
    relocation_name: &str,
) -> Result<(), Diagnostic> {
    write_bytes(bytes, offset, &value.to_le_bytes(), relocation_name)
}

pub(crate) fn write_i32(
    bytes: &mut [u8],
    offset: usize,
    value: i32,
    relocation_name: &str,
) -> Result<(), Diagnostic> {
    write_bytes(bytes, offset, &value.to_le_bytes(), relocation_name)
}

fn write_bytes(
    bytes: &mut [u8],
    offset: usize,
    value: &[u8],
    relocation_name: &str,
) -> Result<(), Diagnostic> {
    let range = relocation_range(bytes.len(), offset, value.len(), relocation_name)?;
    bytes[range].copy_from_slice(value);
    Ok(())
}

fn relocation_range(
    bytes_len: usize,
    offset: usize,
    width: usize,
    relocation_name: &str,
) -> Result<Range<usize>, Diagnostic> {
    let end = offset.checked_add(width).ok_or_else(|| {
        Diagnostic::error(format!("{relocation_name} relocation offset overflow"))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
    })?;
    if end > bytes_len {
        return Err(Diagnostic::error(format!(
            "{relocation_name} relocation spans bytes {offset}..{end} in a section of {bytes_len} bytes"
        )).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    Ok(offset..end)
}

#[cfg(test)]
mod tests;
