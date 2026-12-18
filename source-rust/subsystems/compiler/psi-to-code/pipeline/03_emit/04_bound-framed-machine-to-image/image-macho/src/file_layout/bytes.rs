// Thin little-endian `OutputBuffer` helpers used by Mach-O segment writers.

use image::OutputBuffer;

#[inline]
pub(crate) fn write_u32(output: &mut OutputBuffer, value: u32) {
    output.write_u32_le(value);
}

#[inline]
pub(crate) fn write_u64(output: &mut OutputBuffer, value: u64) {
    output.write_u64_le(value);
}

#[inline]
pub(crate) fn write_fixed_string_16(output: &mut OutputBuffer, value: &str) {
    output.write_fixed_string_16(value);
}

#[inline]
pub(crate) fn write_reserved_u32s(output: &mut OutputBuffer, count: usize) {
    output.write_zeros(count * 4);
}
