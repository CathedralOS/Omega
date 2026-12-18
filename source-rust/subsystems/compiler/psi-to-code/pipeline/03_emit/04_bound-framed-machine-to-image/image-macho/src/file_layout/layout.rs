// Alignment utilities for Mach-O container planning and section headers.

// Mach-O `section_64.align` stores log2(alignment); clamp 0 to 1 so an unset
// alignment encodes as 0 (1-byte aligned) rather than 64.
pub(crate) fn alignment_power(alignment: usize) -> u32 {
    alignment.max(1).trailing_zeros()
}

pub(crate) use image::{align_to, align_to_u64};
