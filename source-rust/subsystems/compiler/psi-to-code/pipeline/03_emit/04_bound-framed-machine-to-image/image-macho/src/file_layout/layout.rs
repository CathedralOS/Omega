// Alignment utilities for Mach-O container planning and section headers.

// Mach-O `section_64.align` stores log2(alignment); clamp 0 to 1 so an unset
// alignment encodes as 0 (1-byte aligned) rather than 64.
pub(crate) fn alignment_power(alignment: usize) -> u32 {
    alignment.max(1).trailing_zeros()
}

pub(crate) fn checked_align_to(value: usize, alignment: usize) -> Option<usize> {
    if !alignment.is_power_of_two() {
        return None;
    }
    let mask = alignment - 1;
    value.checked_add(mask).map(|rounded| rounded & !mask)
}

pub(crate) fn checked_align_to_u64(value: u64, alignment: u64) -> Option<u64> {
    if !alignment.is_power_of_two() {
        return None;
    }
    let mask = alignment - 1;
    value.checked_add(mask).map(|rounded| rounded & !mask)
}
