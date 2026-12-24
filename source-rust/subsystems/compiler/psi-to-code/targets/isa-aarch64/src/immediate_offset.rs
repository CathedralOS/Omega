// Canonical sequences for unsigned 32-bit AArch64 byte offsets:
// - Below 16 MiB (or when `destination` aliases `base` or is `sp`), use 1+
//   64-bit `add`/`sub` immediate instructions stepping in 4095-page chunks.
// - From 16 MiB through `u32::MAX` when `destination != 31 && destination != base`,
//   materialize the offset in `destination` with `movz` (plus `movk` when the
//   low 16 bits are nonzero) and finish with extended-register `add`/`sub uxtx`
//   (which accepts `sp` as `Rn`), keeping every large offset to 2-3 instructions.

pub(crate) const ADD_IMMEDIATE: u32 = 0x9100_0000;
pub(crate) const SUBTRACT_IMMEDIATE: u32 = 0xd100_0000;
const ADD_EXTENDED_UXTX: u32 = 0x8b20_6000;
const SUBTRACT_EXTENDED_UXTX: u32 = 0xcb20_6000;
const MOVZ_X: u32 = 0xd280_0000;
const MOVZ_X_LSL16: u32 = 0xd2a0_0000;
const MOVK_X_LSL16: u32 = 0xf2a0_0000;
const SHIFT_TWELVE: u32 = 1 << 22;
const IMMEDIATE_LIMIT: u64 = 4095;

const fn can_use_wide_offset(destination: u8, base: u8, amount: u64) -> bool {
    destination != 31 && destination != base && amount > 0x00ff_ffff && amount <= u32::MAX as u64
}

const fn extended_opcode(opcode: u32) -> u32 {
    if opcode == ADD_IMMEDIATE {
        ADD_EXTENDED_UXTX
    } else if opcode == SUBTRACT_IMMEDIATE {
        SUBTRACT_EXTENDED_UXTX
    } else {
        panic!("immediate_offset expects ADD_IMMEDIATE or SUBTRACT_IMMEDIATE");
    }
}

fn push_wide_offset_words(
    words: &mut Vec<u32>,
    opcode: u32,
    destination: u8,
    base: u8,
    amount: u64,
) {
    let dest = u32::from(destination);
    let low = amount as u16;
    let high = (amount >> 16) as u16;
    debug_assert!(high >= 0x0100);
    if low == 0 {
        words.push(MOVZ_X_LSL16 | (u32::from(high) << 5) | dest);
    } else {
        words.push(MOVZ_X | (u32::from(low) << 5) | dest);
        words.push(MOVK_X_LSL16 | (u32::from(high) << 5) | dest);
    }
    words.push(extended_opcode(opcode) | (dest << 16) | (u32::from(base) << 5) | dest);
}

fn push_wide_offset_bytes(
    bytes: &mut Vec<u8>,
    opcode: u32,
    destination: u8,
    base: u8,
    amount: u64,
) {
    let dest = u32::from(destination);
    let low = amount as u16;
    let high = (amount >> 16) as u16;
    debug_assert!(high >= 0x0100);
    if low == 0 {
        bytes.extend_from_slice(&(MOVZ_X_LSL16 | (u32::from(high) << 5) | dest).to_le_bytes());
    } else {
        bytes.extend_from_slice(&(MOVZ_X | (u32::from(low) << 5) | dest).to_le_bytes());
        bytes.extend_from_slice(&(MOVK_X_LSL16 | (u32::from(high) << 5) | dest).to_le_bytes());
    }
    bytes.extend_from_slice(
        &(extended_opcode(opcode) | (dest << 16) | (u32::from(base) << 5) | dest).to_le_bytes(),
    );
}

pub(crate) const fn address_word_count_for(destination: u8, base: u8, amount: u64) -> u64 {
    if destination != 31 && destination != base {
        target_aarch64::form_effects::non_aliasing_address_word_count(amount)
    } else {
        target_aarch64::form_effects::address_word_count(amount)
    }
}

pub(crate) const fn page_step_word_count_for(destination: u8, base: u8, pages: u64) -> u64 {
    if destination != 31 && destination != base {
        target_aarch64::form_effects::non_aliasing_page_step_word_count(pages)
    } else {
        pages.div_ceil(IMMEDIATE_LIMIT)
    }
}

const fn step(opcode: u32, shifted: bool, immediate: u64, destination: u8, base: u8) -> u32 {
    opcode
        | if shifted { SHIFT_TWELVE } else { 0 }
        | ((immediate as u32) << 10)
        | ((base as u32) << 5)
        | destination as u32
}

const fn offset_step_word_count(amount: u64) -> u64 {
    let pages = (amount >> 12).div_ceil(IMMEDIATE_LIMIT);
    if amount & IMMEDIATE_LIMIT != 0 {
        pages + 1
    } else {
        pages
    }
}

pub(crate) fn append_page_steps(
    words: &mut Vec<u32>,
    opcode: u32,
    destination: u8,
    base: u8,
    pages: u64,
) {
    if let Some(amount) = pages.checked_shl(12)
        && can_use_wide_offset(destination, base, amount)
    {
        push_wide_offset_words(words, opcode, destination, base, amount);
        return;
    }
    let mut remaining = pages;
    let mut source = base;
    while remaining != 0 {
        let chunk = remaining.min(IMMEDIATE_LIMIT);
        words.push(step(opcode, true, chunk, destination, source));
        remaining -= chunk;
        source = destination;
    }
}

pub(crate) fn append_page_step_bytes(
    bytes: &mut Vec<u8>,
    opcode: u32,
    destination: u8,
    base: u8,
    pages: u64,
) {
    if let Some(amount) = pages.checked_shl(12)
        && can_use_wide_offset(destination, base, amount)
    {
        push_wide_offset_bytes(bytes, opcode, destination, base, amount);
        return;
    }
    let mut remaining = pages;
    let mut source = base;
    while remaining != 0 {
        let chunk = remaining.min(IMMEDIATE_LIMIT);
        bytes.extend_from_slice(&step(opcode, true, chunk, destination, source).to_le_bytes());
        remaining -= chunk;
        source = destination;
    }
}

pub(crate) fn append_offset_steps(
    words: &mut Vec<u32>,
    opcode: u32,
    destination: u8,
    base: u8,
    amount: u64,
) {
    if can_use_wide_offset(destination, base, amount) {
        push_wide_offset_words(words, opcode, destination, base, amount);
        return;
    }
    let before = words.len();
    append_page_steps(words, opcode, destination, base, amount >> 12);
    let low = amount & IMMEDIATE_LIMIT;
    if low != 0 {
        let source = if words.len() == before {
            base
        } else {
            destination
        };
        words.push(step(opcode, false, low, destination, source));
    }
}

pub(crate) fn append_offset_step_bytes(
    bytes: &mut Vec<u8>,
    opcode: u32,
    destination: u8,
    base: u8,
    amount: u64,
) {
    if can_use_wide_offset(destination, base, amount) {
        push_wide_offset_bytes(bytes, opcode, destination, base, amount);
        return;
    }
    let before = bytes.len();
    append_page_step_bytes(bytes, opcode, destination, base, amount >> 12);
    let low = amount & IMMEDIATE_LIMIT;
    if low != 0 {
        let source = if bytes.len() == before {
            base
        } else {
            destination
        };
        bytes.extend_from_slice(&step(opcode, false, low, destination, source).to_le_bytes());
    }
}

// Unlike `append_offset_step_bytes` (which emits nothing for a zero stack
// adjustment), address formation must still copy `base` into `destination` via
// `add dst, base, #0` when `amount == 0`.
pub(crate) fn append_address_bytes(bytes: &mut Vec<u8>, destination: u8, base: u8, amount: u64) {
    let before = bytes.len();
    append_offset_step_bytes(bytes, ADD_IMMEDIATE, destination, base, amount);
    if bytes.len() == before {
        bytes.extend_from_slice(&step(ADD_IMMEDIATE, false, 0, destination, base).to_le_bytes());
    }
}

pub(crate) fn address_words(destination: u8, base: u8, amount: u64) -> Vec<u32> {
    let mut words = Vec::with_capacity(address_word_count_for(destination, base, amount) as usize);
    append_offset_steps(&mut words, ADD_IMMEDIATE, destination, base, amount);
    if words.is_empty() {
        words.push(step(ADD_IMMEDIATE, false, 0, destination, base));
    }
    words
}

// Compute `((sp + frame_offset + (alignment - 1)) & !(alignment - 1)) + member_offset`
// for over-aligned (> 16 B) frame slots. The `and` word encodes the contiguous
// high-bit mask `!(alignment - 1)` as a single 64-bit logical immediate.
pub(crate) fn aligned_frame_address_bytes(
    destination: u8,
    frame_offset: u32,
    alignment: u16,
    member_offset: u32,
) -> Option<Vec<u8>> {
    if alignment <= 16 || !alignment.is_power_of_two() || !frame_offset.is_multiple_of(16) {
        return None;
    }
    let shift = alignment.trailing_zeros();
    let rounded = u64::from(frame_offset) + u64::from(alignment - 1);
    let total_words = address_word_count_for(destination, 31, rounded)
        + 1
        + offset_step_word_count(u64::from(member_offset));
    let mut bytes = Vec::with_capacity((total_words as usize) * 4);
    append_address_bytes(&mut bytes, destination, 31, rounded);
    let and_word = 0x9240_0000
        | ((64 - shift) << 16)
        | ((63 - shift) << 10)
        | (u32::from(destination) << 5)
        | u32::from(destination);
    bytes.extend_from_slice(&and_word.to_le_bytes());
    append_offset_step_bytes(
        &mut bytes,
        ADD_IMMEDIATE,
        destination,
        destination,
        u64::from(member_offset),
    );
    Some(bytes)
}

#[cfg(test)]
use target_aarch64::form_effects::{
    MAX_ADDRESS_BYTES, MAX_FPCR_SEQUENCE_BYTES, MAX_STORE64_BYTES, address_word_count,
    non_aliasing_address_word_count,
};

#[cfg(test)]
use target_aarch64::inspection::decode_address_words;

#[cfg(test)]
mod tests {
    use super::{
        ADD_EXTENDED_UXTX, ADD_IMMEDIATE, MAX_ADDRESS_BYTES, MAX_FPCR_SEQUENCE_BYTES,
        MAX_STORE64_BYTES, MOVK_X_LSL16, MOVZ_X, MOVZ_X_LSL16, SUBTRACT_IMMEDIATE,
        address_word_count, address_word_count_for, address_words, append_offset_steps,
        append_page_steps, decode_address_words, non_aliasing_address_word_count, step,
    };

    #[test]
    fn short_offsets_keep_the_one_and_two_word_forms() {
        assert_eq!(address_words(9, 31, 0), vec![0x9100_03e9]);
        assert_eq!(address_words(9, 31, 17), vec![0x9100_47e9]);
        assert_eq!(address_words(9, 31, 4096), vec![0x9140_07e9]);
        assert_eq!(address_words(9, 31, 4192), vec![0x9140_07e9, 0x9101_8129]);
        assert_eq!(
            address_words(9, 31, 16_777_215),
            vec![0x917f_ffe9, 0x913f_fd29]
        );
    }

    #[test]
    fn offsets_past_sixteen_mebibytes_use_mov_and_extended_add_when_non_aliasing() {
        // 0x01ff_ffff: movz x3, #0xffff; movk x3, #0x01ff, lsl #16; add x3, x7, x3, uxtx
        let words = address_words(3, 7, 33_554_431);
        assert_eq!(
            words,
            vec![
                MOVZ_X | (0xffff << 5) | 3,
                MOVK_X_LSL16 | (0x01ff << 5) | 3,
                ADD_EXTENDED_UXTX | (3 << 16) | (7 << 5) | 3,
            ]
        );
        assert_eq!(words.len() as u64, address_word_count_for(3, 7, 33_554_431));
        assert_eq!(decode_address_words(&words, 3, 7), Some(33_554_431));

        // 0x1200_0000 (~288 MiB): 2 words instead of 19 chained page-step adds.
        let aligned = address_words(3, 31, 0x1200_0000);
        assert_eq!(
            aligned,
            vec![
                MOVZ_X_LSL16 | (0x1200 << 5) | 3,
                ADD_EXTENDED_UXTX | (3 << 16) | (31 << 5) | 3,
            ]
        );
        assert_eq!(decode_address_words(&aligned, 3, 31), Some(0x1200_0000));

        let mut paged = Vec::new();
        append_page_steps(&mut paged, ADD_IMMEDIATE, 3, 31, 0x0001_2000);
        assert_eq!(paged, aligned);

        let mut sub_words = Vec::new();
        append_offset_steps(&mut sub_words, SUBTRACT_IMMEDIATE, 4, 31, 0x1200_0010);
        assert_eq!(sub_words.len(), 3);
        assert_eq!(sub_words[2], 0xcb20_6000 | (4 << 16) | (31 << 5) | 4);

        // Aliased destination keeps scratch-free canonical page steps.
        let aliased = address_words(5, 5, 33_554_432);
        assert_eq!(aliased, vec![0x917f_fca5, 0x917f_fca5, 0x9140_08a5]);
        assert_eq!(aliased.len() as u64, address_word_count(33_554_432));
        assert_eq!(decode_address_words(&aliased, 5, 5), Some(33_554_432));
    }

    #[test]
    fn every_u32_offset_round_trips_within_the_declared_bound() {
        for offset in [
            0_u64,
            1,
            4095,
            4096,
            16_777_215,
            16_777_216,
            16_773_120,
            33_554_431,
            33_554_432,
            0x1200_0000,
            0x1200_0008,
            1 << 31,
            u64::from(u32::MAX),
        ] {
            let words = address_words(1, 31, offset);
            assert_eq!(
                words.len() as u64,
                non_aliasing_address_word_count(offset),
                "{offset}"
            );
            assert!(words.len() <= 3, "{offset}");
            assert!(
                words.len() * 4 <= usize::from(MAX_ADDRESS_BYTES),
                "{offset}"
            );
            assert_eq!(
                decode_address_words(&words, 1, 31),
                Some(offset),
                "{offset}"
            );
        }
        assert_eq!(MAX_ADDRESS_BYTES, 258 * 4);
        assert_eq!(MAX_STORE64_BYTES, 4 * 4);
        assert_eq!(MAX_FPCR_SEQUENCE_BYTES, 8 * 4);
    }

    #[test]
    fn decoding_rejects_noncanonical_splits_and_registers() {
        let aliased = address_words(5, 5, 33_554_431);
        let split = vec![
            step(ADD_IMMEDIATE, true, 4094, 5, 5),
            step(ADD_IMMEDIATE, true, 4095, 5, 5),
            step(ADD_IMMEDIATE, true, 2, 5, 5),
            aliased[3],
        ];
        assert_eq!(decode_address_words(&split, 5, 5), None);
        // Non-aliasing >= 16 MiB must reject the old page-step encoding.
        let legacy_non_aliasing = vec![
            step(ADD_IMMEDIATE, true, 4095, 3, 7),
            step(ADD_IMMEDIATE, true, 4095, 3, 3),
            step(ADD_IMMEDIATE, true, 2, 3, 3),
            step(ADD_IMMEDIATE, false, 4095, 3, 3),
        ];
        assert_eq!(decode_address_words(&legacy_non_aliasing, 3, 7), None);
        // Non-aliasing movz/movk must reject offsets < 16 MiB, zero low halfword,
        // and shifted-register `add` (which treats register 31 as XZR, not SP).
        let below_threshold = vec![
            MOVZ_X_LSL16 | (0x00ff << 5) | 3,
            ADD_EXTENDED_UXTX | (3 << 16) | (7 << 5) | 3,
        ];
        assert_eq!(decode_address_words(&below_threshold, 3, 7), None);
        let zero_low = vec![
            MOVZ_X | 3,
            MOVK_X_LSL16 | (0x0100 << 5) | 3,
            ADD_EXTENDED_UXTX | (3 << 16) | (7 << 5) | 3,
        ];
        assert_eq!(decode_address_words(&zero_low, 3, 7), None);
        let shifted_reg_add = vec![
            MOVZ_X_LSL16 | (0x0100 << 5) | 3,
            0x8b00_0000 | (3 << 16) | (31 << 5) | 3,
        ];
        assert_eq!(decode_address_words(&shifted_reg_add, 3, 31), None);
        let reordered = vec![
            step(ADD_IMMEDIATE, false, 4095, 3, 7),
            step(ADD_IMMEDIATE, true, 1, 3, 3),
        ];
        assert_eq!(decode_address_words(&reordered, 3, 7), None);
        let padded = vec![
            step(ADD_IMMEDIATE, true, 4095, 3, 7),
            step(ADD_IMMEDIATE, false, 0, 3, 3),
        ];
        assert_eq!(decode_address_words(&padded, 3, 7), None);
        let mut subtract = Vec::new();
        append_offset_steps(&mut subtract, SUBTRACT_IMMEDIATE, 3, 7, 17);
        assert_eq!(decode_address_words(&subtract, 3, 7), None);
        assert_eq!(decode_address_words(&[], 3, 7), None);
    }

    #[test]
    fn stack_adjustments_emit_nothing_for_zero_and_alias_sp() {
        let mut words = Vec::new();
        append_offset_steps(&mut words, SUBTRACT_IMMEDIATE, 31, 31, 0);
        assert!(words.is_empty());
        append_offset_steps(&mut words, ADD_IMMEDIATE, 31, 31, 33_554_448);
        assert_eq!(
            words,
            vec![0x917f_ffff, 0x917f_ffff, 0x9140_0bff, 0x9100_43ff]
        );
    }
}
