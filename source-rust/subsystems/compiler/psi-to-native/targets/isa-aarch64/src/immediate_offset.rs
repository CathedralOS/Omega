/*
We realize unsigned 32-bit byte offsets on AArch64 as canonical sequences of
64-bit `add`/`sub` immediate instructions (`address_words`,
`aligned_frame_address_words`, and `decode_address_words`). Offsets beyond one
shifted-plus-unshifted 12-bit pair (16 MiB - 1) step in full 4095-page increments
before the partial page and byte remainder, requiring no scratch register and
decoding uniquely.
*/

pub(crate) const ADD_IMMEDIATE: u32 = 0x9100_0000;
pub(crate) const SUBTRACT_IMMEDIATE: u32 = 0xd100_0000;
const SHIFT_TWELVE: u32 = 1 << 22;
const IMMEDIATE_LIMIT: u64 = 4095;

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

pub(crate) fn append_address_bytes(bytes: &mut Vec<u8>, destination: u8, base: u8, amount: u64) {
    let before = bytes.len();
    append_offset_step_bytes(bytes, ADD_IMMEDIATE, destination, base, amount);
    if bytes.len() == before {
        bytes.extend_from_slice(&step(ADD_IMMEDIATE, false, 0, destination, base).to_le_bytes());
    }
}

pub(crate) fn address_words(destination: u8, base: u8, amount: u64) -> Vec<u32> {
    let mut words = Vec::with_capacity(address_word_count(amount) as usize);
    append_offset_steps(&mut words, ADD_IMMEDIATE, destination, base, amount);
    if words.is_empty() {
        words.push(step(ADD_IMMEDIATE, false, 0, destination, base));
    }
    words
}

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
    let total_words =
        address_word_count(rounded) + 1 + offset_step_word_count(u64::from(member_offset));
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

pub(crate) fn aligned_frame_address_words(
    destination: u8,
    frame_offset: u32,
    alignment: u16,
    member_offset: u32,
) -> Option<Vec<u32>> {
    if alignment <= 16 || !alignment.is_power_of_two() || !frame_offset.is_multiple_of(16) {
        return None;
    }
    let shift = alignment.trailing_zeros();
    let rounded = u64::from(frame_offset) + u64::from(alignment - 1);
    let total_words =
        address_word_count(rounded) + 1 + offset_step_word_count(u64::from(member_offset));
    let mut words = Vec::with_capacity(total_words as usize);
    append_offset_steps(&mut words, ADD_IMMEDIATE, destination, 31, rounded);
    if words.is_empty() {
        words.push(step(ADD_IMMEDIATE, false, 0, destination, 31));
    }
    words.push(
        0x9240_0000
            | ((64 - shift) << 16)
            | ((63 - shift) << 10)
            | (u32::from(destination) << 5)
            | u32::from(destination),
    );
    append_offset_steps(
        &mut words,
        ADD_IMMEDIATE,
        destination,
        destination,
        u64::from(member_offset),
    );
    Some(words)
}

pub(crate) use target_aarch64::form_effects::address_word_count;

#[cfg(test)]
use target_aarch64::form_effects::MAX_ADDRESS_BYTES;

#[cfg(test)]
use target_aarch64::inspection::decode_address_words;

#[cfg(test)]
mod tests {
    use super::{
        ADD_IMMEDIATE, MAX_ADDRESS_BYTES, SUBTRACT_IMMEDIATE, address_word_count, address_words,
        append_offset_steps, decode_address_words, step,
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
    fn offsets_past_sixteen_mebibytes_continue_with_page_steps() {
        let words = address_words(3, 7, 33_554_431);
        assert_eq!(
            words,
            vec![0x917f_fce3, 0x917f_fc63, 0x9140_0463, 0x913f_fc63]
        );
        assert_eq!(words.len() as u64, address_word_count(33_554_431));
        assert_eq!(decode_address_words(&words, 3, 7), Some(33_554_431));
        let aliased = address_words(5, 5, 33_554_432);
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
            33_554_432,
            1 << 31,
            u64::from(u32::MAX),
        ] {
            let words = address_words(1, 31, offset);
            assert_eq!(words.len() as u64, address_word_count(offset), "{offset}");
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
    }

    #[test]
    fn decoding_rejects_noncanonical_splits_and_registers() {
        let words = address_words(3, 7, 33_554_431);
        let split = vec![
            step(ADD_IMMEDIATE, true, 4094, 3, 7),
            step(ADD_IMMEDIATE, true, 4095, 3, 3),
            step(ADD_IMMEDIATE, true, 2, 3, 3),
            words[3],
        ];
        assert_eq!(decode_address_words(&split, 3, 7), None);
        let mut reread = words.clone();
        reread[1] = step(ADD_IMMEDIATE, true, 4095, 3, 7);
        assert_eq!(decode_address_words(&reread, 3, 7), None);
        let reordered = vec![
            step(ADD_IMMEDIATE, false, 4095, 3, 7),
            step(ADD_IMMEDIATE, true, 1, 3, 3),
        ];
        assert_eq!(decode_address_words(&reordered, 3, 7), None);
        let padded = vec![words[0], step(ADD_IMMEDIATE, false, 0, 3, 3)];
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
