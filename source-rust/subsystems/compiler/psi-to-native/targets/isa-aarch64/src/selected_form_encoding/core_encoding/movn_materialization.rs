use super::super::enc;
use selected_instructions::instructions::{Aarch64Materialization, aarch64_materialization};

pub(crate) fn canonical_materialization_words(register: u8, value: u64) -> ([u32; 4], usize) {
    let mut output = [0u32; 4];
    let recipe = aarch64_materialization(value, register);
    match recipe {
        Aarch64Materialization::Logical { field, is_32_bit } => {
            let opcode = if is_32_bit { 0x3200_03e0 } else { 0xb200_03e0 };
            output[0] = opcode | (field << 10) | u32::from(register);
        }
        Aarch64Materialization::Invert32 {
            immediate,
            halfword,
        } => {
            output[0] = enc::movn(register, immediate, halfword) & !(1 << 31);
        }
        Aarch64Materialization::Wide { inverted, words } => {
            let default = if inverted { u16::MAX } else { 0 };
            let mut emitted = 0;
            for halfword in 0..4 {
                let chunk = (value >> (16 * halfword)) as u16;
                if chunk == default {
                    continue;
                }
                output[emitted] = if emitted > 0 {
                    enc::movk(register, chunk, halfword)
                } else if inverted {
                    enc::movn(register, !chunk, halfword)
                } else {
                    enc::movz(register, chunk, halfword)
                };
                emitted += 1;
            }
            if emitted == 0 {
                output[0] = if inverted {
                    enc::movn(register, 0, 0)
                } else {
                    enc::movz(register, 0, 0)
                };
                emitted = 1;
            }
            debug_assert_eq!(emitted, usize::from(words));
        }
    }
    (output, usize::from(recipe.word_count()))
}

pub(crate) fn append_canonical_materialization(words: &mut Vec<u32>, register: u8, value: u64) {
    let (materialization_words, word_count) = canonical_materialization_words(register, value);
    words.extend_from_slice(&materialization_words[..word_count]);
}
