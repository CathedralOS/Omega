// Canonical 1-to-4-word AArch64 64-bit integer constant materialization using
// the minimal recipe chosen by `selected_instructions::instructions::aarch64_materialization`.

use super::super::enc;
use selected_instructions::instructions::{Aarch64Materialization, aarch64_materialization};

pub(crate) fn canonical_materialization_words(register: u8, value: u64) -> ([u32; 4], usize) {
    let mut output = [0u32; 4];
    let recipe = aarch64_materialization(value, register);
    let patches = match recipe {
        // Logical immediate: `orr Rd/Wd, xzr/wzr, #imm` (`0xb200_03e0` / `0x3200_03e0`),
        // followed by `movk` for any halfwords flagged in `patches`.
        Aarch64Materialization::Logical {
            field,
            is_32_bit,
            patches,
        } => {
            let opcode = if is_32_bit { 0x3200_03e0 } else { 0xb200_03e0 };
            output[0] = opcode | (field << 10) | u32::from(register);
            patches
        }
        // Clearing bit 31 turns 64-bit `movn Xd` into 32-bit `movn Wd`, which
        // zero-extends the inverted 32-bit immediate into the upper 32 bits of `Xd`.
        Aarch64Materialization::Invert32 {
            immediate,
            halfword,
            patches,
        } => {
            output[0] = enc::movn(register, immediate, halfword) & !(1 << 31);
            patches
        }
        // Wide recipe: `movz` (default 0x0000) or `movn` (default 0xffff) for
        // the first non-default halfword, then `movk` for each remaining one.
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
            return (output, emitted);
        }
    };
    let mut emitted = 1;
    for halfword in 0..4 {
        if patches & (1 << halfword) != 0 {
            output[emitted] = enc::movk(register, (value >> (16 * halfword)) as u16, halfword);
            emitted += 1;
        }
    }
    debug_assert_eq!(emitted, usize::from(recipe.word_count()));
    (output, emitted)
}

pub(crate) fn append_canonical_materialization(words: &mut Vec<u32>, register: u8, value: u64) {
    let (materialization_words, word_count) = canonical_materialization_words(register, value);
    words.extend_from_slice(&materialization_words[..word_count]);
}
