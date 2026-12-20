//! Post-allocation specialization of the canonical forward copy and zero loops.
//! Reuse their memory instructions, including the exact byte tail and YMM0 setup.

use super::{
    Family, MachineAlternativeKey, append_self_clear, copy_bytes, modrm, rex64, zero_bytes,
};

#[cfg(test)]
mod tests;

/// Replace a complete vector loop only when the incoming value of its count
/// register is known. Recover candidate operands from the fixed encodings,
/// then verify every byte against the ISA encoder. On success return the
/// preserved count register so a subsequent loop can reuse the same fact.
pub fn specialize_x86_64_vector_byte_loop(
    alternative: MachineAlternativeKey,
    bytes: &mut Vec<u8>,
    constants: &[Option<u64>; 16],
) -> Option<usize> {
    if alternative.variant != 0 {
        return None;
    }
    let register = |prefix: u8, operand: u8| ((prefix & 4) << 1) | ((operand >> 3) & 7);
    let vector_base = |prefix: u8, sib: u8| ((!prefix & 0x20) >> 2) | (sib & 7);
    if alternative.family == Family::VectorCopyBytes && bytes.len() == 94 {
        let source = vector_base(bytes[12], bytes[16]);
        let destination = vector_base(bytes[19], bytes[23]);
        let count = register(bytes[6], bytes[8]);
        let cursor = ((bytes[0] & 1) << 3) | (bytes[1] & 7);
        let temporary = register(bytes[45], bytes[47]);
        let operands = [source, destination, count, cursor, temporary];
        if operands.contains(&4)
            || operands[..3].contains(&cursor)
            || operands[..4].contains(&temporary)
        {
            return None;
        }
        let canonical = copy_bytes::encode_bytes(operands);
        if bytes.as_slice() != canonical {
            return None;
        }
        return VectorLoop {
            cursor,
            count,
            setup: &[],
            vectors: &canonical[11..25],
            words: &canonical[45..55],
            byte_loop: &canonical[75..],
        }
        .specialize(bytes, constants);
    }
    if alternative.family == Family::VectorZeroBytes && bytes.len() == 85 {
        let destination = vector_base(bytes[16], bytes[20]);
        let count = register(bytes[10], bytes[12]);
        let cursor = ((bytes[4] & 1) << 3) | (bytes[5] & 7);
        let operands = [destination, count, cursor];
        if operands.contains(&4) || operands[..2].contains(&cursor) {
            return None;
        }
        let canonical = zero_bytes::encode_bytes(operands);
        if bytes.as_slice() != canonical {
            return None;
        }
        return VectorLoop {
            cursor,
            count,
            setup: &canonical[..4],
            vectors: &canonical[15..22],
            words: &canonical[42..51],
            byte_loop: &canonical[71..],
        }
        .specialize(bytes, constants);
    }
    None
}

struct VectorLoop<'a> {
    cursor: u8,
    count: u8,
    setup: &'a [u8],
    vectors: &'a [u8],
    words: &'a [u8],
    byte_loop: &'a [u8],
}

impl VectorLoop<'_> {
    fn specialize(&self, bytes: &mut Vec<u8>, constants: &[Option<u64>; 16]) -> Option<usize> {
        // CMP r64, imm32 sign extends. This bound also proves every cursor
        // increment fits in u64, so neither stride needs a carry branch.
        let count_index = usize::from(self.count);
        let length @ 32..=0x7fff_ffff = constants[count_index]? else {
            return None;
        };
        let length = length as u32;
        let vector_end = length & !31;
        let word_bytes = (length & 24) as u8;
        let has_bytes = length & 7 != 0;
        let cursor = self.cursor;
        let compare = [
            rex64(self.count, 0, cursor),
            0x39,
            modrm(3, self.count, cursor),
        ];

        // Choose an exact divisor so the last iteration has no extra lanes.
        // Reserve space for XOR, the loop latch and the complete scalar tail.
        let tail_size = usize::from(word_bytes / 8) * self.words.len()
            + if word_bytes != 0 { 4 } else { 0 }
            + if has_bytes {
                self.byte_loop.len()
            } else if word_bytes != 0 {
                3
            } else {
                0
            };
        let unroll = (1..=4u8).rev().find(|&lanes| {
            vector_end.is_multiple_of(32 * u32::from(lanes))
                && self.setup.len()
                    + 3
                    + usize::from(lanes) * self.vectors.len()
                    + 4
                    + 7
                    + 2
                    + tail_size
                    < bytes.len()
        })?;
        let stride = 32 * unroll;
        bytes.clear();
        bytes.extend_from_slice(self.setup);
        append_self_clear(bytes, cursor);
        let loop_start = bytes.len();
        // Keep each load immediately paired with its store, even for overlap.
        for offset in (0..stride).step_by(32) {
            for instruction in self.vectors.as_chunks::<7>().0 {
                bytes.extend_from_slice(&instruction[..6]);
                bytes.push(offset);
            }
        }
        // SUB -128 encodes the fourth lane's stride with a signed imm8.
        let operation = if stride == 128 { 5 } else { 0 };
        bytes.extend([
            rex64(0, 0, cursor),
            0x83,
            modrm(3, operation, cursor),
            stride,
        ]);
        let repeat = vector_end > u32::from(stride);
        if vector_end == length {
            bytes.extend(compare);
        } else if repeat {
            bytes.extend([rex64(0, 0, cursor), 0x81, modrm(3, 7, cursor)]);
            bytes.extend(vector_end.to_le_bytes());
        }
        if repeat {
            let distance = bytes.len() + 2 - loop_start;
            bytes.extend([0x72, (-(distance as i8)) as u8]);
        }
        // Both word forms have a disp8 at byte 4. The ten-byte copy
        // additionally has a store displacement at byte 9.
        for offset in (0..word_bytes).step_by(8) {
            let start = bytes.len();
            bytes.extend_from_slice(self.words);
            bytes[start + 4] = offset;
            if self.words.len() == 10 {
                bytes[start + 9] = offset;
            }
        }
        if word_bytes != 0 {
            bytes.extend([rex64(0, 0, cursor), 0x83, modrm(3, 0, cursor), word_bytes]);
            if !has_bytes {
                bytes.extend(compare);
            }
        }
        if has_bytes {
            bytes.extend_from_slice(self.byte_loop);
        }
        // All paths finish with the original CMP cursor, count at equality.
        Some(count_index)
    }
}
