//! Post-allocation specialization of the canonical forward copy and zero loops.
//! Reuse their memory instructions, including the exact byte tail and YMM0 setup.

use super::{
    Family, MachineAlternativeKey, append_self_clear, copy_bytes, modrm, rex, rex64, zero_bytes,
};

#[cfg(test)]
mod tests;

/// Outcome of verifying (and optionally specializing) a canonical x86-64
/// `VectorCopyBytes` (94 B), `VectorZeroBytes` (85 B), or scalar `ZeroBytes`
/// (54 B) sequence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct X86ByteLoopResult {
    /// `true` when `bytes` was rewritten to a strictly shorter sequence.
    pub changed: bool,
    /// Bitmask of GPRs (`0..=15`) written by the resulting sequence.
    pub clobbered_gpr_mask: u16,
    /// `Some(count)` only when `changed` is `true` and the specialized sequence
    /// no longer reads the incoming `count` register; `None` otherwise.
    pub count_gpr_eliminated: Option<u8>,
}

fn emit_x86_addr(output_bytes: &mut Vec<u8>, register_field: u8, base: u8, offset: u8) {
    output_bytes.push(modrm(1, register_field, base));
    if (base & 7) == 4 {
        output_bytes.push(0x24);
    }
    output_bytes.push(offset);
}

fn emit_store_zero_reg(
    output_bytes: &mut Vec<u8>,
    size: u8,
    zero_register: u8,
    destination: u8,
    offset: u8,
) {
    match size {
        8 => {
            output_bytes.extend([rex64(zero_register, 0, destination), 0x89]);
            emit_x86_addr(output_bytes, zero_register, destination, offset);
        }
        4 => {
            let prefix = rex(false, zero_register, 0, destination);
            if prefix != 0 {
                output_bytes.push(prefix);
            }
            output_bytes.push(0x89);
            emit_x86_addr(output_bytes, zero_register, destination, offset);
        }
        2 => {
            output_bytes.push(0x66);
            let prefix = rex(false, zero_register, 0, destination);
            if prefix != 0 {
                output_bytes.push(prefix);
            }
            output_bytes.push(0x89);
            emit_x86_addr(output_bytes, zero_register, destination, offset);
        }
        1 => {
            let prefix = rex(false, zero_register, 0, destination);
            if prefix != 0 {
                output_bytes.push(prefix);
            } else if zero_register >= 4 {
                output_bytes.push(0x40);
            }
            output_bytes.push(0x88);
            emit_x86_addr(output_bytes, zero_register, destination, offset);
        }
        _ => unreachable!(),
    }
}

fn specialize_scalar_zero_bytes(
    bytes: &mut Vec<u8>,
    constants: &[Option<u64>; 16],
) -> Option<X86ByteLoopResult> {
    if bytes.len() != 54 {
        return None;
    }
    let register = |prefix: u8, operand: u8| ((prefix & 4) << 1) | ((operand >> 3) & 7);
    let cursor = ((bytes[0] & 1) << 3) | (bytes[1] & 7);
    let count = register(bytes[6], bytes[8]);
    let destination = ((bytes[11] & 1) << 3) | (bytes[14] & 7);
    let operands = [destination, count, cursor];
    if operands.contains(&4) || operands[..2].contains(&cursor) {
        return None;
    }
    let canonical = zero_bytes::encode_scalar_bytes(operands);
    if bytes.as_slice() != canonical {
        return None;
    }
    let canonical_clobber = 1u16 << cursor;
    let Some(length) = constants[usize::from(count)] else {
        return Some(X86ByteLoopResult {
            changed: false,
            clobbered_gpr_mask: canonical_clobber,
            count_gpr_eliminated: None,
        });
    };
    if length == 0 {
        bytes.clear();
        return Some(X86ByteLoopResult {
            changed: true,
            clobbered_gpr_mask: 0,
            count_gpr_eliminated: Some(count),
        });
    }
    let mut out = Vec::with_capacity(48);
    if length <= 80 {
        append_self_clear(&mut out, cursor);
        let mut offset = 0u8;
        let mut left = length as u8;
        while left >= 8 {
            emit_store_zero_reg(&mut out, 8, cursor, destination, offset);
            offset += 8;
            left -= 8;
        }
        if left >= 4 {
            emit_store_zero_reg(&mut out, 4, cursor, destination, offset);
            offset += 4;
            left -= 4;
        }
        if left >= 2 {
            emit_store_zero_reg(&mut out, 2, cursor, destination, offset);
            offset += 2;
            left -= 2;
        }
        if left >= 1 {
            emit_store_zero_reg(&mut out, 1, cursor, destination, offset);
        }
    } else if length <= 0x7fff_ffff {
        let len_u32 = length as u32;
        let full_bytes = len_u32 & !7;
        let remainder = (len_u32 & 7) as u8;
        let sib = ((cursor & 7) << 3) | (destination & 7);
        append_self_clear(&mut out, cursor);
        let loop_start = out.len();
        // mov QWORD PTR [destination + cursor + 0], 0
        out.extend([
            rex64(0, cursor, destination),
            0xc7,
            modrm(1, 0, 4),
            sib,
            0,
            0,
            0,
            0,
            0,
        ]);
        // add cursor, 8
        out.extend([rex64(0, 0, cursor), 0x83, modrm(3, 0, cursor), 8]);
        // cmp cursor, full_bytes
        out.extend([rex64(0, 0, cursor), 0x81, modrm(3, 7, cursor)]);
        out.extend(full_bytes.to_le_bytes());
        // jb loop_start
        let distance = out.len() + 2 - loop_start;
        out.extend([0x72, (-(distance as i8)) as u8]);
        // Exact straight-line tail using imm 0 at [destination + cursor + offset] (0..=6)
        let mut offset = 0u8;
        let mut left = remainder;
        if left >= 4 {
            let prefix = rex(false, 0, cursor, destination);
            if prefix != 0 {
                out.push(prefix);
            }
            out.extend([0xc7, modrm(1, 0, 4), sib, offset, 0, 0, 0, 0]);
            offset += 4;
            left -= 4;
        }
        if left >= 2 {
            out.push(0x66);
            let prefix = rex(false, 0, cursor, destination);
            if prefix != 0 {
                out.push(prefix);
            }
            out.extend([0xc7, modrm(1, 0, 4), sib, offset, 0, 0]);
            offset += 2;
            left -= 2;
        }
        if left >= 1 {
            let prefix = rex(false, 0, cursor, destination);
            if prefix != 0 {
                out.push(prefix);
            }
            out.extend([0xc6, modrm(1, 0, 4), sib, offset, 0]);
        }
    } else {
        return Some(X86ByteLoopResult {
            changed: false,
            clobbered_gpr_mask: canonical_clobber,
            count_gpr_eliminated: None,
        });
    }
    if out.len() >= bytes.len() {
        return Some(X86ByteLoopResult {
            changed: false,
            clobbered_gpr_mask: canonical_clobber,
            count_gpr_eliminated: None,
        });
    }
    *bytes = out;
    Some(X86ByteLoopResult {
        changed: true,
        clobbered_gpr_mask: canonical_clobber,
        count_gpr_eliminated: Some(count),
    })
}

/// Replace a canonical x86-64 `VectorCopyBytes` (94 B), `VectorZeroBytes`
/// (85 B), or scalar `ZeroBytes` (54 B) sequence when its count register holds
/// a known constant. Always returns the exact GPR clobber mask on canonical
/// match so callers preserve unrelated constants even for dynamic counts.
pub fn specialize_x86_64_vector_byte_loop(
    alternative: MachineAlternativeKey,
    bytes: &mut Vec<u8>,
    constants: &[Option<u64>; 16],
) -> Option<X86ByteLoopResult> {
    if alternative.variant != 0 {
        return None;
    }
    if alternative.family == Family::ZeroBytes {
        return specialize_scalar_zero_bytes(bytes, constants);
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
        let clobber = (1u16 << cursor) | (1u16 << temporary);
        let specialized = VectorLoop {
            cursor,
            count,
            setup: &[],
            vectors: &canonical[11..25],
            words: &canonical[45..55],
            byte_loop: &canonical[75..],
        }
        .specialize(bytes, constants);
        let count_eliminated = specialized.is_some()
            && constants[usize::from(count)].is_some_and(|length| length < 32);
        return Some(X86ByteLoopResult {
            changed: specialized.is_some(),
            clobbered_gpr_mask: if specialized.is_some() && bytes.is_empty() {
                0
            } else {
                clobber
            },
            count_gpr_eliminated: count_eliminated.then_some(count),
        });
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
        let clobber = 1u16 << cursor;
        let specialized = VectorLoop {
            cursor,
            count,
            setup: &canonical[..4],
            vectors: &canonical[15..22],
            words: &canonical[42..51],
            byte_loop: &canonical[71..],
        }
        .specialize(bytes, constants);
        return Some(X86ByteLoopResult {
            changed: specialized.is_some(),
            clobbered_gpr_mask: clobber,
            count_gpr_eliminated: None,
        });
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
        let length = constants[count_index]?;
        if length < 32 && self.setup.is_empty() && self.words.len() == 10 {
            return self.specialize_small_copy(bytes, length as u8, count_index);
        }
        let 32..=0x7fff_ffff = length else {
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

    /// Straight-line `0..=31`-byte copy for `VectorCopyBytes`, avoiding the
    /// 94-byte runtime-count loop. Encodes SIB `0x24` when `src`/`dst` is `r12`,
    /// and loads all registers (`xmm0`, `tmp`, `cursor`) before storing so
    /// arbitrary overlaps in `0..=31` copy cleanly.
    fn specialize_small_copy(
        &self,
        bytes: &mut Vec<u8>,
        length: u8,
        count_index: usize,
    ) -> Option<usize> {
        if length == 0 {
            bytes.clear();
            return Some(count_index);
        }
        let vector_base = |prefix: u8, sib: u8| ((!prefix & 0x20) >> 2) | (sib & 7);
        let source = vector_base(self.vectors[1], self.vectors[5]);
        let destination = vector_base(self.vectors[8], self.vectors[12]);
        let scratch = ((self.words[0] & 4) << 1) | ((self.words[2] >> 3) & 7);
        let cursor = self.cursor;
        let emit_addr = |out: &mut Vec<u8>, reg_field: u8, base: u8, byte_offset: u8| {
            out.push(modrm(1, reg_field, base));
            if (base & 7) == 4 {
                out.push(0x24);
            }
            out.push(byte_offset);
        };
        let emit_vmovdqu_xmm0 = |out: &mut Vec<u8>, is_store: bool, base: u8, byte_offset: u8| {
            let b_inv = if (base & 8) != 0 { 0x00 } else { 0x20 };
            out.extend([0xc4, 0xc1 | b_inv, 0x7a, if is_store { 0x7f } else { 0x6f }]);
            emit_addr(out, 0, base, byte_offset);
        };
        let emit_gpr_load =
            |out: &mut Vec<u8>, size: u8, reg: u8, base: u8, byte_offset: u8| match size {
                8 => {
                    out.extend([rex64(reg, 0, base), 0x8b]);
                    emit_addr(out, reg, base, byte_offset);
                }
                4 => {
                    let prefix = rex(false, reg, 0, base);
                    if prefix != 0 {
                        out.push(prefix);
                    }
                    out.push(0x8b);
                    emit_addr(out, reg, base, byte_offset);
                }
                2 => {
                    out.push(0x66);
                    let prefix = rex(false, reg, 0, base);
                    if prefix != 0 {
                        out.push(prefix);
                    }
                    out.push(0x8b);
                    emit_addr(out, reg, base, byte_offset);
                }
                1 => {
                    let prefix = rex(false, reg, 0, base);
                    if prefix != 0 {
                        out.push(prefix);
                    }
                    out.extend([0x0f, 0xb6]);
                    emit_addr(out, reg, base, byte_offset);
                }
                _ => unreachable!(),
            };
        let emit_gpr_store =
            |out: &mut Vec<u8>, size: u8, reg: u8, base: u8, byte_offset: u8| match size {
                8 => {
                    out.extend([rex64(reg, 0, base), 0x89]);
                    emit_addr(out, reg, base, byte_offset);
                }
                4 => {
                    let prefix = rex(false, reg, 0, base);
                    if prefix != 0 {
                        out.push(prefix);
                    }
                    out.push(0x89);
                    emit_addr(out, reg, base, byte_offset);
                }
                2 => {
                    out.push(0x66);
                    let prefix = rex(false, reg, 0, base);
                    if prefix != 0 {
                        out.push(prefix);
                    }
                    out.push(0x89);
                    emit_addr(out, reg, base, byte_offset);
                }
                1 => {
                    let prefix = rex(false, reg, 0, base);
                    if prefix != 0 {
                        out.push(prefix);
                    }
                    out.push(0x88);
                    emit_addr(out, reg, base, byte_offset);
                }
                _ => unreachable!(),
            };
        let mut out = Vec::with_capacity(40);
        let mut offset = 0u8;
        let mut left = length;
        let has_16 = left >= 16;
        if has_16 {
            emit_vmovdqu_xmm0(&mut out, false, source, 0);
            offset = 16;
            left -= 16;
        }
        // Cover remaining `0..=15` bytes with at most 2 overlapping GPR loads/stores.
        let plan: [(u8, u8, u8); 2] = match left {
            0 => [(0, 0, 0), (0, 0, 0)],
            1 => [(1, scratch, offset), (0, 0, 0)],
            2 => [(2, scratch, offset), (0, 0, 0)],
            3 => [(2, scratch, offset), (1, cursor, offset + 2)],
            4 => [(4, scratch, offset), (0, 0, 0)],
            5..=7 => [(4, scratch, offset), (4, cursor, offset + left - 4)],
            8 => [(8, scratch, offset), (0, 0, 0)],
            9..=15 => [(8, scratch, offset), (8, cursor, offset + left - 8)],
            _ => unreachable!(),
        };
        for &(size, reg, byte_offset) in &plan {
            if size != 0 {
                emit_gpr_load(&mut out, size, reg, source, byte_offset);
            }
        }
        if has_16 {
            emit_vmovdqu_xmm0(&mut out, true, destination, 0);
        }
        for &(size, reg, byte_offset) in &plan {
            if size != 0 {
                emit_gpr_store(&mut out, size, reg, destination, byte_offset);
            }
        }
        if out.len() >= bytes.len() {
            return None;
        }
        *bytes = out;
        Some(count_index)
    }
}
