//! Post-allocation specialization of the canonical AArch64 NEON
//! `VectorCopyBytes` sequence when the incoming count register is a known
//! constant.
//!
//! Replaces the 176-byte (44-instruction) runtime-count loop and its four
//! dead tail checks with:
//! - 0 bytes when `count == 0`.
//! - Straight-line `ldp q / stp q` (+ overlap-safe tail loads before stores)
//!   when `1 <= count <= 256` (e.g. `64 B` -> 16 B / 4 insns, `72 B` / `80 B`
//!   -> 24 B / 6 insns, `136 B` / `160 B` -> 40 B / 10 insns, `152 B` ->
//!   48 B / 12 insns). Zero branches, zero loop counter, zero `nzcv` writes.
//! - A tight 64-byte `q0..q3` loop (10 or 12 insns) plus exact constant tail
//!   when `count > 256`, dropping every dead `check32`/`check16`/`check8`/
//!   `byte_loop` branch.
//!
//! Preserves `source`, `destination`, and `count`, and only writes a subset of
//! the canonical instruction's declared clobbers (`cursor`, `scratch`, `nzcv`,
//! `q0..q3`).

use super::byte_sequences::{
    encode_vector_copy_bytes_words, encode_zero_bytes_words, ldp_q_imm, stp_q_imm,
};
use crate::selected_form_encoding::enc;
use selected_instructions::{MachineAlternativeFamily as Family, MachineAlternativeKey};

const STRAIGHT_LINE_LIMIT: u64 = 256;

#[inline]
const fn uoff(base: u32, rt: u8, rn: u8, byte_offset: u32, scale: u32) -> u32 {
    base | ((byte_offset / scale) << 10) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn ur_off(base: u32, rt: u8, rn: u8, offset: u32) -> u32 {
    base | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn ldst_off(uoff_base: u32, ur_base: u32, scale: u32, rt: u8, rn: u8, offset: u32) -> u32 {
    if offset.is_multiple_of(scale) {
        uoff(uoff_base, rt, rn, offset, scale)
    } else {
        ur_off(ur_base, rt, rn, offset)
    }
}

#[inline]
const fn read_le_u32(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes([
        bytes[offset],
        bytes[offset + 1],
        bytes[offset + 2],
        bytes[offset + 3],
    ])
}

/// Emit an overlap-safe tail copy of `remaining` (`1..=63`) bytes starting at
/// `base_offset` (`<= 255`), loading every register before issuing any store.
/// Uses `q0..q2`, `scratch`, and `cursor`.
fn emit_straight_line_tail(
    words: &mut Vec<u32>,
    source: u8,
    destination: u8,
    cursor: u8,
    scratch: u8,
    base_offset: u32,
    remaining: u32,
) {
    assert!((1..=63).contains(&remaining));
    // First load all 16-byte / 32-byte chunks into q0..q2.
    let mut offset = base_offset;
    let mut left = remaining;
    let has_32 = left >= 32;
    let off_32 = offset;
    if has_32 {
        words.push(ldp_q_imm(0, 1, source, offset / 16));
        offset += 32;
        left -= 32;
    }
    let has_16 = left >= 16;
    let off_16 = offset;
    let q_16 = if has_32 { 2 } else { 0 };
    if has_16 {
        words.push(ldst_off(0x3dc0_0000, 0x3cc0_0000, 16, q_16, source, offset));
        offset += 16;
        left -= 16;
    }
    // Load remaining `0..=15` bytes using `scratch` (and `cursor` if needed).
    // Two overlapping loads cover every length `9..=15` and `5..=7` cleanly.
    let mut gpr_stores = [None, None];
    let mut store_count = 0usize;
    let mut push_gpr =
        |load_u: u32, load_ur: u32, store_u: u32, store_ur: u32, scale: u32, reg: u8, off: u32| {
            words.push(ldst_off(load_u, load_ur, scale, reg, source, off));
            gpr_stores[store_count] =
                Some(ldst_off(store_u, store_ur, scale, reg, destination, off));
            store_count += 1;
        };
    if left == 1 {
        push_gpr(
            0x3940_0000,
            0x3840_0000,
            0x3900_0000,
            0x3800_0000,
            1,
            scratch,
            offset,
        );
    } else if left == 2 || left == 3 {
        push_gpr(
            0x7940_0000,
            0x7840_0000,
            0x7900_0000,
            0x7800_0000,
            2,
            scratch,
            offset,
        );
        if left == 3 {
            words.push(ur_off(0x3840_0000, cursor, source, offset + 2));
            gpr_stores[store_count] = Some(ur_off(0x3800_0000, cursor, destination, offset + 2));
        }
    } else if (4..=7).contains(&left) {
        push_gpr(
            0xb940_0000,
            0xb840_0000,
            0xb900_0000,
            0xb800_0000,
            4,
            scratch,
            offset,
        );
        if left > 4 {
            push_gpr(
                0xb940_0000,
                0xb840_0000,
                0xb900_0000,
                0xb800_0000,
                4,
                cursor,
                offset + left - 4,
            );
        }
    } else if (8..=15).contains(&left) {
        push_gpr(
            0xf940_0000,
            0xf840_0000,
            0xf900_0000,
            0xf800_0000,
            8,
            scratch,
            offset,
        );
        if left > 8 {
            push_gpr(
                0xf940_0000,
                0xf840_0000,
                0xf900_0000,
                0xf800_0000,
                8,
                cursor,
                offset + left - 8,
            );
        }
    }
    // Store every loaded register back in exact order.
    if has_32 {
        words.push(stp_q_imm(0, 1, destination, off_32 / 16));
    }
    if has_16 {
        words.push(ldst_off(
            0x3d80_0000,
            0x3c80_0000,
            16,
            q_16,
            destination,
            off_16,
        ));
    }
    for store in gpr_stores.into_iter().flatten() {
        words.push(store);
    }
}

/// Emit the exact-tail loop + remaining `0..=63` bytes for `length > 256`.
/// Uses only `q0..q3`, `cursor`, `scratch`, and `nzcv`; preserves `source`,
/// `destination`, and `count`.
fn emit_loop_with_exact_tail(
    words: &mut Vec<u32>,
    source: u8,
    destination: u8,
    count: u8,
    cursor: u8,
    scratch: u8,
    length: u64,
) {
    let full_bytes = length & !63;
    let remaining = (length & 63) as u32;
    if full_bytes <= 4095 {
        // 10-instruction tight loop (40 B): zero wrap branch because `full_bytes <= 4095`.
        words.extend([
            enc::movz(cursor, 0, 0),                             // 0
            enc::rrr(0x8b00_0000, scratch, source, cursor),      // 1 (loop)
            ldp_q_imm(0, 1, scratch, 0),                         // 2
            ldp_q_imm(2, 3, scratch, 2),                         // 3
            enc::rrr(0x8b00_0000, scratch, destination, cursor), // 4
            stp_q_imm(0, 1, scratch, 0),                         // 5
            stp_q_imm(2, 3, scratch, 2),                         // 6
            enc::rri12(0x9100_0000, cursor, cursor, 64),         // 7
            enc::cmp_imm(true, cursor, full_bytes as u16),       // 8
            enc::b_cond(enc::LO, -8),                            // 9 -> 1
        ]);
    } else {
        // 12-instruction wrap-safe loop (48 B) reusing `count` as the limit.
        words.extend([
            enc::movz(cursor, 64, 0),                            // 0
            enc::rrr(0x8b00_0000, scratch, source, cursor),      // 1 (loop)
            ldp_q_imm(0, 1, scratch, 0x7c),                      // 2
            ldp_q_imm(2, 3, scratch, 0x7e),                      // 3
            enc::rrr(0x8b00_0000, scratch, destination, cursor), // 4
            stp_q_imm(0, 1, scratch, 0x7c),                      // 5
            stp_q_imm(2, 3, scratch, 0x7e),                      // 6
            enc::rri12(0xb100_0000, cursor, cursor, 64),         // 7: adds cur, cur, #64
            enc::b_cond(enc::HS, 3),                             // 8 -> 11
            enc::cmp_reg(cursor, count),                         // 9
            enc::b_cond(enc::LS, -9),                            // 10 -> 1
            enc::rri12(0xd100_0000, cursor, cursor, 64),         // 11: cur == full_bytes
        ]);
    }
    if remaining == 0 {
        return;
    }
    // Emit exact `32` / `16` byte NEON tail at `cursor`, then indexed GPR tail.
    let mut left = remaining;
    if left >= 32 {
        words.extend([
            enc::rrr(0x8b00_0000, scratch, source, cursor),
            ldp_q_imm(0, 1, scratch, 0),
            enc::rrr(0x8b00_0000, scratch, destination, cursor),
            stp_q_imm(0, 1, scratch, 0),
            enc::rri12(0x9100_0000, cursor, cursor, 32),
        ]);
        left -= 32;
    }
    if left >= 16 {
        words.extend([
            enc::rrr(0x8b00_0000, scratch, source, cursor),
            uoff(0x3dc0_0000, 0, scratch, 0, 16),
            enc::rrr(0x8b00_0000, scratch, destination, cursor),
            uoff(0x3d80_0000, 0, scratch, 0, 16),
            enc::rri12(0x9100_0000, cursor, cursor, 16),
        ]);
        left -= 16;
    }
    for (width, load_op, store_op) in [
        (8_u32, 0xf860_6800_u32, 0xf820_6800_u32),
        (4, 0xb860_6800, 0xb820_6800),
        (2, 0x7860_6800, 0x7820_6800),
        (1, 0x3860_6800, 0x3820_6800),
    ] {
        if left >= width {
            words.extend([
                enc::rrr(load_op, scratch, source, cursor),
                enc::rrr(store_op, scratch, destination, cursor),
            ]);
            left -= width;
            if left != 0 {
                words.push(enc::rri12(0x9100_0000, cursor, cursor, width as u16));
            }
        }
    }
}

/// Outcome of verifying (and optionally specializing) a canonical AArch64
/// `VectorCopyBytes` (176 B) or `ZeroBytes` (124 B) sequence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Aarch64ByteLoopResult {
    /// `true` when `bytes` was rewritten to a strictly shorter sequence.
    pub changed: bool,
    /// Bitmask of GPRs (`x0..=x30`) written by the resulting sequence.
    /// Every other GPR—including `source`, `destination`, and `count`—is preserved.
    pub clobbered_gpr_mask: u32,
}

#[inline]
const fn stp_xzr_imm(rn: u8, imm7: u32) -> u32 {
    0xa900_0000 | ((imm7 & 0x7f) << 15) | (31 << 10) | ((rn as u32) << 5) | 31
}

fn emit_zero_tail_at(words: &mut Vec<u32>, base: u8, start_offset: u32, remaining: u32) {
    let mut offset = start_offset;
    let mut left = remaining;
    while left >= 16 {
        words.push(stp_xzr_imm(base, offset / 8));
        offset += 16;
        left -= 16;
    }
    for (width, store_op) in [
        (8_u32, 0xf900_0000_u32),
        (4, 0xb900_0000),
        (2, 0x7900_0000),
        (1, 0x3900_0000),
    ] {
        if left >= width {
            words.push(uoff(store_op, enc::ZR, base, offset, width));
            offset += width;
            left -= width;
        }
    }
}

fn specialize_zero_bytes(
    bytes: &mut Vec<u8>,
    constants: &[Option<u64>; 31],
) -> Option<Aarch64ByteLoopResult> {
    if bytes.len() != 124 {
        return None;
    }
    let w0 = read_le_u32(bytes, 0);
    let w1 = read_le_u32(bytes, 4);
    let w3 = read_le_u32(bytes, 12);
    let cursor = (w0 & 0x1f) as u8;
    let count = ((w1 >> 16) & 0x1f) as u8;
    let destination = ((w3 >> 16) & 0x1f) as u8;
    let registers = [destination, count, cursor];
    if registers.iter().any(|&reg| reg >= 31)
        || destination == count
        || destination == cursor
        || count == cursor
    {
        return None;
    }
    let canonical = enc::to_bytes(&encode_zero_bytes_words(destination, count, cursor));
    if bytes.as_slice() != canonical.as_slice() {
        return None;
    }
    let canonical_clobber = 1u32 << cursor;
    let Some(length) = constants[usize::from(count)] else {
        return Some(Aarch64ByteLoopResult {
            changed: false,
            clobbered_gpr_mask: canonical_clobber,
        });
    };
    if length == 0 {
        bytes.clear();
        return Some(Aarch64ByteLoopResult {
            changed: true,
            clobbered_gpr_mask: 0,
        });
    }
    let mut words = Vec::with_capacity(18);
    let clobbered_gpr_mask = if length <= STRAIGHT_LINE_LIMIT {
        emit_zero_tail_at(&mut words, destination, 0, length as u32);
        0
    } else {
        let full_bytes = length & !31;
        let remaining = (length & 31) as u32;
        if full_bytes <= 4095 {
            // 8-instruction tight 32-byte loop (32 B): zero wrap branch since full_bytes <= 4095.
            words.extend([
                enc::movz(cursor, 0, 0),                            // 0: cur = 0
                enc::rrr(0x8b00_0000, cursor, cursor, destination), // 1: cur = dst + off
                stp_xzr_imm(cursor, 0),                             // 2: stp xzr, xzr, [cur]
                stp_xzr_imm(cursor, 2),                             // 3: stp xzr, xzr, [cur, #16]
                enc::rrr(0xcb00_0000, cursor, cursor, destination), // 4: cur = off
                enc::rri12(0x9100_0000, cursor, cursor, 32),        // 5: cur = off + 32
                enc::cmp_imm(true, cursor, full_bytes as u16),      // 6: cur vs full_bytes
                enc::b_cond(enc::LO, -6),                           // 7 -> 1
            ]);
        } else {
            // 10-instruction wrap-safe 32-byte loop reusing `count` as the limit.
            words.extend([
                enc::movz(cursor, 32, 0),                           // 0: cur = 32
                enc::rrr(0x8b00_0000, cursor, cursor, destination), // 1: cur = dst + off + 32
                stp_xzr_imm(cursor, 0x7c),                          // 2: stp xzr, xzr, [cur, #-32]
                stp_xzr_imm(cursor, 0x7e),                          // 3: stp xzr, xzr, [cur, #-16]
                enc::rrr(0xcb00_0000, cursor, cursor, destination), // 4: cur = off + 32
                enc::rri12(0xb100_0000, cursor, cursor, 32),        // 5: adds cur, cur, #32
                enc::b_cond(enc::HS, 3),                            // 6 -> 9
                enc::cmp_reg(cursor, count),                        // 7: cur vs count
                enc::b_cond(enc::LS, -7),                           // 8 -> 1
                enc::rri12(0xd100_0000, cursor, cursor, 32),        // 9: cur == full_bytes
            ]);
        }
        if remaining != 0 {
            words.push(enc::rrr(0x8b00_0000, cursor, cursor, destination));
            emit_zero_tail_at(&mut words, cursor, 0, remaining);
        }
        canonical_clobber
    };
    let replacement = enc::to_bytes(&words);
    if replacement.len() >= bytes.len() {
        return Some(Aarch64ByteLoopResult {
            changed: false,
            clobbered_gpr_mask: canonical_clobber,
        });
    }
    *bytes = replacement;
    Some(Aarch64ByteLoopResult {
        changed: true,
        clobbered_gpr_mask,
    })
}

/// Verify a canonical AArch64 `VectorCopyBytes` (176 B) or `ZeroBytes` (124 B)
/// sequence and replace it in place when its count register holds a known
/// constant. Always returns the exact GPR clobber mask on canonical match so
/// callers preserve all unrelated constant registers even for dynamic counts.
pub fn specialize_aarch64_vector_byte_loop(
    alternative: MachineAlternativeKey,
    bytes: &mut Vec<u8>,
    constants: &[Option<u64>; 31],
) -> Option<Aarch64ByteLoopResult> {
    if alternative.variant != 0 {
        return None;
    }
    if alternative.family == Family::ZeroBytes {
        return specialize_zero_bytes(bytes, constants);
    }
    if alternative.family != Family::VectorCopyBytes || bytes.len() != 176 {
        return None;
    }
    let w0 = read_le_u32(bytes, 0);
    let w1 = read_le_u32(bytes, 4);
    let w3 = read_le_u32(bytes, 12);
    let w6 = read_le_u32(bytes, 24);
    let cursor = (w0 & 0x1f) as u8;
    let count = ((w1 >> 16) & 0x1f) as u8;
    let scratch = (w3 & 0x1f) as u8;
    let source = ((w3 >> 5) & 0x1f) as u8;
    let destination = ((w6 >> 5) & 0x1f) as u8;
    let registers = [source, destination, count, cursor, scratch];
    if registers.iter().any(|&reg| reg >= 31) {
        return None;
    }
    for index in 0..registers.len() {
        if registers[index + 1..].contains(&registers[index]) {
            return None;
        }
    }
    let canonical = enc::to_bytes(&encode_vector_copy_bytes_words(
        source,
        destination,
        count,
        cursor,
        scratch,
    ));
    if bytes.as_slice() != canonical.as_slice() {
        return None;
    }
    let canonical_clobber = (1u32 << cursor) | (1u32 << scratch);
    let Some(length) = constants[usize::from(count)] else {
        return Some(Aarch64ByteLoopResult {
            changed: false,
            clobbered_gpr_mask: canonical_clobber,
        });
    };

    let mut words = Vec::with_capacity(24);
    let clobbered_gpr_mask = if length == 0 {
        bytes.clear();
        return Some(Aarch64ByteLoopResult {
            changed: true,
            clobbered_gpr_mask: 0,
        });
    } else if length <= STRAIGHT_LINE_LIMIT {
        let len_u32 = length as u32;
        let full_chunks = len_u32 / 64;
        for chunk in 0..full_chunks {
            let offset = chunk * 64;
            let imm7 = offset / 16;
            words.extend([
                ldp_q_imm(0, 1, source, imm7),
                ldp_q_imm(2, 3, source, imm7 + 2),
                stp_q_imm(0, 1, destination, imm7),
                stp_q_imm(2, 3, destination, imm7 + 2),
            ]);
        }
        let remaining = len_u32 % 64;
        if remaining != 0 {
            emit_straight_line_tail(
                &mut words,
                source,
                destination,
                cursor,
                scratch,
                full_chunks * 64,
                remaining,
            );
            if remaining.is_multiple_of(16) {
                0
            } else {
                canonical_clobber
            }
        } else {
            0
        }
    } else {
        emit_loop_with_exact_tail(
            &mut words,
            source,
            destination,
            count,
            cursor,
            scratch,
            length,
        );
        canonical_clobber
    };

    let replacement = enc::to_bytes(&words);
    if replacement.len() >= bytes.len() {
        return Some(Aarch64ByteLoopResult {
            changed: false,
            clobbered_gpr_mask: canonical_clobber,
        });
    }
    *bytes = replacement;
    Some(Aarch64ByteLoopResult {
        changed: true,
        clobbered_gpr_mask,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const COPY_KEY: MachineAlternativeKey = MachineAlternativeKey {
        family: Family::VectorCopyBytes,
        variant: 0,
    };

    fn canonical(source: u8, destination: u8, count: u8, cur: u8, scratch: u8) -> Vec<u8> {
        enc::to_bytes(&encode_vector_copy_bytes_words(
            source,
            destination,
            count,
            cur,
            scratch,
        ))
    }

    fn sign_extend(value: u32, bits: u32) -> i64 {
        let shift = 64 - bits;
        ((i64::from(value)) << shift) >> shift
    }

    /// Minimal AArch64 interpreter executing every instruction emitted by
    /// `specialize_aarch64_vector_byte_loop` (copy and zero) to prove
    /// byte-exactness on both disjoint and overlapping regions.
    fn exec_a64(code: &[u8], memory: &mut [u8], initial_registers: [u64; 31]) -> [u64; 31] {
        let mut gpr = initial_registers;
        let mut neon = [0u128; 4];
        let mut flag_z = false;
        let mut flag_c = false;
        let words: Vec<u32> = code
            .as_chunks::<4>()
            .0
            .iter()
            .map(|chunk| u32::from_le_bytes(*chunk))
            .collect();
        let read_gpr = |index: usize, gpr: &[u64; 31]| if index == 31 { 0 } else { gpr[index] };
        let read_unsigned = |memory: &[u8], address: usize, width: usize| -> u64 {
            let mut result = 0u64;
            for byte_index in 0..width {
                result |= u64::from(memory[address + byte_index]) << (byte_index * 8);
            }
            result
        };
        let write_unsigned = |memory: &mut [u8], address: usize, value: u64, width: usize| {
            for byte_index in 0..width {
                memory[address + byte_index] = (value >> (byte_index * 8)) as u8;
            }
        };
        let read_quad = |memory: &[u8], address: usize| -> u128 {
            u128::from_le_bytes(memory[address..address + 16].try_into().unwrap())
        };
        let write_quad = |memory: &mut [u8], address: usize, value: u128| {
            memory[address..address + 16].copy_from_slice(&value.to_le_bytes());
        };
        let mut program_counter: i64 = 0;
        let mut steps = 0usize;
        while (program_counter as usize) < words.len() {
            steps += 1;
            assert!(steps < 10_000, "interpreter loop exceeded budget");
            let word = words[program_counter as usize];
            let destination = (word & 0x1f) as usize;
            let base = ((word >> 5) & 0x1f) as usize;
            let index_register = ((word >> 16) & 0x1f) as usize;
            let second_target = ((word >> 10) & 0x1f) as usize;
            let imm7 = sign_extend((word >> 15) & 0x7f, 7);
            let imm12 = ((word >> 10) & 0xfff) as u64;
            let simm9 = sign_extend((word >> 12) & 0x1ff, 9);
            if word & 0xffc0_0000 == 0xad40_0000 {
                let address = (read_gpr(base, &gpr) as i64 + imm7 * 16) as usize;
                neon[destination] = read_quad(memory, address);
                neon[second_target] = read_quad(memory, address + 16);
            } else if word & 0xffc0_0000 == 0xad00_0000 {
                let address = (read_gpr(base, &gpr) as i64 + imm7 * 16) as usize;
                write_quad(memory, address, neon[destination]);
                write_quad(memory, address + 16, neon[second_target]);
            } else if word & 0xffc0_0000 == 0xa900_0000 {
                let address = (read_gpr(base, &gpr) as i64 + imm7 * 8) as usize;
                write_unsigned(memory, address, read_gpr(destination, &gpr), 8);
                write_unsigned(memory, address + 8, read_gpr(second_target, &gpr), 8);
            } else if word & 0xffc0_0000 == 0x3dc0_0000 {
                neon[destination] = read_quad(memory, (read_gpr(base, &gpr) + imm12 * 16) as usize);
            } else if word & 0xffc0_0000 == 0x3d80_0000 {
                write_quad(
                    memory,
                    (read_gpr(base, &gpr) + imm12 * 16) as usize,
                    neon[destination],
                );
            } else if word & 0xffe0_0c00 == 0x3cc0_0000 {
                neon[destination] =
                    read_quad(memory, (read_gpr(base, &gpr) as i64 + simm9) as usize);
            } else if word & 0xffe0_0c00 == 0x3c80_0000 {
                write_quad(
                    memory,
                    (read_gpr(base, &gpr) as i64 + simm9) as usize,
                    neon[destination],
                );
            } else if word & 0x3fc0_0000 == 0x3940_0000 || word & 0x3fc0_0000 == 0x3900_0000 {
                let width = 1usize << (word >> 30);
                let address = (read_gpr(base, &gpr) + imm12 * width as u64) as usize;
                if word & 0x0040_0000 != 0 {
                    gpr[destination] = read_unsigned(memory, address, width);
                } else {
                    write_unsigned(memory, address, read_gpr(destination, &gpr), width);
                }
            } else if word & 0x3fe0_0c00 == 0x3840_0000 || word & 0x3fe0_0c00 == 0x3800_0000 {
                let width = 1usize << (word >> 30);
                let address = (read_gpr(base, &gpr) as i64 + simm9) as usize;
                if word & 0x0040_0000 != 0 {
                    gpr[destination] = read_unsigned(memory, address, width);
                } else {
                    write_unsigned(memory, address, read_gpr(destination, &gpr), width);
                }
            } else if word & 0x3fe0_fc00 == 0x3860_6800 || word & 0x3fe0_fc00 == 0x3820_6800 {
                let width = 1usize << (word >> 30);
                let address = (read_gpr(base, &gpr) + read_gpr(index_register, &gpr)) as usize;
                if word & 0x0040_0000 != 0 {
                    gpr[destination] = read_unsigned(memory, address, width);
                } else {
                    write_unsigned(memory, address, read_gpr(destination, &gpr), width);
                }
            } else if word & 0xffe0_fc00 == 0x8b00_0000 {
                gpr[destination] =
                    read_gpr(base, &gpr).wrapping_add(read_gpr(index_register, &gpr));
            } else if word & 0xffe0_fc00 == 0xcb00_0000 {
                gpr[destination] =
                    read_gpr(base, &gpr).wrapping_sub(read_gpr(index_register, &gpr));
            } else if word & 0xff80_0000 == 0xd280_0000 {
                let shift = ((word >> 21) & 3) * 16;
                if destination < 31 {
                    gpr[destination] = u64::from((word >> 5) & 0xffff) << shift;
                }
            } else if word & 0xffc0_0000 == 0x9100_0000 {
                gpr[destination] = read_gpr(base, &gpr).wrapping_add(imm12);
            } else if word & 0xffc0_0000 == 0xb100_0000 {
                let (sum, carry) = read_gpr(base, &gpr).overflowing_add(imm12);
                if destination < 31 {
                    gpr[destination] = sum;
                }
                flag_z = sum == 0;
                flag_c = carry;
            } else if word & 0xffc0_0000 == 0xd100_0000 {
                gpr[destination] = read_gpr(base, &gpr).wrapping_sub(imm12);
            } else if word & 0xffc0_001f == 0xf100_001f {
                let (difference, borrow) = read_gpr(base, &gpr).overflowing_sub(imm12);
                flag_z = difference == 0;
                flag_c = !borrow;
            } else if word & 0xffe0_fc1f == 0xeb00_001f {
                let (difference, borrow) =
                    read_gpr(base, &gpr).overflowing_sub(read_gpr(index_register, &gpr));
                flag_z = difference == 0;
                flag_c = !borrow;
            } else if word & 0xff00_0010 == 0x5400_0000 {
                let condition = (word & 0xf) as u8;
                let offset = sign_extend((word >> 5) & 0x7ffff, 19);
                let taken = match condition {
                    enc::LO => !flag_c,
                    enc::LS => !flag_c || flag_z,
                    enc::HS => flag_c,
                    enc::HI => flag_c && !flag_z,
                    enc::EQ => flag_z,
                    enc::NE => !flag_z,
                    _ => panic!("unexpected cond {condition}"),
                };
                if taken {
                    program_counter += offset;
                    continue;
                }
            } else {
                panic!("unsupported word {word:#010x} at pc={program_counter}");
            }
            program_counter += 1;
        }
        gpr
    }

    #[test]
    fn specializes_every_size_disjoint_and_exact_byte_counts() {
        let mut sizes: Vec<u64> = (0..=260).collect();
        sizes.extend([
            304, 464, 728, 744, 752, 768, 1472, 1480, 4095, 4096, 4100, 5200,
        ]);
        for size in sizes {
            let mut bytes = canonical(2, 0, 1, 3, 4);
            let mut constants = [None; 31];
            constants[1] = Some(size);
            assert_eq!(
                specialize_aarch64_vector_byte_loop(COPY_KEY, &mut bytes, &constants)
                    .map(|result| result.changed),
                Some(true),
                "size={size}"
            );
            assert!(bytes.len() < 176, "size={size} len={}", bytes.len());
            if let Some(expected_len) = match size {
                0 => Some(0),
                64 => Some(16),
                72 | 80 => Some(24),
                136 | 160 => Some(40),
                152 => Some(48),
                208 => Some(56),
                _ => None,
            } {
                assert_eq!(bytes.len(), expected_len);
            }

            let source_offset = 64usize;
            let destination_offset = 64usize + size as usize + 64;
            let total = destination_offset + size as usize + 64;
            let mut memory: Vec<u8> = (0..total)
                .map(|byte_index| ((byte_index * 37 + 13) & 0xff) as u8)
                .collect();
            let original = memory.clone();
            let mut registers = [0u64; 31];
            registers[2] = source_offset as u64;
            registers[0] = destination_offset as u64;
            registers[1] = size;
            registers[3] = 0xdead_beef;
            registers[4] = 0xcafe_babe;
            let output_registers = exec_a64(&bytes, &mut memory, registers);
            assert_eq!(output_registers[0], destination_offset as u64);
            assert_eq!(output_registers[1], size);
            assert_eq!(output_registers[2], source_offset as u64);
            assert_eq!(
                &memory[destination_offset..destination_offset + size as usize],
                &original[source_offset..source_offset + size as usize],
                "mismatch for size={size}"
            );
            assert_eq!(
                &memory[..destination_offset],
                &original[..destination_offset],
                "prefix clobbered size={size}"
            );
            assert_eq!(
                &memory[destination_offset + size as usize..],
                &original[destination_offset + size as usize..],
                "suffix clobbered size={size}"
            );
        }
    }

    #[test]
    fn specializes_overlapping_small_copies_safely() {
        for size in 1..=64u64 {
            for delta in [1i64, 3, 7, 8, 15, 16, 31, 32, -1, -7, -16] {
                if delta.unsigned_abs() >= size {
                    continue;
                }
                let mut bytes = canonical(2, 0, 1, 3, 4);
                let mut constants = [None; 31];
                constants[1] = Some(size);
                assert_eq!(
                    specialize_aarch64_vector_byte_loop(COPY_KEY, &mut bytes, &constants)
                        .map(|result| result.changed),
                    Some(true)
                );
                let source_offset = 96i64;
                let destination_offset = source_offset + delta;
                let mut memory: Vec<u8> = (0..256)
                    .map(|byte_index| ((byte_index * 53 + 7) & 0xff) as u8)
                    .collect();
                let mut expected = memory.clone();
                let slice: Vec<u8> = expected
                    [source_offset as usize..(source_offset + size as i64) as usize]
                    .to_vec();
                expected[destination_offset as usize..(destination_offset + size as i64) as usize]
                    .copy_from_slice(&slice);
                let mut registers = [0u64; 31];
                registers[2] = source_offset as u64;
                registers[0] = destination_offset as u64;
                registers[1] = size;
                exec_a64(&bytes, &mut memory, registers);
                assert_eq!(memory, expected, "overlap failed size={size} delta={delta}");
            }
        }
    }

    #[test]
    fn rejects_mutated_canonical_bytes_and_unknown_count() {
        let mut constants = [None; 31];
        constants[1] = Some(64);
        let mut mutated = canonical(2, 0, 1, 3, 4);
        mutated[8] ^= 1;
        assert_eq!(
            specialize_aarch64_vector_byte_loop(COPY_KEY, &mut mutated, &constants),
            None
        );
        let mut dynamic_copy = canonical(2, 0, 1, 3, 4);
        assert_eq!(
            specialize_aarch64_vector_byte_loop(COPY_KEY, &mut dynamic_copy, &[None; 31]),
            Some(Aarch64ByteLoopResult {
                changed: false,
                clobbered_gpr_mask: (1u32 << 3) | (1u32 << 4),
            })
        );
        assert_eq!(dynamic_copy.len(), 176);
    }

    const ZERO_KEY: MachineAlternativeKey = MachineAlternativeKey {
        family: Family::ZeroBytes,
        variant: 0,
    };

    #[test]
    fn zero_bytes_specializes_straight_line_and_tight_loops() {
        let canonical_bytes = enc::to_bytes(&encode_zero_bytes_words(1, 2, 3));
        assert_eq!(canonical_bytes.len(), 124);
        for length in [
            0u64, 1, 2, 3, 7, 8, 15, 16, 24, 31, 32, 33, 64, 72, 256, 257, 312, 456, 1912, 4095,
            4096, 4097,
        ] {
            let mut bytes = canonical_bytes.clone();
            let mut constants = [None; 31];
            constants[2] = Some(length);
            constants[9] = Some(0x1234);
            let result =
                specialize_aarch64_vector_byte_loop(ZERO_KEY, &mut bytes, &constants).unwrap();
            assert!(result.changed, "length={length} should specialize");
            assert_eq!(result.clobbered_gpr_mask & (1u32 << 9), 0);
            assert!(bytes.len() < 124, "length={length} len={}", bytes.len());
            assert_eq!(
                result.clobbered_gpr_mask,
                if length <= 256 { 0 } else { 1u32 << 3 }
            );
            let mut memory = vec![0xaa_u8; 4200];
            let base = 16usize;
            let mut registers = [0u64; 31];
            registers[1] = base as u64;
            registers[2] = length;
            registers[3] = 0xdead_beef;
            let output_registers = exec_a64(&bytes, &mut memory, registers);
            assert_eq!(output_registers[1], base as u64);
            assert_eq!(output_registers[2], length);
            let mut expected = vec![0xaa_u8; 4200];
            expected[base..base + length as usize].fill(0);
            assert_eq!(memory, expected, "mismatch for length={length}");
        }
        // Dynamic count returns canonical clobber mask without mutating bytes.
        let mut dynamic_bytes = canonical_bytes.clone();
        let dynamic_result =
            specialize_aarch64_vector_byte_loop(ZERO_KEY, &mut dynamic_bytes, &[None; 31]).unwrap();
        assert_eq!(
            dynamic_result,
            Aarch64ByteLoopResult {
                changed: false,
                clobbered_gpr_mask: 1u32 << 3,
            }
        );
        assert_eq!(dynamic_bytes, canonical_bytes);
    }
}
