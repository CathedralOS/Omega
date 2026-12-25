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
const fn ldr_q_uoff(vt: u8, rn: u8, byte_offset: u32) -> u32 {
    0x3dc0_0000 | ((byte_offset / 16) << 10) | ((rn as u32) << 5) | (vt as u32)
}

#[inline]
const fn str_q_uoff(vt: u8, rn: u8, byte_offset: u32) -> u32 {
    0x3d80_0000 | ((byte_offset / 16) << 10) | ((rn as u32) << 5) | (vt as u32)
}

#[inline]
const fn ldr_x_uoff(rt: u8, rn: u8, byte_offset: u32) -> u32 {
    0xf940_0000 | ((byte_offset / 8) << 10) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn str_x_uoff(rt: u8, rn: u8, byte_offset: u32) -> u32 {
    0xf900_0000 | ((byte_offset / 8) << 10) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn ldr_w_uoff(rt: u8, rn: u8, byte_offset: u32) -> u32 {
    0xb940_0000 | ((byte_offset / 4) << 10) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn str_w_uoff(rt: u8, rn: u8, byte_offset: u32) -> u32 {
    0xb900_0000 | ((byte_offset / 4) << 10) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn ldur_w_off(rt: u8, rn: u8, offset: u32) -> u32 {
    0xb840_0000 | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn stur_w_off(rt: u8, rn: u8, offset: u32) -> u32 {
    0xb800_0000 | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn ldrh_uoff(rt: u8, rn: u8, byte_offset: u32) -> u32 {
    0x7940_0000 | ((byte_offset / 2) << 10) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn strh_uoff(rt: u8, rn: u8, byte_offset: u32) -> u32 {
    0x7900_0000 | ((byte_offset / 2) << 10) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn ldrb_uoff(rt: u8, rn: u8, byte_offset: u32) -> u32 {
    0x3940_0000 | (byte_offset << 10) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn strb_uoff(rt: u8, rn: u8, byte_offset: u32) -> u32 {
    0x3900_0000 | (byte_offset << 10) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn ldurb_off(rt: u8, rn: u8, offset: u32) -> u32 {
    0x3840_0000 | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn sturb_off(rt: u8, rn: u8, offset: u32) -> u32 {
    0x3800_0000 | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn ldurh_off(rt: u8, rn: u8, offset: u32) -> u32 {
    0x7840_0000 | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn sturh_off(rt: u8, rn: u8, offset: u32) -> u32 {
    0x7800_0000 | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn ldur_x_off(rt: u8, rn: u8, offset: u32) -> u32 {
    0xf840_0000 | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn stur_x_off(rt: u8, rn: u8, offset: u32) -> u32 {
    0xf800_0000 | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (rt as u32)
}

#[inline]
const fn ldur_q_off(vt: u8, rn: u8, offset: u32) -> u32 {
    0x3cc0_0000 | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (vt as u32)
}

#[inline]
const fn stur_q_off(vt: u8, rn: u8, offset: u32) -> u32 {
    0x3c80_0000 | ((offset & 0x1ff) << 12) | ((rn as u32) << 5) | (vt as u32)
}

#[inline]
const fn ldst_q_load(vt: u8, rn: u8, byte_offset: u32) -> u32 {
    if byte_offset.is_multiple_of(16) {
        ldr_q_uoff(vt, rn, byte_offset)
    } else {
        ldur_q_off(vt, rn, byte_offset)
    }
}

#[inline]
const fn ldst_q_store(vt: u8, rn: u8, byte_offset: u32) -> u32 {
    if byte_offset.is_multiple_of(16) {
        str_q_uoff(vt, rn, byte_offset)
    } else {
        stur_q_off(vt, rn, byte_offset)
    }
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
    debug_assert!((1..=63).contains(&remaining));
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
        words.push(ldst_q_load(q_16, source, offset));
        offset += 16;
        left -= 16;
    }
    // Now load remaining `0..=15` bytes using `scratch` (and `cursor` if needed).
    // Two overlapping loads cover every length `9..=15` and `5..=7` cleanly.
    let (gpr_load1, gpr_store1, gpr_load2, gpr_store2) = match left {
        0 => (None, None, None, None),
        1 => (
            Some(ldrb_uoff(scratch, source, offset)),
            Some(strb_uoff(scratch, destination, offset)),
            None,
            None,
        ),
        2 => (
            Some(if offset.is_multiple_of(2) {
                ldrh_uoff(scratch, source, offset)
            } else {
                ldurh_off(scratch, source, offset)
            }),
            Some(if offset.is_multiple_of(2) {
                strh_uoff(scratch, destination, offset)
            } else {
                sturh_off(scratch, destination, offset)
            }),
            None,
            None,
        ),
        3 => (
            Some(if offset.is_multiple_of(2) {
                ldrh_uoff(scratch, source, offset)
            } else {
                ldurh_off(scratch, source, offset)
            }),
            Some(if offset.is_multiple_of(2) {
                strh_uoff(scratch, destination, offset)
            } else {
                sturh_off(scratch, destination, offset)
            }),
            Some(ldurb_off(cursor, source, offset + 2)),
            Some(sturb_off(cursor, destination, offset + 2)),
        ),
        4 => (
            Some(if offset.is_multiple_of(4) {
                ldr_w_uoff(scratch, source, offset)
            } else {
                ldur_w_off(scratch, source, offset)
            }),
            Some(if offset.is_multiple_of(4) {
                str_w_uoff(scratch, destination, offset)
            } else {
                stur_w_off(scratch, destination, offset)
            }),
            None,
            None,
        ),
        5..=7 => {
            let tail = offset + left - 4;
            (
                Some(if offset.is_multiple_of(4) {
                    ldr_w_uoff(scratch, source, offset)
                } else {
                    ldur_w_off(scratch, source, offset)
                }),
                Some(if offset.is_multiple_of(4) {
                    str_w_uoff(scratch, destination, offset)
                } else {
                    stur_w_off(scratch, destination, offset)
                }),
                Some(if tail.is_multiple_of(4) {
                    ldr_w_uoff(cursor, source, tail)
                } else {
                    ldur_w_off(cursor, source, tail)
                }),
                Some(if tail.is_multiple_of(4) {
                    str_w_uoff(cursor, destination, tail)
                } else {
                    stur_w_off(cursor, destination, tail)
                }),
            )
        }
        8 => (
            Some(if offset.is_multiple_of(8) {
                ldr_x_uoff(scratch, source, offset)
            } else {
                ldur_x_off(scratch, source, offset)
            }),
            Some(if offset.is_multiple_of(8) {
                str_x_uoff(scratch, destination, offset)
            } else {
                stur_x_off(scratch, destination, offset)
            }),
            None,
            None,
        ),
        9..=15 => {
            let tail = offset + left - 8;
            (
                Some(if offset.is_multiple_of(8) {
                    ldr_x_uoff(scratch, source, offset)
                } else {
                    ldur_x_off(scratch, source, offset)
                }),
                Some(if offset.is_multiple_of(8) {
                    str_x_uoff(scratch, destination, offset)
                } else {
                    stur_x_off(scratch, destination, offset)
                }),
                Some(if tail.is_multiple_of(8) {
                    ldr_x_uoff(cursor, source, tail)
                } else {
                    ldur_x_off(cursor, source, tail)
                }),
                Some(if tail.is_multiple_of(8) {
                    str_x_uoff(cursor, destination, tail)
                } else {
                    stur_x_off(cursor, destination, tail)
                }),
            )
        }
        _ => unreachable!(),
    };
    if let Some(load) = gpr_load1 {
        words.push(load);
    }
    if let Some(load) = gpr_load2 {
        words.push(load);
    }
    // Store every loaded register back in exact order.
    if has_32 {
        words.push(stp_q_imm(0, 1, destination, off_32 / 16));
    }
    if has_16 {
        words.push(ldst_q_store(q_16, destination, off_16));
    }
    if let Some(store) = gpr_store1 {
        words.push(store);
    }
    if let Some(store) = gpr_store2 {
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
            ldr_q_uoff(0, scratch, 0),
            enc::rrr(0x8b00_0000, scratch, destination, cursor),
            str_q_uoff(0, scratch, 0),
            enc::rri12(0x9100_0000, cursor, cursor, 16),
        ]);
        left -= 16;
    }
    if left >= 8 {
        words.extend([
            enc::rrr(0xf860_6800, scratch, source, cursor),
            enc::rrr(0xf820_6800, scratch, destination, cursor),
        ]);
        left -= 8;
        if left != 0 {
            words.push(enc::rri12(0x9100_0000, cursor, cursor, 8));
        }
    }
    if left >= 4 {
        words.extend([
            enc::rrr(0xb860_6800, scratch, source, cursor),
            enc::rrr(0xb820_6800, scratch, destination, cursor),
        ]);
        left -= 4;
        if left != 0 {
            words.push(enc::rri12(0x9100_0000, cursor, cursor, 4));
        }
    }
    if left >= 2 {
        words.extend([
            enc::rrr(0x7860_6800, scratch, source, cursor),
            enc::rrr(0x7820_6800, scratch, destination, cursor),
        ]);
        left -= 2;
        if left != 0 {
            words.push(enc::rri12(0x9100_0000, cursor, cursor, 2));
        }
    }
    if left == 1 {
        words.extend([
            enc::rrr(0x3860_6800, scratch, source, cursor),
            enc::rrr(0x3820_6800, scratch, destination, cursor),
        ]);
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
const fn stp_xzr_imm(rn: u8, byte_offset: u32) -> u32 {
    0xa900_0000 | (((byte_offset / 8) & 0x7f) << 15) | (31 << 10) | ((rn as u32) << 5) | 31
}

#[inline]
const fn stp_xzr_neg(rn: u8, imm7: u32) -> u32 {
    0xa900_0000 | ((imm7 & 0x7f) << 15) | (31 << 10) | ((rn as u32) << 5) | 31
}

fn emit_zero_tail_at(words: &mut Vec<u32>, base: u8, start_offset: u32, remaining: u32) {
    let mut offset = start_offset;
    let mut left = remaining;
    while left >= 16 {
        words.push(stp_xzr_imm(base, offset));
        offset += 16;
        left -= 16;
    }
    if left >= 8 {
        words.push(str_x_uoff(enc::ZR, base, offset));
        offset += 8;
        left -= 8;
    }
    if left >= 4 {
        words.push(str_w_uoff(enc::ZR, base, offset));
        offset += 4;
        left -= 4;
    }
    if left >= 2 {
        words.push(strh_uoff(enc::ZR, base, offset));
        offset += 2;
        left -= 2;
    }
    if left >= 1 {
        words.push(strb_uoff(enc::ZR, base, offset));
    }
}

fn specialize_zero_bytes(
    bytes: &mut Vec<u8>,
    constants: &[Option<u64>; 31],
) -> Option<Aarch64ByteLoopResult> {
    if bytes.len() != 124 {
        return None;
    }
    let read_word = |offset: usize| -> u32 {
        u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
    };
    let w0 = read_word(0);
    let w1 = read_word(4);
    let w3 = read_word(12);
    let cursor = (w0 & 0x1f) as u8;
    let count = ((w1 >> 16) & 0x1f) as u8;
    let destination = ((w3 >> 16) & 0x1f) as u8;
    let regs = [destination, count, cursor];
    if regs.iter().any(|&reg| reg >= 31)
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
                stp_xzr_neg(cursor, 0),                             // 2: stp xzr, xzr, [cur]
                stp_xzr_neg(cursor, 2),                             // 3: stp xzr, xzr, [cur, #16]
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
                stp_xzr_neg(cursor, 0x7c),                          // 2: stp xzr, xzr, [cur, #-32]
                stp_xzr_neg(cursor, 0x7e),                          // 3: stp xzr, xzr, [cur, #-16]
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
    let read_word = |offset: usize| -> u32 {
        u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
    };
    let w0 = read_word(0);
    let w1 = read_word(4);
    let w3 = read_word(12);
    let w6 = read_word(24);
    let cursor = (w0 & 0x1f) as u8;
    let count = ((w1 >> 16) & 0x1f) as u8;
    let scratch = (w3 & 0x1f) as u8;
    let source = ((w3 >> 5) & 0x1f) as u8;
    let destination = ((w6 >> 5) & 0x1f) as u8;
    let regs = [source, destination, count, cursor, scratch];
    if regs.iter().any(|&reg| reg >= 31) {
        return None;
    }
    for index in 0..regs.len() {
        if regs[index + 1..].contains(&regs[index]) {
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

    fn canonical(src: u8, dst: u8, count: u8, cur: u8, scratch: u8) -> Vec<u8> {
        enc::to_bytes(&encode_vector_copy_bytes_words(
            src, dst, count, cur, scratch,
        ))
    }

    fn sign_extend(value: u32, bits: u32) -> i64 {
        let shift = 64 - bits;
        ((i64::from(value)) << shift) >> shift
    }

    /// Minimal AArch64 interpreter executing every instruction emitted by
    /// `specialize_aarch64_vector_byte_loop` to prove byte-exactness on both
    /// disjoint and overlapping regions.
    fn exec_a64(code: &[u8], mem: &mut [u8], regs_init: [u64; 31]) -> [u64; 31] {
        let mut x = regs_init;
        let mut q = [0u128; 4];
        let mut flags_lo = false;
        let mut flags_ls = false;
        let mut flags_hs = false;
        let words: Vec<u32> = code
            .as_chunks::<4>()
            .0
            .iter()
            .map(|c| u32::from_le_bytes(*c))
            .collect();
        let mut pc: i64 = 0;
        let mut steps = 0usize;
        let read_u = |mem: &[u8], addr: usize, size: usize| -> u64 {
            let mut out = 0u64;
            for i in 0..size {
                out |= u64::from(mem[addr + i]) << (i * 8);
            }
            out
        };
        let write_u = |mem: &mut [u8], addr: usize, val: u64, size: usize| {
            for i in 0..size {
                mem[addr + i] = (val >> (i * 8)) as u8;
            }
        };
        let read_q = |mem: &[u8], addr: usize| -> u128 {
            u128::from_le_bytes(mem[addr..addr + 16].try_into().unwrap())
        };
        let write_q = |mem: &mut [u8], addr: usize, val: u128| {
            mem[addr..addr + 16].copy_from_slice(&val.to_le_bytes());
        };
        while (pc as usize) < words.len() {
            steps += 1;
            assert!(steps < 10_000, "interpreter loop exceeded budget");
            let w = words[pc as usize];
            let rd = (w & 0x1f) as usize;
            let rn = ((w >> 5) & 0x1f) as usize;
            let rm = ((w >> 16) & 0x1f) as usize;
            let rt2 = ((w >> 10) & 0x1f) as usize;
            let imm7 = sign_extend((w >> 15) & 0x7f, 7);
            let imm12 = ((w >> 10) & 0xfff) as u64;
            let simm9 = sign_extend((w >> 12) & 0x1ff, 9);
            if w & 0xffc0_0000 == 0xad40_0000 {
                let addr = (x[rn] as i64 + imm7 * 16) as usize;
                q[rd] = read_q(mem, addr);
                q[rt2] = read_q(mem, addr + 16);
            } else if w & 0xffc0_0000 == 0xad00_0000 {
                let addr = (x[rn] as i64 + imm7 * 16) as usize;
                write_q(mem, addr, q[rd]);
                write_q(mem, addr + 16, q[rt2]);
            } else if w & 0xffc0_0000 == 0x3dc0_0000 {
                q[rd] = read_q(mem, (x[rn] + imm12 * 16) as usize);
            } else if w & 0xffc0_0000 == 0x3d80_0000 {
                write_q(mem, (x[rn] + imm12 * 16) as usize, q[rd]);
            } else if w & 0xffe0_0c00 == 0x3cc0_0000 {
                q[rd] = read_q(mem, (x[rn] as i64 + simm9) as usize);
            } else if w & 0xffe0_0c00 == 0x3c80_0000 {
                write_q(mem, (x[rn] as i64 + simm9) as usize, q[rd]);
            } else if w & 0xffc0_0000 == 0xf940_0000 {
                x[rd] = read_u(mem, (x[rn] + imm12 * 8) as usize, 8);
            } else if w & 0xffc0_0000 == 0xf900_0000 {
                write_u(mem, (x[rn] + imm12 * 8) as usize, x[rd], 8);
            } else if w & 0xffe0_0c00 == 0xf840_0000 {
                x[rd] = read_u(mem, (x[rn] as i64 + simm9) as usize, 8);
            } else if w & 0xffe0_0c00 == 0xf800_0000 {
                write_u(mem, (x[rn] as i64 + simm9) as usize, x[rd], 8);
            } else if w & 0xffe0_fc00 == 0xf860_6800 {
                x[rd] = read_u(mem, (x[rn] + x[rm]) as usize, 8);
            } else if w & 0xffe0_fc00 == 0xf820_6800 {
                write_u(mem, (x[rn] + x[rm]) as usize, x[rd], 8);
            } else if w & 0xffc0_0000 == 0xb940_0000 {
                x[rd] = read_u(mem, (x[rn] + imm12 * 4) as usize, 4);
            } else if w & 0xffc0_0000 == 0xb900_0000 {
                write_u(mem, (x[rn] + imm12 * 4) as usize, x[rd], 4);
            } else if w & 0xffe0_0c00 == 0xb840_0000 {
                x[rd] = read_u(mem, (x[rn] as i64 + simm9) as usize, 4);
            } else if w & 0xffe0_0c00 == 0xb800_0000 {
                write_u(mem, (x[rn] as i64 + simm9) as usize, x[rd], 4);
            } else if w & 0xffe0_fc00 == 0xb860_6800 {
                x[rd] = read_u(mem, (x[rn] + x[rm]) as usize, 4);
            } else if w & 0xffe0_fc00 == 0xb820_6800 {
                write_u(mem, (x[rn] + x[rm]) as usize, x[rd], 4);
            } else if w & 0xffc0_0000 == 0x7940_0000 {
                x[rd] = read_u(mem, (x[rn] + imm12 * 2) as usize, 2);
            } else if w & 0xffc0_0000 == 0x7900_0000 {
                write_u(mem, (x[rn] + imm12 * 2) as usize, x[rd], 2);
            } else if w & 0xffe0_0c00 == 0x7840_0000 {
                x[rd] = read_u(mem, (x[rn] as i64 + simm9) as usize, 2);
            } else if w & 0xffe0_0c00 == 0x7800_0000 {
                write_u(mem, (x[rn] as i64 + simm9) as usize, x[rd], 2);
            } else if w & 0xffe0_fc00 == 0x7860_6800 {
                x[rd] = read_u(mem, (x[rn] + x[rm]) as usize, 2);
            } else if w & 0xffe0_fc00 == 0x7820_6800 {
                write_u(mem, (x[rn] + x[rm]) as usize, x[rd], 2);
            } else if w & 0xffc0_0000 == 0x3940_0000 {
                x[rd] = read_u(mem, (x[rn] + imm12) as usize, 1);
            } else if w & 0xffc0_0000 == 0x3900_0000 {
                write_u(mem, (x[rn] + imm12) as usize, x[rd], 1);
            } else if w & 0xffe0_0c00 == 0x3840_0000 {
                x[rd] = read_u(mem, (x[rn] as i64 + simm9) as usize, 1);
            } else if w & 0xffe0_0c00 == 0x3800_0000 {
                write_u(mem, (x[rn] as i64 + simm9) as usize, x[rd], 1);
            } else if w & 0xffe0_fc00 == 0x3860_6800 {
                x[rd] = read_u(mem, (x[rn] + x[rm]) as usize, 1);
            } else if w & 0xffe0_fc00 == 0x3820_6800 {
                write_u(mem, (x[rn] + x[rm]) as usize, x[rd], 1);
            } else if w & 0xffe0_fc00 == 0x8b00_0000 {
                x[rd] = x[rn].wrapping_add(x[rm]);
            } else if w & 0xff80_0000 == 0xd280_0000 {
                x[rd] = u64::from((w >> 5) & 0xffff);
            } else if w & 0xffc0_0000 == 0x9100_0000 {
                x[rd] = x[rn].wrapping_add(imm12);
            } else if w & 0xffc0_0000 == 0xb100_0000 {
                let (sum, carry) = x[rn].overflowing_add(imm12);
                x[rd] = sum;
                flags_hs = carry;
            } else if w & 0xffc0_0000 == 0xd100_0000 {
                x[rd] = x[rn].wrapping_sub(imm12);
            } else if w & 0xffc0_001f == 0xf100_001f {
                flags_lo = x[rn] < imm12;
                flags_ls = x[rn] <= imm12;
                flags_hs = x[rn] >= imm12;
            } else if w & 0xffe0_fc1f == 0xeb00_001f {
                flags_lo = x[rn] < x[rm];
                flags_ls = x[rn] <= x[rm];
                flags_hs = x[rn] >= x[rm];
            } else if w & 0xff00_0010 == 0x5400_0000 {
                let cond = (w & 0xf) as u8;
                let off = sign_extend((w >> 5) & 0x7ffff, 19);
                let take = match cond {
                    enc::LO => flags_lo,
                    enc::LS => flags_ls,
                    enc::HS => flags_hs,
                    _ => panic!("unexpected cond {cond}"),
                };
                if take {
                    pc += off;
                    continue;
                }
            } else {
                panic!("unsupported word {w:#010x} at pc={pc}");
            }
            pc += 1;
        }
        x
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
                    .map(|res| res.changed),
                Some(true),
                "size={size}"
            );
            assert!(bytes.len() < 176, "size={size} len={}", bytes.len());
            if size == 64 {
                assert_eq!(bytes.len(), 16);
            } else if size == 72 || size == 80 {
                assert_eq!(bytes.len(), 24);
            } else if size == 136 || size == 160 {
                assert_eq!(bytes.len(), 40);
            } else if size == 152 {
                assert_eq!(bytes.len(), 48);
            } else if size == 208 {
                assert_eq!(bytes.len(), 56);
            } else if size == 0 {
                assert_eq!(bytes.len(), 0);
            }

            let src_off = 64usize;
            let dst_off = 64usize + size as usize + 64;
            let total = dst_off + size as usize + 64;
            let mut mem: Vec<u8> = (0..total).map(|i| ((i * 37 + 13) & 0xff) as u8).collect();
            let orig = mem.clone();
            let mut regs = [0u64; 31];
            regs[2] = src_off as u64;
            regs[0] = dst_off as u64;
            regs[1] = size;
            regs[3] = 0xdead_beef;
            regs[4] = 0xcafe_babe;
            let out_regs = exec_a64(&bytes, &mut mem, regs);
            assert_eq!(out_regs[0], dst_off as u64);
            assert_eq!(out_regs[1], size);
            assert_eq!(out_regs[2], src_off as u64);
            assert_eq!(
                &mem[dst_off..dst_off + size as usize],
                &orig[src_off..src_off + size as usize],
                "mismatch for size={size}"
            );
            assert_eq!(
                &mem[..dst_off],
                &orig[..dst_off],
                "prefix clobbered size={size}"
            );
            assert_eq!(
                &mem[dst_off + size as usize..],
                &orig[dst_off + size as usize..],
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
                        .map(|res| res.changed),
                    Some(true)
                );
                let src_off = 96i64;
                let dst_off = src_off + delta;
                let mut mem: Vec<u8> = (0..256).map(|i| ((i * 53 + 7) & 0xff) as u8).collect();
                let mut expected = mem.clone();
                let slice: Vec<u8> =
                    expected[src_off as usize..(src_off + size as i64) as usize].to_vec();
                expected[dst_off as usize..(dst_off + size as i64) as usize]
                    .copy_from_slice(&slice);
                let mut regs = [0u64; 31];
                regs[2] = src_off as u64;
                regs[0] = dst_off as u64;
                regs[1] = size;
                exec_a64(&bytes, &mut mem, regs);
                assert_eq!(mem, expected, "overlap failed size={size} delta={delta}");
            }
        }
    }

    #[test]
    fn rejects_mutated_canonical_bytes_and_unknown_count() {
        let mut constants = [None; 31];
        constants[1] = Some(64);
        let mut clean = canonical(2, 0, 1, 3, 4);
        clean[8] ^= 1;
        assert_eq!(
            specialize_aarch64_vector_byte_loop(COPY_KEY, &mut clean, &constants),
            None
        );
        let mut clean2 = canonical(2, 0, 1, 3, 4);
        assert_eq!(
            specialize_aarch64_vector_byte_loop(COPY_KEY, &mut clean2, &[None; 31]),
            Some(Aarch64ByteLoopResult {
                changed: false,
                clobbered_gpr_mask: (1u32 << 3) | (1u32 << 4),
            })
        );
        assert_eq!(clean2.len(), 176);
    }

    const ZERO_KEY: MachineAlternativeKey = MachineAlternativeKey {
        family: Family::ZeroBytes,
        variant: 0,
    };

    fn run_zero_bytes(words: &[u32], dst_addr: usize, count_val: u64, mem: &mut [u8]) {
        let mut regs = [0u64; 31];
        regs[1] = dst_addr as u64;
        regs[2] = count_val;
        regs[3] = 0xdead_beef;
        let read_r = |r: usize, regs: &[u64; 31]| if r == 31 { 0 } else { regs[r] };
        let mut pc = 0usize;
        let mut flag_n = false;
        let mut flag_z = false;
        let mut flag_c = false;
        let mut flag_v = false;
        let mut steps = 0usize;
        while pc < words.len() {
            steps += 1;
            assert!(steps < 10_000, "infinite loop at pc={pc}");
            let w = words[pc];
            let mut next_pc = pc + 1;
            if w & 0xff80_0000 == 0xd280_0000 {
                let rd = (w & 31) as usize;
                let imm16 = u64::from((w >> 5) & 0xffff);
                let hw = ((w >> 21) & 3) * 16;
                if rd < 31 {
                    regs[rd] = imm16 << hw;
                }
            } else if w & 0xffe0_0000 == 0x8b00_0000 {
                let rd = (w & 31) as usize;
                let rn = ((w >> 5) & 31) as usize;
                let rm = ((w >> 16) & 31) as usize;
                regs[rd] = read_r(rn, &regs).wrapping_add(read_r(rm, &regs));
            } else if w & 0xffe0_0000 == 0xcb00_0000 {
                let rd = (w & 31) as usize;
                let rn = ((w >> 5) & 31) as usize;
                let rm = ((w >> 16) & 31) as usize;
                regs[rd] = read_r(rn, &regs).wrapping_sub(read_r(rm, &regs));
            } else if w & 0xffc0_0000 == 0x9100_0000 {
                let rd = (w & 31) as usize;
                let rn = ((w >> 5) & 31) as usize;
                let imm = u64::from((w >> 10) & 0xfff);
                regs[rd] = read_r(rn, &regs).wrapping_add(imm);
            } else if w & 0xffc0_0000 == 0xd100_0000 {
                let rd = (w & 31) as usize;
                let rn = ((w >> 5) & 31) as usize;
                let imm = u64::from((w >> 10) & 0xfff);
                regs[rd] = read_r(rn, &regs).wrapping_sub(imm);
            } else if w & 0xffc0_0000 == 0xb100_0000 {
                let rd = (w & 31) as usize;
                let rn = ((w >> 5) & 31) as usize;
                let imm = u64::from((w >> 10) & 0xfff);
                let a = read_r(rn, &regs);
                let (res, carry) = a.overflowing_add(imm);
                if rd < 31 {
                    regs[rd] = res;
                }
                flag_n = (res as i64) < 0;
                flag_z = res == 0;
                flag_c = carry;
                flag_v = false;
            } else if w & 0xffc0_001f == 0xf100_001f {
                let rn = ((w >> 5) & 31) as usize;
                let imm = u64::from((w >> 10) & 0xfff);
                let a = read_r(rn, &regs);
                let (res, borrow) = a.overflowing_sub(imm);
                flag_n = (res as i64) < 0;
                flag_z = res == 0;
                flag_c = !borrow;
                flag_v = false;
            } else if w & 0xffe0_001f == 0xeb00_001f {
                let rn = ((w >> 5) & 31) as usize;
                let rm = ((w >> 16) & 31) as usize;
                let a = read_r(rn, &regs);
                let b = read_r(rm, &regs);
                let (res, borrow) = a.overflowing_sub(b);
                flag_n = (res as i64) < 0;
                flag_z = res == 0;
                flag_c = !borrow;
                flag_v = false;
            } else if w & 0xff00_0010 == 0x5400_0000 {
                let cond = (w & 0xf) as u8;
                let imm19 = sign_extend((w >> 5) & 0x7ffff, 19);
                let taken = match cond {
                    enc::HS => flag_c,
                    enc::LO => !flag_c,
                    enc::LS => !flag_c || flag_z,
                    enc::HI => flag_c && !flag_z,
                    enc::EQ => flag_z,
                    enc::NE => !flag_z,
                    _ => panic!("unsupported cond {cond}"),
                };
                let _ = (flag_n, flag_v);
                if taken {
                    next_pc = (pc as i64 + imm19) as usize;
                }
            } else if w & 0xffc0_0000 == 0xa900_0000 {
                let imm7 = sign_extend((w >> 15) & 0x7f, 7) * 8;
                let rt1 = (w & 31) as usize;
                let rt2 = ((w >> 10) & 31) as usize;
                let rn = ((w >> 5) & 31) as usize;
                let addr = (read_r(rn, &regs) as i64 + imm7) as usize;
                mem[addr..addr + 8].copy_from_slice(&read_r(rt1, &regs).to_le_bytes());
                mem[addr + 8..addr + 16].copy_from_slice(&read_r(rt2, &regs).to_le_bytes());
            } else if w & 0xffc0_0000 == 0xf900_0000 {
                let imm = (((w >> 10) & 0xfff) * 8) as usize;
                let rt = (w & 31) as usize;
                let rn = ((w >> 5) & 31) as usize;
                let addr = read_r(rn, &regs) as usize + imm;
                mem[addr..addr + 8].copy_from_slice(&read_r(rt, &regs).to_le_bytes());
            } else if w & 0xffc0_0000 == 0xb900_0000 {
                let imm = (((w >> 10) & 0xfff) * 4) as usize;
                let rt = (w & 31) as usize;
                let rn = ((w >> 5) & 31) as usize;
                let addr = read_r(rn, &regs) as usize + imm;
                mem[addr..addr + 4].copy_from_slice(&(read_r(rt, &regs) as u32).to_le_bytes());
            } else if w & 0xffc0_0000 == 0x7900_0000 {
                let imm = (((w >> 10) & 0xfff) * 2) as usize;
                let rt = (w & 31) as usize;
                let rn = ((w >> 5) & 31) as usize;
                let addr = read_r(rn, &regs) as usize + imm;
                mem[addr..addr + 2].copy_from_slice(&(read_r(rt, &regs) as u16).to_le_bytes());
            } else if w & 0xffc0_0000 == 0x3900_0000 {
                let imm = ((w >> 10) & 0xfff) as usize;
                let rt = (w & 31) as usize;
                let rn = ((w >> 5) & 31) as usize;
                let addr = read_r(rn, &regs) as usize + imm;
                mem[addr] = read_r(rt, &regs) as u8;
            } else {
                panic!("unsupported instruction word {w:#010x} at pc={pc}");
            }
            pc = next_pc;
        }
        assert_eq!(regs[1], dst_addr as u64);
        assert_eq!(regs[2], count_val);
    }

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
            let res =
                specialize_aarch64_vector_byte_loop(ZERO_KEY, &mut bytes, &constants).unwrap();
            assert!(res.changed, "length={length} should specialize");
            assert_eq!(res.clobbered_gpr_mask & (1u32 << 9), 0);
            assert!(bytes.len() < 124, "length={length} len={}", bytes.len());
            if length <= 256 {
                assert_eq!(res.clobbered_gpr_mask, 0);
            } else {
                assert_eq!(res.clobbered_gpr_mask, 1u32 << 3);
            }
            let words: Vec<u32> = bytes
                .as_chunks::<4>()
                .0
                .iter()
                .map(|c| u32::from_le_bytes(*c))
                .collect();
            let mut mem = vec![0xaa_u8; 4200];
            let base = 16usize;
            run_zero_bytes(&words, base, length, &mut mem);
            let mut expected = vec![0xaa_u8; 4200];
            for slot in &mut expected[base..base + length as usize] {
                *slot = 0;
            }
            assert_eq!(mem, expected, "mismatch for length={length}");
        }
        // Dynamic count returns canonical clobber mask without mutating bytes.
        let mut dyn_bytes = canonical_bytes.clone();
        let dyn_res =
            specialize_aarch64_vector_byte_loop(ZERO_KEY, &mut dyn_bytes, &[None; 31]).unwrap();
        assert_eq!(
            dyn_res,
            Aarch64ByteLoopResult {
                changed: false,
                clobbered_gpr_mask: 1u32 << 3,
            }
        );
        assert_eq!(dyn_bytes, canonical_bytes);
    }
}
