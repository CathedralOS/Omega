// Folds adjacent AArch64 physical-register operations before layout:
// - self-MOV removal,
// - MUL+ADD/SUB into MADD/MSUB,
// - LSL/LSR/ASR into shifted-register ALU forms when the consumer overwrites
//   the temporary or the temporary is unconditionally overwritten right after,
// - 64-bit non-flag-setting ADD/SUB/LSL/MUL/MADD/MSUB immediately followed by
//   in-place `UBFX Xd, Xd, #0, #32` into the equivalent 32-bit `W` instruction
//   (which computes the low 32 bits and zero-extends bits 32..63 in hardware),
// - `MOVZ Rd, #0; STR{,B,H} Rd, [base, #off]...` into `STR{,B,H} ZR, ...`
//   when `Rd` is unconditionally overwritten without being read nearby,
// - `ADD Xd, Xbase, #imm; LDR{,B,H} Xd/Wd, [Xd, #off]` (always safe because
//   the load overwrites `Xd`) and `ADD Xd, Xbase, #imm; STR{,B,H} Rt, [Xd, #off]`
//   (when `Rt != Xd` and `Xd` is dead after),
// - base+offset anchor tracking to delete redundant `ADD Xd, Xbase, #imm` and
//   collapse sequences like `add x1, sp, #0x48; stp q0, q0, [x1]; add x1, sp, #0x68; stp q0, q0, [x1]`
//   into offset-addressed accesses against the existing anchor register, and
// - same-region 64-bit/32-bit store-to-load forwarding.

use crate::post_alloc_opt::FrameSlotEscapeFacts;
use crate::post_alloc_opt::aarch64::decode::{
    MemAccess, MemLoc, PairRegClass, SingleRegClass, decode_aarch64, encode_ldp_stp, gpr_or_sp,
    gpr_or_zr, match_signed_offset_pair_op, match_single_mem_op, simd_reg,
};
use crate::post_alloc_opt::aarch64::ldpstp::may_alias_loc;

const REGISTER: u32 = 31;
const WIDTH: u32 = 1 << 31;
const ADD: u32 = 0x0b00_0000;
const SUB: u32 = 0x4b00_0000;
const DEAD_SCAN_WINDOW: usize = 32;
const S2L_WINDOW: usize = 8;
#[cfg(test)]
const AARCH64_ALL_GPRS: u32 = 0x7fff_ffff;
const MAX_Q_COPY_SLOTS: usize = 8;

#[derive(Clone, Copy)]
pub(in crate::post_alloc_opt) struct Aarch64RegionHints {
    pub(in crate::post_alloc_opt) has_movz_zero: bool,
    pub(in crate::post_alloc_opt) has_add_imm: bool,
    pub(in crate::post_alloc_opt) has_add_sub_imm: bool,
    pub(in crate::post_alloc_opt) has_simd_mem: bool,
    pub(in crate::post_alloc_opt) mem_op_count: u32,
}

impl Aarch64RegionHints {
    #[cfg(test)]
    pub(in crate::post_alloc_opt) const ALL: Self = Self {
        has_movz_zero: true,
        has_add_imm: true,
        has_add_sub_imm: true,
        has_simd_mem: true,
        mem_op_count: 2,
    };

    pub(in crate::post_alloc_opt) const EMPTY: Self = Self {
        has_movz_zero: false,
        has_add_imm: false,
        has_add_sub_imm: false,
        has_simd_mem: false,
        mem_op_count: 0,
    };

    #[inline(always)]
    pub(in crate::post_alloc_opt) fn observe_word(&mut self, word: u32) {
        if (word & 0x7fff_ffe0) == 0x5280_0000 {
            self.has_movz_zero = true;
        }
        if (word & 0xff80_0000) == 0x9100_0000 {
            self.has_add_imm = true;
            self.has_add_sub_imm = true;
        } else if (word & 0xbf80_0000) == 0x9100_0000 {
            self.has_add_sub_imm = true;
        }
        // In ARMv8-A, every load/store has bit 27 = 1, bit 25 = 0 (`(word & 0x0a00_0000) == 0x0800_0000`);
        // SIMD/FP loads & stores additionally set bit 26 = 1 (`(word & 0x0e00_0000) == 0x0c00_0000`).
        if (word & 0x0a00_0000) == 0x0800_0000 {
            self.mem_op_count = self.mem_op_count.saturating_add(1);
            if (word & 0x0400_0000) != 0 {
                self.has_simd_mem = true;
            }
        }
    }
}

#[cfg(test)]
pub(in crate::post_alloc_opt) fn fold_register_operations_with_liveness(
    words: &mut [Option<u32>],
    live_gpr_at_end: u32,
) -> bool {
    fold_register_operations_with_hints(words, live_gpr_at_end, Aarch64RegionHints::ALL)
}

pub(in crate::post_alloc_opt) fn fold_register_operations_with_hints(
    words: &mut [Option<u32>],
    live_gpr_at_end: u32,
    hints: Aarch64RegionHints,
) -> bool {
    let mut previous = None;
    let mut changed = false;
    for index in 0..words.len() {
        let Some(word) = words[index] else { continue };
        // MOV Xd, Xm aliases ORR Xd, XZR, Xm. Its W counterpart clears
        // the high half of Xd, even when the register numbers match.
        if word & 0xffe0_ffe0 == 0xaa00_03e0 && word & REGISTER == (word >> 16) & REGISTER {
            words[index] = None;
            changed = true;
            continue;
        }
        if let Some((prior, producer)) = previous {
            if let Some(narrowed) = fuse_zero_extend_u32(producer, word) {
                words[prior] = Some(narrowed);
                words[index] = None;
                changed = true;
                previous = None;
                continue;
            }
            if let Some(fused) = fuse(producer, word, words, index + 1, live_gpr_at_end) {
                words[prior] = None;
                words[index] = Some(fused);
                changed = true;
                previous = None;
                continue;
            }
        }
        previous = Some((index, word));
    }
    if hints.has_movz_zero && hints.mem_op_count > 0 {
        changed |= fold_zero_stores(words, live_gpr_at_end);
    }
    if hints.has_add_imm && hints.mem_op_count > 0 {
        for _ in 0..4 {
            if !fold_add_memory_offsets(words, live_gpr_at_end) {
                break;
            }
            changed = true;
        }
    }
    if hints.has_add_sub_imm {
        changed |= fold_address_anchors(words, live_gpr_at_end);
    }
    if hints.mem_op_count >= 2 {
        changed |= fold_redundant_zero_stores(words);
        changed |= fold_store_to_load(words);
    }
    changed
}

fn fuse(
    producer: u32,
    consumer: u32,
    words: &[Option<u32>],
    after_consumer: usize,
    live_gpr_at_end: u32,
) -> Option<u32> {
    let temporary = producer & REGISTER;
    let destination = consumer & REGISTER;
    if temporary == REGISTER || destination == REGISTER || (producer ^ consumer) & WIDTH != 0 {
        return None;
    }
    // Only plain, unshifted, non-flag-setting register forms. SUB must
    // subtract the temporary. Both inputs reading it would need two folds.
    let operation = consumer & 0x7fe0_fc00;
    if !matches!(
        operation,
        ADD | SUB | 0x0a00_0000 | 0x2a00_0000 | 0x4a00_0000
    ) {
        return None;
    }
    let left = (consumer >> 5) & REGISTER;
    let right = (consumer >> 16) & REGISTER;
    let other = match (left == temporary, right == temporary) {
        (false, true) => left,
        (true, false) if operation != SUB => right,
        _ => return None,
    };
    if destination != temporary
        && !is_gpr_dead_after(words, after_consumer, temporary, live_gpr_at_end)
    {
        return None;
    }

    // CSET Rd, cond is CSINC Rd, ZR, ZR, invert(cond). Fuse with plain ADD into
    // CSINC Rd, Ra, Ra, invert(cond) (rejecting AL=14 and NV=15).
    if operation == ADD && producer & 0x7fff_0fe0 == 0x1a9f_07e0 {
        let inv_cond = (producer >> 12) & 0xf;
        if inv_cond < 14 {
            return Some(
                (consumer & WIDTH)
                    | 0x1a80_0400
                    | (other << 16)
                    | (inv_cond << 12)
                    | (other << 5)
                    | destination,
            );
        }
    }

    // MUL is MADD with Ra = ZR. MSUB computes Ra - Rn * Rm.
    if producer & 0x7fe0_fc00 == 0x1b00_7c00 {
        let subtract = match operation {
            ADD => 0,
            SUB => 1 << 15,
            _ => return None,
        };
        return Some(
            (producer & !(REGISTER | (REGISTER << 10))) | (other << 10) | destination | subtract,
        );
    }
    let source = (producer >> 5) & REGISTER;
    let shift = shifted_operand(producer)?;
    Some((consumer & (WIDTH | REGISTER)) | operation | (other << 5) | (source << 16) | shift)
}

/// Only the LSL/LSR/ASR aliases of UBFM/SBFM shift the entire operand.
/// Match sf and N together and reject reserved W-form immediate bits.
fn shifted_operand(word: u32) -> Option<u32> {
    let width = if word & WIDTH == 0 { 32 } else { 64 };
    let rotate = (word >> 16) & 63;
    let end = (word >> 10) & 63;
    if rotate == 0 || rotate >= width {
        return None;
    }
    match word & 0xffc0_0000 {
        0xd340_0000 | 0x5300_0000 if end + 1 == rotate => Some((width - rotate) << 10),
        0xd340_0000 | 0x5300_0000 if end + 1 == width => Some((1 << 22) | (rotate << 10)),
        0x9340_0000 | 0x1300_0000 if end + 1 == width => Some((2 << 22) | (rotate << 10)),
        _ => None,
    }
}

/// Fuse a 64-bit non-flag-setting arithmetic/shift/multiply immediately followed
/// by an in-place `UBFX Xd, Xd, #0, #32` (`0xd340_7c00 | (d << 5) | d`) into the
/// equivalent 32-bit `W` instruction, which zero-extends into `Xd` in hardware.
fn fuse_zero_extend_u32(producer: u32, consumer: u32) -> Option<u32> {
    if consumer & 0xffff_fc00 != 0xd340_7c00 {
        return None;
    }
    let rd = consumer & REGISTER;
    let rn = (consumer >> 5) & REGISTER;
    if rd == REGISTER || rd != rn || producer & REGISTER != rd || producer & WIDTH == 0 {
        return None;
    }
    // ADD / SUB shifted register (non-flag-setting, LSL shift amount < 32).
    if producer & 0xbfe0_0000 == 0x8b00_0000 {
        let shift_amount = (producer >> 10) & 0x3f;
        return (shift_amount < 32).then_some(producer & !WIDTH);
    }
    // ADD / SUB immediate (non-flag-setting; rn=31 is SP, not WZR).
    if producer & 0xbf80_0000 == 0x9100_0000 {
        let source = (producer >> 5) & REGISTER;
        return (source != REGISTER).then_some(producer & !WIDTH);
    }
    // LSL Xd, Xn, #k (UBFM Xd, Xn, #64-k, #63-k) for 0 < k < 32.
    if producer & 0xffc0_0000 == 0xd340_0000 {
        let immr = (producer >> 16) & 0x3f;
        let imms = (producer >> 10) & 0x3f;
        if immr > 32 && imms + 1 == immr {
            let shift_width = 64 - immr;
            let source = (producer >> 5) & REGISTER;
            return Some(
                0x5300_0000
                    | ((32 - shift_width) << 16)
                    | ((31 - shift_width) << 10)
                    | (source << 5)
                    | rd,
            );
        }
        return None;
    }
    // MADD/MSUB/MUL (register 31 is ZR in both widths).
    if producer & 0xffe0_0000 == 0x9b00_0000 {
        return Some(producer & !WIDTH);
    }
    None
}

fn next_active(words: &[Option<u32>], start: usize) -> Option<(usize, u32)> {
    let mut index = start;
    while index < words.len() {
        if let Some(word) = words[index] {
            return Some((index, word));
        }
        index += 1;
    }
    None
}

/// True when GPR `reg` (`0..=30`) is unconditionally overwritten without first
/// being read within the next `DEAD_SCAN_WINDOW` active straight-line
/// instructions, or reaches the region exit where `live_gpr_at_end` proves it
/// dead. Fails closed on barriers, unknown opcodes, reads, and window
/// exhaustion before the region exit.
fn is_gpr_dead_after(
    words: &[Option<u32>],
    start: usize,
    register: u32,
    live_gpr_at_end: u32,
) -> bool {
    if register == REGISTER {
        return false;
    }
    let mask = gpr_or_zr(register);
    let mut seen = 0usize;
    let mut index = start;
    while index < words.len() {
        if seen >= DEAD_SCAN_WINDOW {
            return false;
        }
        let Some(word) = words[index] else {
            index += 1;
            continue;
        };
        seen += 1;
        let decoded = decode_aarch64(word);
        if decoded.is_barrier {
            return false;
        }
        if (decoded.reads & mask) != 0 {
            return false;
        }
        if (decoded.writes & mask) != 0 {
            return true;
        }
        index += 1;
    }
    (live_gpr_at_end & (1u32 << register)) == 0
}

/// Rewrite `MOVZ Rd, #0; STR{,B,H}/STP Rd, ...` into `STR{,B,H}/STP ZR, ...`
/// and delete the dead `MOVZ` when `Rd` is unconditionally overwritten without
/// being read afterward (or dead at region exit per `live_gpr_at_end`).
fn fold_zero_stores(words: &mut [Option<u32>], live_gpr_at_end: u32) -> bool {
    let mut changed = false;
    let mut index = 0;
    while index < words.len() {
        let Some(mov) = words[index] else {
            index += 1;
            continue;
        };
        // MOVZ Wd/Xd, #0, lsl #0 (`0x5280_0000` / `0xd280_0000`).
        if mov & 0x7fff_ffe0 != 0x5280_0000 {
            index += 1;
            continue;
        }
        let register = mov & REGISTER;
        if register == REGISTER {
            index += 1;
            continue;
        }
        let mask = gpr_or_zr(register);
        let mut cursor = index + 1;
        let mut seen = 0usize;
        let mut store_count = 0usize;
        let mut dead_after = false;
        let mut last_store_pos = index;
        while cursor < words.len() && seen < DEAD_SCAN_WINDOW {
            let Some(word) = words[cursor] else {
                cursor += 1;
                continue;
            };
            seen += 1;
            // Unsigned-offset integer STR / STRB / STRH (`0x3900_0000`).
            if word & 0x3fc0_0000 == 0x3900_0000 {
                let rt = word & REGISTER;
                let base = (word >> 5) & REGISTER;
                if rt == register {
                    if base == register {
                        break;
                    }
                    store_count += 1;
                    last_store_pos = cursor;
                    cursor += 1;
                    continue;
                }
            }
            // Signed-offset integer STP W/X (`0x2900_0000` / `0xa900_0000`).
            if matches!(word & 0xffc0_0000, 0x2900_0000 | 0xa900_0000) {
                let rt1 = word & REGISTER;
                let base = (word >> 5) & REGISTER;
                let rt2 = (word >> 10) & REGISTER;
                if rt1 == register || rt2 == register {
                    if base == register {
                        break;
                    }
                    store_count += 1;
                    last_store_pos = cursor;
                    cursor += 1;
                    continue;
                }
            }
            let decoded = decode_aarch64(word);
            if decoded.is_barrier || (decoded.reads & mask) != 0 {
                break;
            }
            if (decoded.writes & mask) != 0 {
                dead_after = true;
                break;
            }
            cursor += 1;
        }
        if cursor >= words.len()
            && seen < DEAD_SCAN_WINDOW
            && (live_gpr_at_end & (1u32 << register)) == 0
        {
            dead_after = true;
        }
        if store_count > 0 && dead_after {
            let mut rewrite = index + 1;
            while rewrite <= last_store_pos {
                if let Some(word) = words[rewrite] {
                    if word & 0x3fc0_0000 == 0x3900_0000 && (word & REGISTER) == register {
                        words[rewrite] = Some(word | REGISTER);
                    } else if matches!(word & 0xffc0_0000, 0x2900_0000 | 0xa900_0000) {
                        let mut updated = word;
                        if (updated & REGISTER) == register {
                            updated |= REGISTER;
                        }
                        if ((updated >> 10) & REGISTER) == register {
                            updated |= REGISTER << 10;
                        }
                        if updated != word {
                            words[rewrite] = Some(updated);
                        }
                    }
                }
                rewrite += 1;
            }
            words[index] = None;
            changed = true;
            index = cursor;
        } else {
            index += 1;
        }
    }
    changed
}

/// Fold `ADD Xd, Xbase, #imm[, lsl #12]` into a consecutive run of
/// unsigned-offset `LDR{,B,H}` / `STR{,B,H}` accesses using `Xd` as base
/// (when either the final access overwrites `Xd`, or `Xd` is dead afterward).
/// Running to a bounded fixed point collapses 3-word `add lsl #12; add lo; mem`
/// chains into a single instruction.
fn fold_add_memory_offsets(words: &mut [Option<u32>], live_gpr_at_end: u32) -> bool {
    const MAX_RUN: usize = 8;
    let mut changed = false;
    let mut index = 0;
    while index < words.len() {
        let Some(add) = words[index] else {
            index += 1;
            continue;
        };
        if add & 0xff80_0000 != 0x9100_0000 {
            index += 1;
            continue;
        }
        let add_dst = add & REGISTER;
        let add_base = (add >> 5) & REGISTER;
        if add_dst == REGISTER {
            index += 1;
            continue;
        }
        let raw_add = (add >> 10) & 0xfff;
        let add_off = if add & (1 << 22) != 0 {
            raw_add << 12
        } else {
            raw_add
        };
        let mut cursor = index + 1;
        let mut positions = [0usize; MAX_RUN];
        let mut rewritten = [0u32; MAX_RUN];
        let mut count = 0usize;
        let mut killed_by_last = false;
        let mut ok = true;
        while count < MAX_RUN
            && let Some((position, mem)) = next_active(words, cursor)
        {
            if !matches!(mem & 0x3fc0_0000, 0x3900_0000 | 0x3940_0000) {
                break;
            }
            let mem_rt = mem & REGISTER;
            let mem_base = (mem >> 5) & REGISTER;
            if mem_base != add_dst {
                break;
            }
            let is_load = mem & 0x0040_0000 != 0;
            if !is_load && mem_rt == add_dst {
                ok = false;
                break;
            }
            let scale = 1u32 << (mem >> 30);
            let mem_off = ((mem >> 10) & 0xfff) * scale;
            let Some(total) = add_off.checked_add(mem_off) else {
                ok = false;
                break;
            };
            if !total.is_multiple_of(scale) || total / scale > 0xfff {
                ok = false;
                break;
            }
            positions[count] = position;
            rewritten[count] = (mem & 0xffc0_001f) | ((total / scale) << 10) | (add_base << 5);
            count += 1;
            cursor = position + 1;
            if is_load && mem_rt == add_dst {
                killed_by_last = true;
                break;
            }
            // If an earlier load overwrites `add_base`, later ops in the run
            // would read a modified base if rewritten.
            if is_load && add_base != REGISTER && mem_rt == add_base {
                break;
            }
        }
        if ok
            && count > 0
            && (killed_by_last || is_gpr_dead_after(words, cursor, add_dst, live_gpr_at_end))
        {
            words[index] = None;
            for slot in 0..count {
                words[positions[slot]] = Some(rewritten[slot]);
            }
            changed = true;
            index = cursor;
        } else {
            index += 1;
        }
    }
    changed
}

fn zero_store_range(word: u32) -> Option<(u32, i64, i64)> {
    // Unsigned-offset integer STR / STRB / STRH with Rt == ZR (31).
    if word & 0x3fc0_001f == 0x3900_001f {
        let base = (word >> 5) & REGISTER;
        let scale = 1_i64 << (word >> 30);
        let imm12 = ((word >> 10) & 0xfff) as i64;
        return Some((base, imm12 * scale, scale));
    }
    // Signed-offset integer STP W/X with both Rt1 == ZR and Rt2 == ZR.
    if matches!(word & 0xffc0_7c1f, 0x2900_7c1f | 0xa900_7c1f) {
        let base = (word >> 5) & REGISTER;
        let scale = if (word >> 31) != 0 { 8_i64 } else { 4_i64 };
        let raw = ((word >> 15) & 0x7f) as i64;
        let simm7 = if raw >= 64 { raw - 128 } else { raw };
        return Some((base, simm7 * scale, scale * 2));
    }
    None
}

/// Delete zero stores (`str{,w,h,b} zr` / `stp zr, zr`) whose entire byte range
/// is already covered by an earlier zero store off the same unmodified base.
fn fold_redundant_zero_stores(words: &mut [Option<u32>]) -> bool {
    const WINDOW: usize = 8;
    let mut changed = false;
    let word_count = words.len();
    for first_index in 0..word_count {
        let Some(first) = words[first_index] else {
            continue;
        };
        let Some((base, off1, size1)) = zero_store_range(first) else {
            continue;
        };
        let Some(end1) = off1.checked_add(size1) else {
            continue;
        };
        let base_mask = gpr_or_sp(base);
        let loc1 = MemLoc::BaseOffset {
            base: base as u8,
            offset: off1,
            size: size1 as u8,
        };
        let mut seen = 0usize;
        let mut next_index = first_index + 1;
        while next_index < word_count && seen < WINDOW {
            let Some(word) = words[next_index] else {
                next_index += 1;
                continue;
            };
            seen += 1;
            if let Some((base2, off2, size2)) = zero_store_range(word)
                && base2 == base
                && let Some(end2) = off2.checked_add(size2)
                && off2 >= off1
                && end2 <= end1
            {
                words[next_index] = None;
                changed = true;
                next_index += 1;
                continue;
            }
            let decoded = decode_aarch64(word);
            if decoded.is_barrier || (decoded.writes & base_mask) != 0 {
                break;
            }
            if let MemAccess::Store(other_loc) | MemAccess::ReadModifyWrite(other_loc) = decoded.mem
                && may_alias_loc(other_loc, loc1)
            {
                break;
            }
            next_index += 1;
        }
    }
    changed
}

fn decode_add_sub_imm64(word: u32) -> Option<(u32, u32, i64)> {
    // Non-flag-setting 64-bit ADD/SUB immediate (`lsl #0` or `lsl #12`).
    if word & 0xbf80_0000 != 0x9100_0000 {
        return None;
    }
    let rd = word & REGISTER;
    let rn = (word >> 5) & REGISTER;
    let raw = ((word >> 10) & 0xfff) as i64;
    let mag = if word & (1 << 22) != 0 {
        raw << 12
    } else {
        raw
    };
    let delta = if word & (1 << 30) != 0 { -mag } else { mag };
    Some((rd, rn, delta))
}

fn rewrite_unsigned_single(word: u32, new_base: u32, new_off: i64) -> Option<(u32, bool, u32)> {
    let scale = match word & 0xffc0_0000 {
        0x3900_0000 | 0x3940_0000 => 1_i64,
        0x7900_0000 | 0x7940_0000 => 2_i64,
        0xb900_0000 | 0xb940_0000 | 0xbd00_0000 | 0xbd40_0000 => 4_i64,
        0xf900_0000 | 0xf940_0000 | 0xfd00_0000 | 0xfd40_0000 => 8_i64,
        0x3d80_0000 | 0x3dc0_0000 => 16_i64,
        _ => return None,
    };
    if new_off < 0 || new_off % scale != 0 {
        return None;
    }
    let scaled = new_off / scale;
    if scaled > 0xfff {
        return None;
    }
    let is_load = (word & 0x0040_0000) != 0;
    let rt = word & REGISTER;
    let rewritten = (word & 0xffc0_001f) | ((scaled as u32) << 10) | (new_base << 5);
    Some((rewritten, is_load, rt))
}

fn rewrite_mem_with_base(
    word: u32,
    expected_base: u32,
    new_base: u32,
    base_delta: i64,
) -> Option<(u32, bool, bool)> {
    // Returns `(rewritten_word, is_load, overwrites_expected_base)`.
    if let Some(mem_op) = match_signed_offset_pair_op(word)
        && mem_op.rn == expected_base
    {
        if !mem_op.is_load
            && mem_op.class.is_gpr()
            && (mem_op.rt1 == expected_base || mem_op.rt2 == expected_base)
        {
            return None;
        }
        let new_off = mem_op.offset.checked_add(base_delta)?;
        let rewritten = encode_ldp_stp(
            mem_op.is_load,
            mem_op.class,
            mem_op.rt1,
            mem_op.rt2,
            new_base,
            new_off,
        )?;
        let overwrites_expected = mem_op.is_load
            && mem_op.class.is_gpr()
            && (mem_op.rt1 == expected_base || mem_op.rt2 == expected_base);
        return Some((rewritten, mem_op.is_load, overwrites_expected));
    }
    if let Some(mem_op) = match_single_mem_op(word)
        && mem_op.rn == expected_base
    {
        let new_off = mem_op.offset.checked_add(base_delta)?;
        let (rewritten, is_load, rt) = rewrite_unsigned_single(word, new_base, new_off)?;
        let overwrites_expected = is_load && mem_op.class.is_gpr() && rt == expected_base;
        let writes_or_reads_expected = mem_op.class.is_gpr() && rt == expected_base;
        if !is_load && writes_or_reads_expected {
            return None;
        }
        return Some((rewritten, is_load, overwrites_expected));
    }
    None
}

fn invalidate_anchor(anchors: &mut [Option<(u32, i64)>; 31], register: u32) {
    if register < 31 {
        anchors[register as usize] = None;
    }
    for entry in anchors.iter_mut() {
        if let Some((base, _)) = *entry
            && base == register
        {
            *entry = None;
        }
    }
}

/// Track straight-line `(base, offset)` values held in GPRs to:
/// 1. delete redundant `ADD/SUB Xd, Xn, #imm` that recompute the exact value
///    already in `Xd`, and
/// 2. fold `ADD/SUB Xd, Xn, #imm; mem [Xd, #off]` onto an existing anchor
///    register (including `Xd` itself when `Xd` is dead after the access),
///    collapsing chains like `add x1, sp, #0x48; stp q0, q0, [x1]; add x1, sp, #0x68; stp q0, q0, [x1]`.
fn fold_address_anchors(words: &mut [Option<u32>], live_gpr_at_end: u32) -> bool {
    let mut anchors: [Option<(u32, i64)>; 31] = [None; 31];
    let mut changed = false;
    let mut index = 0;
    while index < words.len() {
        let Some(word) = words[index] else {
            index += 1;
            continue;
        };
        if let Some((rd, rn, delta)) = decode_add_sub_imm64(word)
            && rd != REGISTER
        {
            let resolved = if rn < 31 {
                match anchors[rn as usize] {
                    Some((root, base_off)) => base_off
                        .checked_add(delta)
                        .map(|resolved_offset| (root, resolved_offset)),
                    None => Some((rn, delta)),
                }
            } else {
                Some((rn, delta))
            };
            if let Some((root, new_off)) = resolved {
                // Case 1: `Xd` already holds the exact `(root, new_off)`.
                if anchors[rd as usize] == Some((root, new_off)) {
                    words[index] = None;
                    changed = true;
                    index += 1;
                    continue;
                }
                // Case 2: Reuse `Xd`'s own anchor for an immediately following
                // memory op when `Xd` is dead after (or overwritten by a load).
                if let Some((old_root, old_off)) = anchors[rd as usize]
                    && old_root == root
                    && let Some(base_delta) = new_off.checked_sub(old_off)
                    && let Some((mem_pos, mem_word)) = next_active(words, index + 1)
                    && let Some((rewritten, _is_load, overwrites_rd)) =
                        rewrite_mem_with_base(mem_word, rd, rd, base_delta)
                    && (overwrites_rd || is_gpr_dead_after(words, mem_pos + 1, rd, live_gpr_at_end))
                {
                    words[index] = None;
                    words[mem_pos] = Some(rewritten);
                    changed = true;
                    index += 1;
                    continue;
                }
                // Case 3: Reuse another register holding `(root, other_off)` for
                // an immediately following memory op when `Xd` is dead after.
                if let Some((mem_pos, mem_word)) = next_active(words, index + 1) {
                    let mut folded_other = false;
                    for (cand, entry) in anchors.iter().enumerate() {
                        let cand = cand as u32;
                        if cand == rd {
                            continue;
                        }
                        if let Some((other_root, other_off)) = *entry
                            && other_root == root
                            && let Some(base_delta) = new_off.checked_sub(other_off)
                            && let Some((rewritten, _is_load, overwrites_rd)) =
                                rewrite_mem_with_base(mem_word, rd, cand, base_delta)
                            && (overwrites_rd
                                || is_gpr_dead_after(words, mem_pos + 1, rd, live_gpr_at_end))
                        {
                            // For stores, ensure `cand` isn't clobbered before `mem_pos`
                            // (adjacent, so guaranteed) and `rd` is not stored as data
                            // (already rejected by `rewrite_mem_with_base`).
                            // For `ldp` where `rd` is written as `rt1`/`rt2`, `overwrites_rd` is true.
                            words[index] = None;
                            words[mem_pos] = Some(rewritten);
                            anchors[rd as usize] = None;
                            changed = true;
                            folded_other = true;
                            break;
                        }
                    }
                    if folded_other {
                        index += 1;
                        continue;
                    }
                }
                // Case 4: Record new anchor (never self-referential).
                invalidate_anchor(&mut anchors, rd);
                if root != rd {
                    anchors[rd as usize] = Some((root, new_off));
                }
                index += 1;
                continue;
            }
        }
        let decoded = decode_aarch64(word);
        if decoded.is_barrier {
            anchors = [None; 31];
            index += 1;
            continue;
        }
        let mut writes = decoded.writes & 0xffff_ffff;
        while writes != 0 {
            let bit = writes.trailing_zeros();
            invalidate_anchor(&mut anchors, bit);
            writes &= writes - 1;
        }
        index += 1;
    }
    changed
}

/// Forward same-region 64-bit and 32-bit unsigned-offset stores to subsequent
/// matching loads from both single stores (`STR X/W`) and pair stores (`STP X/W`).
/// - 64-bit same-reg (`str xA, [m]; ldr xA, [m]` or `stp xA, xC, [m]; ldr xA, [m]`): deletes the redundant load.
/// - 64-bit diff-reg (`str xA, [m]; ldr xB, [m]`): rewrites load to `mov xB, xA`.
/// - 32-bit (`str wA, [m]; ldr wB, [m]`): rewrites load to `mov wB, wA`
///   (preserves exact hardware zero-extension into bits 32..63 while eliminating
///   store-to-load forwarding latency).
pub(in crate::post_alloc_opt) fn fold_store_to_load(words: &mut [Option<u32>]) -> bool {
    #[derive(Clone, Copy)]
    struct ForwardSlot {
        class: SingleRegClass,
        rn: u32,
        offset: i64,
        rt: u32,
        loc: MemLoc,
        watch_mask: u128,
    }

    let mut changed = false;
    let len = words.len();
    for store_index in 0..len {
        let Some(store_word) = words[store_index] else {
            continue;
        };
        let mut slots: [Option<ForwardSlot>; 2] = [None, None];
        if matches!(store_word & 0xffc0_0000, 0xf900_0000 | 0xb900_0000)
            && let Some(store) = match_single_mem_op(store_word)
        {
            slots[0] = Some(ForwardSlot {
                class: store.class,
                rn: store.rn,
                offset: store.offset,
                rt: store.rt,
                loc: MemLoc::BaseOffset {
                    base: store.rn as u8,
                    offset: store.offset,
                    size: store.class.size_bytes(),
                },
                watch_mask: gpr_or_sp(store.rn) | gpr_or_zr(store.rt),
            });
        } else if let Some(pair) = match_signed_offset_pair_op(store_word)
            && !pair.is_load
        {
            let single_class = match pair.class {
                PairRegClass::X => Some(SingleRegClass::X),
                PairRegClass::W => Some(SingleRegClass::W),
                PairRegClass::S | PairRegClass::D | PairRegClass::Q => None,
            };
            if let Some(class) = single_class {
                let stride = pair.class.stride_bytes();
                let base_mask = gpr_or_sp(pair.rn);
                slots[0] = Some(ForwardSlot {
                    class,
                    rn: pair.rn,
                    offset: pair.offset,
                    rt: pair.rt1,
                    loc: MemLoc::BaseOffset {
                        base: pair.rn as u8,
                        offset: pair.offset,
                        size: class.size_bytes(),
                    },
                    watch_mask: base_mask | gpr_or_zr(pair.rt1),
                });
                slots[1] = Some(ForwardSlot {
                    class,
                    rn: pair.rn,
                    offset: pair.offset + stride,
                    rt: pair.rt2,
                    loc: MemLoc::BaseOffset {
                        base: pair.rn as u8,
                        offset: pair.offset + stride,
                        size: class.size_bytes(),
                    },
                    watch_mask: base_mask | gpr_or_zr(pair.rt2),
                });
            }
        }
        if slots[0].is_none() && slots[1].is_none() {
            continue;
        }
        let mut seen = 0usize;
        let mut scan_index = store_index + 1;
        while scan_index < len && seen < S2L_WINDOW {
            let Some(word) = words[scan_index] else {
                scan_index += 1;
                continue;
            };
            seen += 1;
            let decoded = decode_aarch64(word);
            if decoded.is_barrier {
                break;
            }
            if matches!(word & 0xffc0_0000, 0xf940_0000 | 0xb940_0000)
                && let Some(load) = match_single_mem_op(word)
                && load.rt != REGISTER
            {
                let mut matched_slot = None;
                for slot in slots.iter().flatten() {
                    if load.class == slot.class && load.rn == slot.rn && load.offset == slot.offset
                    {
                        matched_slot = Some(*slot);
                        break;
                    }
                }
                if let Some(slot) = matched_slot {
                    match slot.class {
                        SingleRegClass::X => {
                            if load.rt == slot.rt {
                                words[scan_index] = None;
                            } else {
                                words[scan_index] = Some(0xaa00_03e0 | (slot.rt << 16) | load.rt);
                            }
                            changed = true;
                        }
                        SingleRegClass::W => {
                            words[scan_index] = Some(0x2a00_03e0 | (slot.rt << 16) | load.rt);
                            changed = true;
                        }
                        SingleRegClass::B
                        | SingleRegClass::H
                        | SingleRegClass::S
                        | SingleRegClass::D
                        | SingleRegClass::Q => {}
                    }
                    let load_mask = gpr_or_zr(load.rt);
                    for active in &mut slots {
                        if let Some(slot) = active
                            && (load_mask & slot.watch_mask) != 0
                        {
                            *active = None;
                        }
                    }
                    if slots[0].is_none() && slots[1].is_none() {
                        break;
                    }
                    scan_index += 1;
                    continue;
                }
            }
            for active in &mut slots {
                if let Some(slot) = active {
                    if (decoded.writes & slot.watch_mask) != 0 {
                        *active = None;
                    } else if let MemAccess::Store(other_loc)
                    | MemAccess::ReadModifyWrite(other_loc) = decoded.mem
                        && may_alias_loc(other_loc, slot.loc)
                    {
                        *active = None;
                    }
                }
            }
            if slots[0].is_none() && slots[1].is_none() {
                break;
            }
            scan_index += 1;
        }
    }
    changed
}

fn unsigned_load_scale(word: u32) -> Option<(i64, bool)> {
    // Returns `(size_bytes, is_gpr)` for unsigned-offset sub-16B loads.
    match word & 0xffc0_0000 {
        0x3940_0000 | 0x3980_0000 | 0x39c0_0000 => Some((1, true)), // ldrb / ldrsb x / ldrsb w
        0x7940_0000 | 0x7980_0000 | 0x79c0_0000 => Some((2, true)), // ldrh / ldrsh x / ldrsh w
        0xb940_0000 | 0xb980_0000 => Some((4, true)),               // ldr w / ldrsw x
        0xbd40_0000 => Some((4, false)),                            // ldr s
        0xf940_0000 => Some((8, true)),                             // ldr x
        0xfd40_0000 => Some((8, false)),                            // ldr d
        _ => None,
    }
}

fn rewrite_unsigned_load(word: u32, new_base: u32, new_off: i64) -> Option<u32> {
    let (scale, _is_gpr) = unsigned_load_scale(word)?;
    if new_off < 0 || new_off % scale != 0 {
        return None;
    }
    let scaled = new_off / scale;
    if scaled > 0xfff {
        return None;
    }
    Some((word & 0xffc0_001f) | ((scaled as u32) << 10) | (new_base << 5))
}

/// Eliminate Apple Silicon M4 `str q -> ldr` partial-width store-to-load
/// forwarding (STLF) stalls in two zero-`umov`/zero-`smov` ways:
/// 1. When a 16-byte copy `ldr qV, [src_base, #src_off]; str qV, [dst_base, #dst_off]`
///    is followed by a narrower unsigned-offset load from `[dst_base, #dst_off + delta]`
///    (even after `qV` is overwritten by the next copy chunk), rewrite the load
///    to read directly from `[src_base, #src_off + delta]` when `src` and `dst`
///    cannot alias (disjoint same-base offsets or non-escaping SP destination)
///    and no intervening write/store invalidates either range or base.
/// 2. Otherwise, when a 16-byte store `str qV, [dst_base, #dst_off]` is followed
///    by `ldr xD, [dst_base, #dst_off + {0, 8}]` or `ldr wD, [dst_base, #dst_off]`
///    while `qV` is unmodified and no aliasing store intervenes, forward directly
///    via `fmov xD, dV` / `mov xD, vV.d[1]` / `fmov wD, sV`.
pub(in crate::post_alloc_opt) fn fold_q_copy_loads(
    words: &mut [Option<u32>],
    escape: &FrameSlotEscapeFacts,
) -> bool {
    #[derive(Clone, Copy)]
    struct PendingQLoad {
        src_base: u32,
        src_off: i64,
        src_loc: MemLoc,
        watch_mask: u128,
    }

    #[derive(Clone, Copy)]
    struct QCopySlot {
        src_base: u32,
        src_off: i64,
        src_loc: MemLoc,
        dst_base: u32,
        dst_off: i64,
        dst_loc: MemLoc,
        watch_mask: u128,
    }

    #[derive(Clone, Copy)]
    struct PendingQStore {
        vreg: u32,
        dst_base: u32,
        dst_off: i64,
        dst_loc: MemLoc,
        watch_mask: u128,
    }

    let mut pending_loads: [Option<PendingQLoad>; 32] = [None; 32];
    let mut copy_slots: [Option<QCopySlot>; MAX_Q_COPY_SLOTS] = [None; MAX_Q_COPY_SLOTS];
    let mut next_copy_slot = 0usize;
    let mut pending_stores: [Option<PendingQStore>; MAX_Q_COPY_SLOTS] = [None; MAX_Q_COPY_SLOTS];
    let mut next_store_slot = 0usize;
    let mut changed = false;

    for word_slot in words.iter_mut() {
        let Some(word) = *word_slot else {
            continue;
        };

        // Try rewriting a sub-lane unsigned-offset load before updating state.
        if let Some((load_size, is_gpr)) = unsigned_load_scale(word)
            && let Some(load) = match_single_mem_op(word).or_else(|| {
                // Signed-extend unsigned-offset loads (`ldrsw`/`ldrsh`/`ldrsb`)
                // are not returned by `match_single_mem_op`.
                let rt = word & REGISTER;
                let rn = (word >> 5) & REGISTER;
                let imm12 = ((word >> 10) & 0xfff) as i64;
                Some(crate::post_alloc_opt::aarch64::decode::SingleMemOp {
                    is_load: true,
                    class: match load_size {
                        1 => SingleRegClass::B,
                        2 => SingleRegClass::H,
                        4 => SingleRegClass::W,
                        _ => SingleRegClass::X,
                    },
                    rt,
                    rn,
                    offset: imm12 * load_size,
                })
            })
        {
            let mut rewritten_word = None;
            // Prefer exact copy-source forwarding (handles all widths 1/2/4/8B
            // and survives subsequent overwrites of `qV` during multi-Q copies).
            for slot in copy_slots.iter().flatten() {
                if load.rn == slot.dst_base
                    && load.offset >= slot.dst_off
                    && let Some(load_end) = load.offset.checked_add(load_size)
                    && let Some(dst_end) = slot.dst_off.checked_add(16)
                    && load_end <= dst_end
                {
                    let delta = load.offset - slot.dst_off;
                    if let Some(new_off) = slot.src_off.checked_add(delta)
                        && let Some(candidate) = rewrite_unsigned_load(word, slot.src_base, new_off)
                    {
                        rewritten_word = Some(candidate);
                        break;
                    }
                }
            }
            // Fallback for non-copy `str qV -> ldr x/w` at lane offset 0 or 8
            // when `qV` is still unmodified (strictly `fmov`/`mov.d`, zero `umov`/`smov`).
            if rewritten_word.is_none() && is_gpr && load.rt != REGISTER {
                let opcode = word & 0xffc0_0000;
                for slot in pending_stores.iter().flatten() {
                    if load.rn == slot.dst_base {
                        let delta = load.offset - slot.dst_off;
                        if opcode == 0xf940_0000 && delta == 0 {
                            // fmov xD, dV
                            rewritten_word = Some(0x9e66_0000 | (slot.vreg << 5) | load.rt);
                            break;
                        }
                        if opcode == 0xf940_0000 && delta == 8 {
                            // mov xD, vV.d[1]
                            rewritten_word = Some(0x4e18_3c00 | (slot.vreg << 5) | load.rt);
                            break;
                        }
                        if opcode == 0xb940_0000 && delta == 0 {
                            // fmov wD, sV
                            rewritten_word = Some(0x1e26_0000 | (slot.vreg << 5) | load.rt);
                            break;
                        }
                    }
                }
            }
            if let Some(new_word) = rewritten_word {
                *word_slot = Some(new_word);
                changed = true;
            }
        }

        let decoded = decode_aarch64(word);
        if decoded.is_barrier {
            pending_loads = [None; 32];
            copy_slots = [None; MAX_Q_COPY_SLOTS];
            pending_stores = [None; MAX_Q_COPY_SLOTS];
            continue;
        }

        let q_store = if (word & 0xffc0_0000) == 0x3d80_0000 {
            match_single_mem_op(word)
        } else {
            None
        };
        let q_load = if (word & 0xffc0_0000) == 0x3dc0_0000 {
            match_single_mem_op(word)
        } else {
            None
        };

        let q_store_is_non_escaping_sp = q_store.is_some_and(|store| {
            store.rn == REGISTER && escape.is_range_non_escaping(store.offset, 16)
        });
        let single_store_is_non_escaping_sp = matches!(
            decoded.mem,
            MemAccess::Store(MemLoc::BaseOffset { base, offset, size })
                | MemAccess::ReadModifyWrite(MemLoc::BaseOffset { base, offset, size })
                if u32::from(base) == REGISTER && escape.is_range_non_escaping(offset, size)
        );

        // Invalidate existing entries affected by register writes or aliasing stores.
        for (vreg, entry) in pending_loads.iter_mut().enumerate() {
            if let Some(load_state) = *entry {
                let writes_vreg = (decoded.writes & simd_reg(vreg as u32)) != 0;
                let writes_base = (decoded.writes & load_state.watch_mask) != 0;
                let skip_non_escaping_sp_store =
                    q_store_is_non_escaping_sp && load_state.src_base != REGISTER;
                let aliases_store = !skip_non_escaping_sp_store
                    && matches!(
                        decoded.mem,
                        MemAccess::Store(other_loc) | MemAccess::ReadModifyWrite(other_loc)
                            if may_alias_loc(other_loc, load_state.src_loc)
                    );
                if writes_vreg || writes_base || aliases_store {
                    *entry = None;
                }
            }
        }
        for entry in &mut copy_slots {
            if let Some(slot) = *entry {
                let writes_base = (decoded.writes & slot.watch_mask) != 0;
                let non_escaping_src_disjoint =
                    single_store_is_non_escaping_sp && slot.src_base != REGISTER;
                let aliases_store = matches!(
                    decoded.mem,
                    MemAccess::Store(other_loc) | MemAccess::ReadModifyWrite(other_loc)
                        if (!non_escaping_src_disjoint && may_alias_loc(other_loc, slot.src_loc))
                            || may_alias_loc(other_loc, slot.dst_loc)
                );
                if writes_base || aliases_store {
                    *entry = None;
                }
            }
        }
        for entry in &mut pending_stores {
            if let Some(slot) = *entry {
                let writes_watched = (decoded.writes & slot.watch_mask) != 0;
                let aliases_store = matches!(
                    decoded.mem,
                    MemAccess::Store(other_loc) | MemAccess::ReadModifyWrite(other_loc)
                        if may_alias_loc(other_loc, slot.dst_loc)
                );
                if writes_watched || aliases_store {
                    *entry = None;
                }
            }
        }

        if let Some(store) = q_store {
            let vreg = store.rt;
            let dst_base = store.rn;
            let dst_off = store.offset;
            let dst_loc = MemLoc::BaseOffset {
                base: dst_base as u8,
                offset: dst_off,
                size: 16,
            };
            // Only pair when `str qV, [dst]` did not invalidate `pending_loads[vreg]`
            // and `src`/`dst` are provably disjoint (same base) or non-escaping SP dst.
            let matched_load = pending_loads[vreg as usize].and_then(|load_state| {
                let same_base_disjoint = load_state.src_base == dst_base
                    && (load_state
                        .src_off
                        .checked_add(16)
                        .is_some_and(|src_end| src_end <= dst_off)
                        || dst_off
                            .checked_add(16)
                            .is_some_and(|dst_end| dst_end <= load_state.src_off));
                let non_escaping_sp_dst = dst_base == REGISTER
                    && load_state.src_base != REGISTER
                    && escape.is_range_non_escaping(dst_off, 16);
                (same_base_disjoint || non_escaping_sp_dst).then_some(load_state)
            });
            if let Some(load_state) = matched_load {
                copy_slots[next_copy_slot] = Some(QCopySlot {
                    src_base: load_state.src_base,
                    src_off: load_state.src_off,
                    src_loc: load_state.src_loc,
                    dst_base,
                    dst_off,
                    dst_loc,
                    watch_mask: gpr_or_sp(load_state.src_base) | gpr_or_sp(dst_base),
                });
                next_copy_slot = (next_copy_slot + 1) % MAX_Q_COPY_SLOTS;
            }
            pending_stores[next_store_slot] = Some(PendingQStore {
                vreg,
                dst_base,
                dst_off,
                dst_loc,
                watch_mask: simd_reg(vreg) | gpr_or_sp(dst_base),
            });
            next_store_slot = (next_store_slot + 1) % MAX_Q_COPY_SLOTS;
        } else if let Some(load) = q_load {
            let src_loc = MemLoc::BaseOffset {
                base: load.rn as u8,
                offset: load.offset,
                size: 16,
            };
            pending_loads[load.rt as usize] = Some(PendingQLoad {
                src_base: load.rn,
                src_off: load.offset,
                src_loc,
                watch_mask: gpr_or_sp(load.rn),
            });
        }
    }

    changed
}

#[cfg(test)]
mod tests {
    use super::{AARCH64_ALL_GPRS, fold_q_copy_loads, fold_register_operations_with_liveness};

    const fn ubfx_u32(rd: u32, rn: u32) -> u32 {
        0xd340_7c00 | (rn << 5) | rd
    }

    #[test]
    fn fuses_64bit_alu_and_ubfx_u32_into_single_w_instruction() {
        // add x16, x16, x13; ubfx x16, x16, #0, #32 -> add w16, w16, w13
        let mut add_rr = [Some(0x8b0d_0210), Some(ubfx_u32(16, 16))];
        assert!(fold_register_operations_with_liveness(
            &mut add_rr,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(add_rr, [Some(0x0b0d_0210), None]);

        // add x2, x3, x4, lsl #3; ubfx x2, x2, #0, #32 -> add w2, w3, w4, lsl #3
        let mut add_lsl = [Some(0x8b04_0c62), Some(ubfx_u32(2, 2))];
        assert!(fold_register_operations_with_liveness(
            &mut add_lsl,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(add_lsl, [Some(0x0b04_0c62), None]);

        // add x5, x6, #7; ubfx x5, x5, #0, #32 -> add w5, w6, #7
        let mut add_imm = [Some(0x9100_1cc5), Some(ubfx_u32(5, 5))];
        assert!(fold_register_operations_with_liveness(
            &mut add_imm,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(add_imm, [Some(0x1100_1cc5), None]);

        // sub x5, x6, x7; ubfx x5, x5, #0, #32 -> sub w5, w6, w7
        let mut sub_rr = [Some(0xcb07_00c5), Some(ubfx_u32(5, 5))];
        assert!(fold_register_operations_with_liveness(
            &mut sub_rr,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(sub_rr, [Some(0x4b07_00c5), None]);

        // sub x5, x6, #9, lsl #12; ubfx x5, x5, #0, #32 -> sub w5, w6, #9, lsl #12
        let mut sub_imm = [Some(0xd140_24c5), Some(ubfx_u32(5, 5))];
        assert!(fold_register_operations_with_liveness(
            &mut sub_imm,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(sub_imm, [Some(0x5140_24c5), None]);

        // lsl x1, x1, #10 (ubfm x1, x1, #54, #53); ubfx -> lsl w1, w1, #10 (ubfm w1, w1, #22, #21)
        let mut lsl_10 = [Some(0xd376_d421), Some(ubfx_u32(1, 1))];
        assert!(fold_register_operations_with_liveness(
            &mut lsl_10,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(lsl_10, [Some(0x5316_5421), None]);

        // lsl x1, x1, #1 and #31 boundaries
        let mut lsl_1 = [
            Some(0xd340_0000 | (63 << 16) | (62 << 10) | (1 << 5) | 1),
            Some(ubfx_u32(1, 1)),
        ];
        assert!(fold_register_operations_with_liveness(
            &mut lsl_1,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(
            lsl_1,
            [
                Some(0x5300_0000 | (31 << 16) | (30 << 10) | (1 << 5) | 1),
                None
            ]
        );

        let mut lsl_31 = [
            Some(0xd340_0000 | (33 << 16) | (32 << 10) | (1 << 5) | 1),
            Some(ubfx_u32(1, 1)),
        ];
        assert!(fold_register_operations_with_liveness(
            &mut lsl_31,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(lsl_31, [Some(0x5300_0000 | (1 << 16) | (1 << 5) | 1), None]);

        // mul x3, x4, x5 (madd x3, x4, x5, xzr); ubfx -> mul w3, w4, w5
        let mut mul = [Some(0x9b05_7c83), Some(ubfx_u32(3, 3))];
        assert!(fold_register_operations_with_liveness(
            &mut mul,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(mul, [Some(0x1b05_7c83), None]);

        // Negative: shift amount 32 cannot fold to 32-bit shift.
        let mut lsl_32 = [
            Some(0xd340_0000 | (32 << 16) | (31 << 10) | (1 << 5) | 1),
            Some(ubfx_u32(1, 1)),
        ];
        assert!(!fold_register_operations_with_liveness(
            &mut lsl_32,
            AARCH64_ALL_GPRS
        ));

        // Negative: add x1, sp, #8 cannot fold to 32-bit add (rn=31 means WZR, not SP).
        let mut add_sp = [Some(0x9100_23e1), Some(ubfx_u32(1, 1))];
        assert!(!fold_register_operations_with_liveness(
            &mut add_sp,
            AARCH64_ALL_GPRS
        ));

        // Negative: adds x1, x2, x3 sets flags.
        let mut adds = [Some(0xab03_0041), Some(ubfx_u32(1, 1))];
        assert!(!fold_register_operations_with_liveness(
            &mut adds,
            AARCH64_ALL_GPRS
        ));

        // Negative: add x1, x2, x3, lsl #32.
        let mut add_lsl32 = [Some(0x8b03_8041), Some(ubfx_u32(1, 1))];
        assert!(!fold_register_operations_with_liveness(
            &mut add_lsl32,
            AARCH64_ALL_GPRS
        ));

        // Negative: ubfx dst != src.
        let mut diff_reg = [Some(0x8b0d_0210), Some(ubfx_u32(17, 16))];
        assert!(!fold_register_operations_with_liveness(
            &mut diff_reg,
            AARCH64_ALL_GPRS
        ));

        // Negative: producer dst != ubfx src.
        let mut other_src = [Some(0x8b0d_0210), Some(ubfx_u32(1, 1))];
        assert!(!fold_register_operations_with_liveness(
            &mut other_src,
            AARCH64_ALL_GPRS
        ));
    }

    #[test]
    fn folds_zero_stores_with_window_kill_and_rejects_live_uses() {
        // mov x1, #0; str w1, [x2]; str x1, [x3, #8]; mov x1, #5
        let mut run = [
            Some(0xd280_0001),
            Some(0xb900_0041),
            Some(0xf900_0461),
            Some(0xd280_00a1),
        ];
        assert!(fold_register_operations_with_liveness(
            &mut run,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(
            run,
            [
                None,
                Some(0xb900_005f),
                Some(0xf900_047f),
                Some(0xd280_00a1)
            ]
        );

        // Window kill across unrelated store: mov x1, #0; str x1, [x2]; str x4, [x5]; mov x1, #5
        let mut across = [
            Some(0xd280_0001),
            Some(0xf900_0041),
            Some(0xf900_00a4),
            Some(0xd280_00a1),
        ];
        assert!(fold_register_operations_with_liveness(
            &mut across,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(
            across,
            [
                None,
                Some(0xf900_005f),
                Some(0xf900_00a4),
                Some(0xd280_00a1)
            ]
        );

        // Negative: x1 live at end of region.
        let mut live_end = [Some(0xd280_0001), Some(0xb900_0041)];
        assert!(!fold_register_operations_with_liveness(
            &mut live_end,
            AARCH64_ALL_GPRS
        ));

        // Negative: next instruction is MOVK x1 (reads x1!).
        let mut live_movk = [Some(0xd280_0001), Some(0xb900_0001), Some(0xf2a0_0021)];
        assert!(!fold_register_operations_with_liveness(
            &mut live_movk,
            AARCH64_ALL_GPRS
        ));

        // Negative: x1 is also the store base address.
        let mut base_alias = [Some(0xd280_0001), Some(0xb900_0021), Some(0xd280_0a01)];
        assert!(!fold_register_operations_with_liveness(
            &mut base_alias,
            AARCH64_ALL_GPRS
        ));
    }

    #[test]
    fn folds_add_imm_into_unsigned_loads_and_dead_base_stores() {
        // add x0, sp, #0x48; ldr w0, [x0] -> ldr w0, [sp, #0x48]
        let mut ld = [Some(0x9101_23e0), Some(0xb940_0000)];
        assert!(fold_register_operations_with_liveness(
            &mut ld,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(ld, [None, Some(0xb940_4be0)]);

        // add x1, sp, #0x1, lsl #12; add x1, x1, #0x3d0; str x16, [x1]; mov x1, #2
        let mut st = [
            Some(0x9140_07e1),
            Some(0x910f_4021),
            Some(0xf900_0030),
            Some(0xd280_0041),
        ];
        assert!(fold_register_operations_with_liveness(
            &mut st,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(st, [None, None, Some(0xf909_ebf0), Some(0xd280_0041)]);

        // Multi-store run off x1 folds both stores onto sp and deletes add.
        let mut st_win = [
            Some(0x9101_23e1), // add x1, sp, #0x48
            Some(0xf900_0030), // str x16, [x1]
            Some(0xf900_0430), // str x16, [x1, #8]
            Some(0xd280_0041), // mov x1, #2
        ];
        assert!(fold_register_operations_with_liveness(
            &mut st_win,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(
            st_win,
            [
                None,
                Some(0xf900_27f0),
                Some(0xf900_2bf0),
                Some(0xd280_0041)
            ]
        );

        let mut st_win_ok = [
            Some(0x9101_23e1), // add x1, sp, #0x48
            Some(0xf900_0030), // str x16, [x1]
            Some(0xf900_4be2), // str x2, [sp, #0x90] (does not read x1)
            Some(0xd280_0041), // mov x1, #2 (kills x1)
        ];
        assert!(fold_register_operations_with_liveness(
            &mut st_win_ok,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(
            st_win_ok,
            [
                None,
                Some(0xf900_27f0),
                Some(0xf900_4be2),
                Some(0xd280_0041)
            ]
        );

        // Negative: unaligned add+ldr x (offset 0x4 is not a multiple of 8).
        let mut unaligned = [Some(0x9100_13e0), Some(0xf940_0000)];
        assert!(!fold_register_operations_with_liveness(
            &mut unaligned,
            AARCH64_ALL_GPRS
        ));

        // Negative: store with live base (next instruction reads x1).
        let mut live_store_base = [Some(0x9101_23e1), Some(0xf900_0030), Some(0xf900_0431)];
        assert!(!fold_register_operations_with_liveness(
            &mut live_store_base,
            AARCH64_ALL_GPRS
        ));

        // Negative: store value register equals add destination.
        let mut store_self = [Some(0x9101_23e1), Some(0xf900_0021), Some(0xd280_0041)];
        assert!(!fold_register_operations_with_liveness(
            &mut store_self,
            AARCH64_ALL_GPRS
        ));

        // Negative: load into different register leaves add_dst live.
        let mut load_other = [Some(0x9101_23e1), Some(0xf940_0020)];
        assert!(!fold_register_operations_with_liveness(
            &mut load_other,
            AARCH64_ALL_GPRS
        ));

        // Negative: combined offset exceeds scaled imm12 (0x8000 for 8-byte ldr).
        let mut overflow = [Some(0x9140_23e0), Some(0xf940_0000)];
        assert!(!fold_register_operations_with_liveness(
            &mut overflow,
            AARCH64_ALL_GPRS
        ));
    }

    #[test]
    fn folds_address_anchors_for_unaligned_q_pairs_and_redundant_adds() {
        // add x1, sp, #0x48; stp q0, q0, [x1]; add x1, sp, #0x68; stp q0, q0, [x1]; mov x1, #0
        let mut q_chain = [
            Some(0x9101_23e1),
            Some(0xad00_0020),
            Some(0x9101_a3e1),
            Some(0xad00_0020),
            Some(0xd280_0001),
        ];
        assert!(fold_register_operations_with_liveness(
            &mut q_chain,
            AARCH64_ALL_GPRS
        ));
        // Second add deleted; second stp uses imm7=2 (+0x20 bytes).
        assert_eq!(
            q_chain,
            [
                Some(0x9101_23e1),
                Some(0xad00_0020),
                None,
                Some(0xad01_0020),
                Some(0xd280_0001),
            ]
        );

        // Redundant identical add across store:
        // add x2, sp, #0x1, lsl #12; strb w3, [x2, #0x10]; add x2, sp, #0x1, lsl #12; strb w4, [x2, #0x11]
        let mut dup_add = [
            Some(0x9140_07e2),
            Some(0x3900_4043),
            Some(0x9140_07e2),
            Some(0x3900_4444),
        ];
        assert!(fold_register_operations_with_liveness(
            &mut dup_add,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(
            dup_add,
            [
                Some(0x9140_07e2),
                Some(0x3900_4043),
                None,
                Some(0x3900_4444),
            ]
        );

        // Negative: sp modified between repeated adds -> second add must stay.
        let mut sp_changed = [
            Some(0x9140_07e2),
            Some(0x9100_43ff), // add sp, sp, #0x10
            Some(0x9140_07e2),
        ];
        assert!(!fold_register_operations_with_liveness(
            &mut sp_changed,
            AARCH64_ALL_GPRS
        ));
    }

    #[test]
    fn fuses_dead_dst_shifted_alu_and_forwards_store_to_load() {
        // lsl x1, x25, #5; orr x0, x0, x1; ldr x1, [x21, #0x10]
        let lsl_5 = 0xd340_0000 | (59 << 16) | (58 << 10) | (25 << 5) | 1;
        let orr_x0 = 0xaa01_0000;
        let ldr_x1 = 0xf940_0aa1;
        let mut shifted = [Some(lsl_5), Some(orr_x0), Some(ldr_x1)];
        assert!(fold_register_operations_with_liveness(
            &mut shifted,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(shifted, [None, Some(0xaa19_1400), Some(ldr_x1)]);

        // Negative: lsl dst x1 is still live after orr.
        let mut shifted_live = [Some(lsl_5), Some(orr_x0), Some(0xf900_0aa1)];
        assert!(!fold_register_operations_with_liveness(
            &mut shifted_live,
            AARCH64_ALL_GPRS
        ));

        // Store-to-load 64-bit same reg: str x2, [x19, #0x18]; ldr x2, [x19, #0x18] -> delete ldr.
        let mut s2l_same = [Some(0xf900_0e62), Some(0xf940_0e62)];
        assert!(fold_register_operations_with_liveness(
            &mut s2l_same,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(s2l_same, [Some(0xf900_0e62), None]);

        // Store-to-load 64-bit diff reg: str x0, [x19, #0x18]; ldr x25, [x19, #0x18] -> mov x25, x0.
        let mut s2l_diff = [Some(0xf900_0e60), Some(0xf940_0e79)];
        assert!(fold_register_operations_with_liveness(
            &mut s2l_diff,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(s2l_diff, [Some(0xf900_0e60), Some(0xaa00_03f9)]);

        // Store-to-load 32-bit same reg: str w0, [sp]; ldr w0, [sp] -> mov w0, w0 (zero-extends!).
        let mut s2l_w = [Some(0xb900_03e0), Some(0xb940_03e0)];
        assert!(fold_register_operations_with_liveness(
            &mut s2l_w,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(s2l_w, [Some(0xb900_03e0), Some(0x2a00_03e0)]);

        // Negative: potentially aliasing store on different base intervenes.
        let mut s2l_alias = [Some(0xf900_0e60), Some(0xf900_0e83), Some(0xf940_0e79)];
        assert!(!fold_register_operations_with_liveness(
            &mut s2l_alias,
            AARCH64_ALL_GPRS
        ));

        // Positive: intervening exact-same-address store forwards the newer value.
        let mut s2l_newer = [Some(0xf900_0e60), Some(0xf900_0e63), Some(0xf940_0e79)];
        assert!(fold_register_operations_with_liveness(
            &mut s2l_newer,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(
            s2l_newer,
            [Some(0xf900_0e60), Some(0xf900_0e63), Some(0xaa03_03f9)]
        );
    }

    #[test]
    fn collapses_3word_add_chains_stp_zero_runs_movi_anchors_and_redundant_zero_stores() {
        // 3-word chain: add x0, sp, #0x1, lsl #12; add x0, x0, #0x6c8; str x21, [x0]; mov x0, #0
        // -> str x21, [sp, #0x16c8] (`0x16c8 / 8 = 0x2d9`)
        let mut chain3 = [
            Some(0x9140_07e0),
            Some(0x911b_2000),
            Some(0xf900_0015),
            Some(0xd280_0000),
        ];
        assert!(fold_register_operations_with_liveness(
            &mut chain3,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(chain3, [None, None, Some(0xf90b_67f5), Some(0xd280_0000)]);

        // mov x0, #0; stp x0, x0, [sp, #0x10]; mov x0, #1 -> stp xzr, xzr, [sp, #0x10]
        let mut stp_z = [Some(0xd280_0000), Some(0xa901_03e0), Some(0xd280_0020)];
        assert!(fold_register_operations_with_liveness(
            &mut stp_z,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(stp_z, [None, Some(0xa901_7fff), Some(0xd280_0020)]);

        // movi.2d v0, #0 must preserve x0 anchor so `add x1, sp, #0x48` folds onto x0:
        // add x0, sp, #0x48; movi.2d v0, #0; add x1, sp, #0x48; stp q0, q0, [x1]; mov x1, #0
        let mut movi_anchor = [
            Some(0x9101_23e0),
            Some(0x6f00_e400),
            Some(0x9101_23e1),
            Some(0xad00_0020),
            Some(0xd280_0001),
        ];
        assert!(fold_register_operations_with_liveness(
            &mut movi_anchor,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(
            movi_anchor,
            [
                Some(0x9101_23e0),
                Some(0x6f00_e400),
                None,
                Some(0xad00_0000),
                Some(0xd280_0001),
            ]
        );

        // Multi-store add run + redundant subsumed zero store:
        // add x0, sp, #0x40; str xzr, [x0]; str wzr, [x0]; mov x0, #0
        // -> str xzr, [sp, #0x40]; mov x0, #0
        let mut multi_z = [
            Some(0x9101_03e0),
            Some(0xf900_001f),
            Some(0xb900_001f),
            Some(0xd280_0000),
        ];
        assert!(fold_register_operations_with_liveness(
            &mut multi_z,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(multi_z, [None, Some(0xf900_23ff), None, Some(0xd280_0000)]);

        // Negative: intervening non-zero store prevents deleting the second zero store.
        let mut clobbered_z = [
            Some(0xf900_23ff), // str xzr, [sp, #0x40]
            Some(0xb900_43e1), // str w1, [sp, #0x40]
            Some(0xb900_43ff), // str wzr, [sp, #0x40]
        ];
        assert!(!fold_register_operations_with_liveness(
            &mut clobbered_z,
            AARCH64_ALL_GPRS
        ));
    }

    #[test]
    fn fuses_cset_and_add_into_csinc_and_rejects_negative_twins() {
        // Positive 64-bit: cset x2, eq (csinc x2, xzr, xzr, ne); add x2, x1, x2 -> csinc x2, x1, x1, ne
        let cset_x2_eq = 0x9a9f_17e2;
        let add_x2_x1_x2 = 0x8b02_0022;
        let csinc_x2_x1_ne = 0x9a81_1422;
        let mut seq_x_right = [Some(cset_x2_eq), Some(add_x2_x1_x2)];
        assert!(fold_register_operations_with_liveness(
            &mut seq_x_right,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(seq_x_right, [None, Some(csinc_x2_x1_ne)]);

        // Positive 64-bit commuted: cset x2, eq; add x2, x2, x1 -> csinc x2, x1, x1, ne
        let add_x2_x2_x1 = 0x8b01_0042;
        let mut seq_x_left = [Some(cset_x2_eq), Some(add_x2_x2_x1)];
        assert!(fold_register_operations_with_liveness(
            &mut seq_x_left,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(seq_x_left, [None, Some(csinc_x2_x1_ne)]);

        // Positive 32-bit: cset w3, lo (inv=hs=2); add w3, w4, w3 -> csinc w3, w4, w4, hs
        let cset_w3_lo = 0x1a9f_27e3;
        let add_w3_w4_w3 = 0x0b03_0083;
        let csinc_w3_w4_hs = 0x1a84_2483;
        let mut seq_w = [Some(cset_w3_lo), Some(add_w3_w4_w3)];
        assert!(fold_register_operations_with_liveness(
            &mut seq_w,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(seq_w, [None, Some(csinc_w3_w4_hs)]);

        // Negative 1: SUB must not fuse into CSINC.
        let mut neg_sub = [Some(cset_x2_eq), Some(0xcb02_0022)];
        assert!(!fold_register_operations_with_liveness(
            &mut neg_sub,
            AARCH64_ALL_GPRS
        ));

        // Negative 2: ADDS (sets flags) must not fuse.
        let mut neg_adds = [Some(cset_x2_eq), Some(0xab02_0022)];
        assert!(!fold_register_operations_with_liveness(
            &mut neg_adds,
            AARCH64_ALL_GPRS
        ));

        // Negative 3: mixed W/X width must not fuse.
        let mut neg_mixed = [Some(cset_w3_lo), Some(0x8b03_0083)];
        assert!(!fold_register_operations_with_liveness(
            &mut neg_mixed,
            AARCH64_ALL_GPRS
        ));

        // Negative 4: surviving temporary (dst != temp and temp still live).
        let mut neg_live = [Some(cset_x2_eq), Some(0x8b02_0025)];
        assert!(!fold_register_operations_with_liveness(
            &mut neg_live,
            AARCH64_ALL_GPRS
        ));

        // Negative 5: dual temporary read (add x2, x2, x2).
        let mut neg_dual = [Some(cset_x2_eq), Some(0x8b02_0042)];
        assert!(!fold_register_operations_with_liveness(
            &mut neg_dual,
            AARCH64_ALL_GPRS
        ));

        // Negative 6: AL (14) / NV (15) condition codes must not fuse.
        let mut neg_al = [Some(0x9a9f_e7e2), Some(add_x2_x1_x2)];
        assert!(!fold_register_operations_with_liveness(
            &mut neg_al,
            AARCH64_ALL_GPRS
        ));
    }

    #[test]
    fn forwards_stp_store_to_load_and_rejects_clobbered_or_aliased_slots() {
        // Positive: stp x0, x4, [sp]; ldr x0, [sp]; str x0, [sp, #0x10]
        // -> deletes redundant ldr x0, [sp]!
        let stp_x0_x4_sp = 0xa900_13e0;
        let ldr_x0_sp = 0xf940_03e0;
        let str_x0_sp10 = 0xf900_0be0;
        let mut slice_spill = [Some(stp_x0_x4_sp), Some(ldr_x0_sp), Some(str_x0_sp10)];
        assert!(fold_register_operations_with_liveness(
            &mut slice_spill,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(slice_spill, [Some(stp_x0_x4_sp), None, Some(str_x0_sp10)]);

        // Positive: second slot of STP forwards into different register (`mov x9, x4`).
        let ldr_x9_sp8 = 0xf940_07e9;
        let mut second_slot = [Some(stp_x0_x4_sp), Some(ldr_x9_sp8)];
        assert!(fold_register_operations_with_liveness(
            &mut second_slot,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(second_slot, [Some(stp_x0_x4_sp), Some(0xaa04_03e9)]);

        // Positive: 32-bit STP forwards slot 2 into `mov w9, w4` (zero-extends!).
        let stp_w0_w4_sp = 0x2900_13e0;
        let ldr_w9_sp4 = 0xb940_07e9;
        let mut pair_w = [Some(stp_w0_w4_sp), Some(ldr_w9_sp4)];
        assert!(fold_register_operations_with_liveness(
            &mut pair_w,
            AARCH64_ALL_GPRS
        ));
        assert_eq!(pair_w, [Some(stp_w0_w4_sp), Some(0x2a04_03e9)]);

        // Negative: clobbering x0 kills slot 0 while slot 1 (x4) stays live.
        let mov_x0_1 = 0xd280_0020;
        let mut partial_clobber = [Some(stp_x0_x4_sp), Some(mov_x0_1), Some(ldr_x0_sp)];
        assert!(!fold_register_operations_with_liveness(
            &mut partial_clobber,
            AARCH64_ALL_GPRS
        ));

        // Negative: clobbering sp kills both slots.
        let add_sp_16 = 0x9100_43ff;
        let mut sp_clobber = [Some(stp_x0_x4_sp), Some(add_sp_16), Some(ldr_x9_sp8)];
        assert!(!fold_register_operations_with_liveness(
            &mut sp_clobber,
            AARCH64_ALL_GPRS
        ));
    }

    #[test]
    fn fuses_mul_sub_to_msub_using_region_exit_liveness_and_rejects_live_temp() {
        // matrix_1 shape: mul x2, x3, x2; sub x0, x0, x2; ldrb w0, [x1, x0]
        let mul_x2 = 0x9b02_7c62;
        let sub_x0 = 0xcb02_0000;
        let indexed_byte_load = 0x3860_6820;
        let msub_x0 = 0x9b02_8060; // msub x0, x3, x2, x0

        // Positive: x2 dead at region exit (only x0 live).
        let mut dead_temp = [Some(mul_x2), Some(sub_x0), Some(indexed_byte_load)];
        assert!(fold_register_operations_with_liveness(
            &mut dead_temp,
            1u32 << 0
        ));
        assert_eq!(dead_temp, [None, Some(msub_x0), Some(indexed_byte_load)]);

        // Negative: x2 live at region exit.
        let mut live_temp = [Some(mul_x2), Some(sub_x0), Some(indexed_byte_load)];
        assert!(!fold_register_operations_with_liveness(
            &mut live_temp,
            (1u32 << 0) | (1u32 << 2)
        ));
        assert_eq!(
            live_temp,
            [Some(mul_x2), Some(sub_x0), Some(indexed_byte_load)]
        );
    }

    #[test]
    fn forwards_q_copy_sublane_loads_and_non_copy_fmov_without_umov_or_smov() {
        let no_escape = crate::post_alloc_opt::tests::private_slot_facts(0, 128);

        // Positive 1: multi-Q sp->sp copy (q0 overwritten by second chunk) +
        // sub-lane loads (`ldrb`, `ldrh`, `ldr w`, `ldr x`, `ldrsw`).
        let ldr_q0_sp00 = 0x3dc0_03e0; // ldr q0, [sp, #0x00]
        let str_q0_sp60 = 0x3d80_1be0; // str q0, [sp, #0x60]
        let ldr_q0_sp10 = 0x3dc0_07e0; // ldr q0, [sp, #0x10]
        let str_q0_sp70 = 0x3d80_1fe0; // str q0, [sp, #0x70]
        let ldrb_w0_sp60 = 0x3941_83e0; // ldrb w0, [sp, #0x60]
        let ldrh_w1_sp62 = 0x7940_c7e1; // ldrh w1, [sp, #0x62]
        let ldr_w2_sp64 = 0xb940_67e2; // ldr w2, [sp, #0x64]
        let ldr_x3_sp68 = 0xf940_37e3; // ldr x3, [sp, #0x68]
        let ldrsw_x4_sp7c = 0xb980_7fe4; // ldrsw x4, [sp, #0x7c]
        let mut copy_seq = [
            Some(ldr_q0_sp00),
            Some(str_q0_sp60),
            Some(ldr_q0_sp10),
            Some(str_q0_sp70),
            Some(ldrb_w0_sp60),
            Some(ldrh_w1_sp62),
            Some(ldr_w2_sp64),
            Some(ldr_x3_sp68),
            Some(ldrsw_x4_sp7c),
        ];
        assert!(fold_q_copy_loads(&mut copy_seq, &no_escape));
        assert_eq!(copy_seq[4], Some(0x3940_03e0)); // ldrb w0, [sp, #0x00]
        assert_eq!(copy_seq[5], Some(0x7940_07e1)); // ldrh w1, [sp, #0x02]
        assert_eq!(copy_seq[6], Some(0xb940_07e2)); // ldr w2, [sp, #0x04]
        assert_eq!(copy_seq[7], Some(0xf940_07e3)); // ldr x3, [sp, #0x08]
        assert_eq!(copy_seq[8], Some(0xb980_1fe4)); // ldrsw x4, [sp, #0x1c]

        // Positive 2: non-copy str q1, [sp, #0x20] -> ldr x0 / ldr x2 (+8) / ldr w3
        // forwards via fmov/mov.d (zero umov/smov).
        let str_q1_sp20 = 0x3d80_0be1;
        let ldr_x0_sp20 = 0xf940_13e0;
        let ldr_x2_sp28 = 0xf940_17e2;
        let ldr_w3_sp20 = 0xb940_23e3;
        let mut direct_seq = [
            Some(str_q1_sp20),
            Some(ldr_x0_sp20),
            Some(ldr_x2_sp28),
            Some(ldr_w3_sp20),
        ];
        assert!(fold_q_copy_loads(&mut direct_seq, &no_escape));
        assert_eq!(
            direct_seq,
            [
                Some(str_q1_sp20),
                Some(0x9e66_0020), // fmov x0, d1
                Some(0x4e18_3c22), // mov x2, v1.d[1]
                Some(0x1e26_0023), // fmov w3, s1
            ]
        );

        // Negative 1: intervening store to source invalidates copy forwarding.
        let str_x5_sp00 = 0xf900_03e5;
        let mut clob_src = [
            Some(ldr_q0_sp00),
            Some(str_q0_sp60),
            Some(ldr_q0_sp10), // also clobbers q0 so fmov fallback cannot trigger
            Some(str_x5_sp00),
            Some(ldr_x3_sp68),
        ];
        assert!(!fold_q_copy_loads(&mut clob_src, &no_escape));

        // Negative 2: non-copy `q` clobber prevents `fmov`/`mov.d` fallback.
        let mut clob_q = [Some(str_q1_sp20), Some(0x3dc0_07e1), Some(ldr_x0_sp20)];
        assert!(!fold_q_copy_loads(&mut clob_q, &no_escape));

        // A missing escape proof must block an indirect copy into the frame.
        let escaped = super::FrameSlotEscapeFacts::default();
        let ldr_q0_x0 = 0x3dc0_0000;
        let mut reg_to_sp_escaped = [
            Some(ldr_q0_x0),
            Some(str_q0_sp60),
            Some(ldr_q0_sp10), // clobber q0 so only src-forwarding is tested
            Some(ldrb_w0_sp60),
        ];
        assert!(!fold_q_copy_loads(&mut reg_to_sp_escaped, &escaped));

        // Positive 3: `reg -> sp` copy succeeds when no stack address escaped.
        let mut reg_to_sp_ok = [
            Some(ldr_q0_x0),
            Some(str_q0_sp60),
            Some(ldr_q0_sp10),
            Some(ldrb_w0_sp60),
        ];
        assert!(fold_q_copy_loads(&mut reg_to_sp_ok, &no_escape));
        assert_eq!(reg_to_sp_ok[3], Some(0x3940_0000)); // ldrb w0, [x0]
    }
}
