// Folds adjacent AArch64 physical-register operations before layout:
// - self-MOV removal,
// - MUL+ADD/SUB into MADD/MSUB,
// - LSL/LSR/ASR into shifted-register ALU forms when the consumer overwrites
//   the temporary, and
// - 64-bit non-flag-setting ADD/SUB/LSL/MUL/MADD/MSUB immediately followed by
//   in-place `UBFX Xd, Xd, #0, #32` into the equivalent 32-bit `W` instruction
//   (which computes the low 32 bits and zero-extends bits 32..63 in hardware),
// - `MOVZ Rd, #0; STR{,B,H} Rd, [base, #off]...` into `STR{,B,H} ZR, ...`
//   when `Rd` is unconditionally overwritten right after the store run, and
// - `ADD Xd, Xbase, #imm; LDR{,B,H} Xd/Wd, [Xd, #off]` (always safe because
//   the load overwrites `Xd`) and `ADD Xd, Xbase, #imm; STR{,B,H} Rt, [Xd, #off]`
//   (when `Rt != Xd` and `Xd` is unconditionally overwritten right after).

const REGISTER: u32 = 31;
const WIDTH: u32 = 1 << 31;
const ADD: u32 = 0x0b00_0000;
const SUB: u32 = 0x4b00_0000;

pub(super) fn fold_register_operations(words: &mut [Option<u32>]) -> bool {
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
            if let Some(fused) = fuse(producer, word) {
                words[prior] = None;
                words[index] = Some(fused);
                changed = true;
                previous = None;
                continue;
            }
        }
        previous = Some((index, word));
    }
    changed |= fold_zero_stores(words);
    changed |= fold_add_memory_offsets(words);
    changed
}

fn fuse(producer: u32, consumer: u32) -> Option<u32> {
    let temporary = producer & REGISTER;
    if temporary == REGISTER || (producer ^ consumer) & (WIDTH | REGISTER) != 0 {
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

    // MUL is MADD with Ra = ZR. MSUB computes Ra - Rn * Rm.
    if producer & 0x7fe0_fc00 == 0x1b00_7c00 {
        let subtract = match operation {
            ADD => 0,
            SUB => 1 << 15,
            _ => return None,
        };
        return Some((producer & !(REGISTER << 10)) | (other << 10) | subtract);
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

/// Fuse an adjacent non-flag-setting 64-bit producer writing `Xd` (`d != 31`)
/// with an in-place `UBFX Xd, Xd, #0, #32` (`0xd340_7c00`) into the single
/// 32-bit `W`-form instruction, which automatically zero-extends bits 32..63.
fn fuse_zero_extend_u32(producer: u32, consumer: u32) -> Option<u32> {
    if consumer & 0xffff_fc00 != 0xd340_7c00 {
        return None;
    }
    let destination = consumer & REGISTER;
    let source = (consumer >> 5) & REGISTER;
    if destination == REGISTER || destination != source || (producer & REGISTER) != destination {
        return None;
    }

    // ADD/SUB (shifted register, LSL only with shift < 32; register 31 is ZR in both widths).
    if matches!(producer & 0xffe0_0000, 0x8b00_0000 | 0xcb00_0000) {
        let shift = (producer >> 10) & 63;
        return (shift < 32).then_some(producer & !WIDTH);
    }
    // ADD/SUB (immediate, optionally lsl #12): reject `rn == 31` (`sp` / `wsp`).
    if matches!(producer & 0xff80_0000, 0x9100_0000 | 0xd100_0000) {
        let base = (producer >> 5) & REGISTER;
        return (base != REGISTER).then_some(producer & !WIDTH);
    }
    // LSL Xd, Xn, #k (`UBFM Xd, Xn, #(64 - k), #(63 - k)`) for `0 < k < 32`.
    if producer & 0xffc0_0000 == 0xd340_0000 {
        let immr = (producer >> 16) & 63;
        let imms = (producer >> 10) & 63;
        if imms + 1 == immr && (33..=63).contains(&immr) {
            return Some(
                0x5300_0000 | ((immr - 32) << 16) | ((imms - 32) << 10) | (producer & 0x03ff),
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

/// True when `word` unconditionally overwrites GPR `reg` (`0..=30`) without
/// reading `reg` (excludes `MOVK`, flag-setting ops, branches, calls, and stores).
fn overwrites_gpr_without_reading(word: u32, reg: u32) -> bool {
    let rd = word & REGISTER;
    if rd != reg || reg == REGISTER {
        return false;
    }
    // MOVZ / MOVN (32-bit or 64-bit; excludes MOVK 0x7280_0000 / 0xf280_0000).
    if matches!(word & 0x7f80_0000, 0x5280_0000 | 0x1280_0000) {
        return true;
    }
    // MOV Rd, Rm (ORR Rd, ZR, Rm; 32-bit or 64-bit).
    if word & 0x7fe0_ffe0 == 0x2a00_03e0 {
        let rm = (word >> 16) & REGISTER;
        return rm != reg;
    }
    // ADD / SUB immediate (non-flag-setting, 32-bit or 64-bit).
    if word & 0x3f80_0000 == 0x1100_0000 {
        let rn = (word >> 5) & REGISTER;
        return rn != reg;
    }
    // ADD / SUB shifted register (non-flag-setting, valid shift 00..=10).
    if word & 0x3f20_0000 == 0x0b00_0000 && ((word >> 22) & 3) != 3 {
        let rn = (word >> 5) & REGISTER;
        let rm = (word >> 16) & REGISTER;
        return rn != reg && rm != reg;
    }
    // ADRP Rd, imm.
    if word & 0x9f00_0000 == 0x9000_0000 {
        return true;
    }
    // Unsigned-offset integer LDR / LDRB / LDRH (base != reg).
    if word & 0x3fc0_0000 == 0x3940_0000 {
        let rn = (word >> 5) & REGISTER;
        return rn != reg;
    }
    false
}

/// Rewrite `MOVZ Rd, #0; STR{,B,H} Rd, [base, #off]...` into `STR{,B,H} ZR`
/// and delete the dead `MOVZ` when `Rd` is unconditionally overwritten right
/// after the store run.
fn fold_zero_stores(words: &mut [Option<u32>]) -> bool {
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
        let reg = mov & REGISTER;
        if reg == REGISTER {
            index += 1;
            continue;
        }
        let mut cursor = index + 1;
        let mut store_count = 0usize;
        let mut dead_after = false;
        while let Some((pos, word)) = next_active(words, cursor) {
            // Unsigned-offset integer STR / STRB / STRH (`0x3900_0000`).
            if word & 0x3fc0_0000 == 0x3900_0000 {
                let rt = word & REGISTER;
                let base = (word >> 5) & REGISTER;
                if rt == reg && base != reg {
                    store_count += 1;
                    cursor = pos + 1;
                    continue;
                }
            }
            dead_after = overwrites_gpr_without_reading(word, reg);
            break;
        }
        if store_count > 0 && dead_after {
            let mut rewrite = index + 1;
            for _ in 0..store_count {
                if let Some((pos, word)) = next_active(words, rewrite) {
                    words[pos] = Some((word & !REGISTER) | REGISTER);
                    rewrite = pos + 1;
                }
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

/// Fold `ADD Xd, Xbase, #imm[, lsl #12]` into an immediately following
/// unsigned-offset `LDR{,B,H}` (when it overwrites `Xd`) or `STR{,B,H}`
/// (when `Rt != Xd` and `Xd` is unconditionally overwritten right after).
fn fold_add_memory_offsets(words: &mut [Option<u32>]) -> bool {
    let mut changed = false;
    let mut previous: Option<(usize, u32)> = None;
    for index in 0..words.len() {
        let Some(mem) = words[index] else { continue };
        if let Some((prior, add)) = previous
            && add & 0xff80_0000 == 0x9100_0000
            && matches!(mem & 0x3fc0_0000, 0x3900_0000 | 0x3940_0000)
        {
            let add_dst = add & REGISTER;
            let add_base = (add >> 5) & REGISTER;
            let mem_rt = mem & REGISTER;
            let mem_base = (mem >> 5) & REGISTER;
            let is_load = mem & 0x0040_0000 != 0;
            let can_fold = add_dst != REGISTER
                && mem_base == add_dst
                && if is_load {
                    mem_rt == add_dst
                } else {
                    mem_rt != add_dst
                        && next_active(words, index + 1)
                            .is_some_and(|(_, next)| overwrites_gpr_without_reading(next, add_dst))
                };
            if can_fold {
                let raw_add = (add >> 10) & 0xfff;
                let add_off = if add & (1 << 22) != 0 {
                    raw_add << 12
                } else {
                    raw_add
                };
                let scale = 1u32 << (mem >> 30);
                let mem_off = ((mem >> 10) & 0xfff) * scale;
                if let Some(total) = add_off.checked_add(mem_off)
                    && total.is_multiple_of(scale)
                    && total / scale <= 0xfff
                {
                    let fused = (mem & 0xffc0_001f) | ((total / scale) << 10) | (add_base << 5);
                    words[prior] = None;
                    words[index] = Some(fused);
                    changed = true;
                    previous = None;
                    continue;
                }
            }
        }
        previous = Some((index, mem));
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::fold_register_operations;

    const fn ubfx_u32(rd: u32, rn: u32) -> u32 {
        0xd340_7c00 | (rn << 5) | rd
    }

    #[test]
    fn fuses_64bit_alu_and_ubfx_u32_into_single_w_instruction() {
        // add x16, x16, x13; ubfx x16, x16, #0, #32 -> add w16, w16, w13
        let mut add_rr = [Some(0x8b0d_0210), Some(ubfx_u32(16, 16))];
        assert!(fold_register_operations(&mut add_rr));
        assert_eq!(add_rr, [Some(0x0b0d_0210), None]);

        // add x2, x3, x4, lsl #3; ubfx x2, x2, #0, #32 -> add w2, w3, w4, lsl #3
        let mut add_lsl = [Some(0x8b04_0c62), Some(ubfx_u32(2, 2))];
        assert!(fold_register_operations(&mut add_lsl));
        assert_eq!(add_lsl, [Some(0x0b04_0c62), None]);

        // add x5, x6, #7; ubfx x5, x5, #0, #32 -> add w5, w6, #7
        let mut add_imm = [Some(0x9100_1cc5), Some(ubfx_u32(5, 5))];
        assert!(fold_register_operations(&mut add_imm));
        assert_eq!(add_imm, [Some(0x1100_1cc5), None]);

        // sub x5, x6, x7; ubfx x5, x5, #0, #32 -> sub w5, w6, w7
        let mut sub_rr = [Some(0xcb07_00c5), Some(ubfx_u32(5, 5))];
        assert!(fold_register_operations(&mut sub_rr));
        assert_eq!(sub_rr, [Some(0x4b07_00c5), None]);

        // sub x5, x6, #9, lsl #12; ubfx x5, x5, #0, #32 -> sub w5, w6, #9, lsl #12
        let mut sub_imm = [Some(0xd140_24c5), Some(ubfx_u32(5, 5))];
        assert!(fold_register_operations(&mut sub_imm));
        assert_eq!(sub_imm, [Some(0x5140_24c5), None]);

        // lsl x1, x1, #10 (ubfm x1, x1, #54, #53); ubfx -> lsl w1, w1, #10 (ubfm w1, w1, #22, #21)
        let mut lsl_10 = [Some(0xd376_d421), Some(ubfx_u32(1, 1))];
        assert!(fold_register_operations(&mut lsl_10));
        assert_eq!(lsl_10, [Some(0x5316_5421), None]);

        // lsl x1, x1, #1 and #31 boundaries
        let mut lsl_1 = [
            Some(0xd340_0000 | (63 << 16) | (62 << 10) | (1 << 5) | 1),
            Some(ubfx_u32(1, 1)),
        ];
        assert!(fold_register_operations(&mut lsl_1));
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
        assert!(fold_register_operations(&mut lsl_31));
        assert_eq!(lsl_31, [Some(0x5300_0000 | (1 << 16) | (1 << 5) | 1), None]);

        // mul x3, x4, x5; ubfx x3, x3, #0, #32 -> mul w3, w4, w5
        let mut mul_rr = [Some(0x9b05_7c83), Some(ubfx_u32(3, 3))];
        assert!(fold_register_operations(&mut mul_rr));
        assert_eq!(mul_rr, [Some(0x1b05_7c83), None]);

        // msub x3, x4, x5, x6; ubfx x3, x3, #0, #32 -> msub w3, w4, w5, w6
        let mut msub_rr = [Some(0x9b05_9883), Some(ubfx_u32(3, 3))];
        assert!(fold_register_operations(&mut msub_rr));
        assert_eq!(msub_rr, [Some(0x1b05_9883), None]);
    }

    #[test]
    fn rejects_unsound_ubfx_u32_fusions() {
        // lsl x1, x1, #32 (immr=32, imms=31) cannot narrow to lsl w
        let mut lsl_32 = [
            Some(0xd340_0000 | (32 << 16) | (31 << 10) | (1 << 5) | 1),
            Some(ubfx_u32(1, 1)),
        ];
        assert!(!fold_register_operations(&mut lsl_32));

        // add x1, sp, #8 must not truncate sp
        let mut add_sp = [Some(0x9100_23e1), Some(ubfx_u32(1, 1))];
        assert!(!fold_register_operations(&mut add_sp));

        // sub x1, sp, #8 must not truncate sp
        let mut sub_sp = [Some(0xd100_23e1), Some(ubfx_u32(1, 1))];
        assert!(!fold_register_operations(&mut sub_sp));

        // add x2, x3, x4, lsr #1 shifts upper bits down
        let mut add_lsr = [Some(0x8b44_0462), Some(ubfx_u32(2, 2))];
        assert!(!fold_register_operations(&mut add_lsr));

        // add x2, x3, x4, lsl #32 exceeds 32-bit shift range
        let mut add_lsl32 = [Some(0x8b04_8062), Some(ubfx_u32(2, 2))];
        assert!(!fold_register_operations(&mut add_lsl32));

        // out-of-place ubfx x9, x2, #0, #32 keeps x2 live
        let mut out_of_place = [Some(0x8b04_0062), Some(ubfx_u32(9, 2))];
        assert!(!fold_register_operations(&mut out_of_place));

        // destination 31 (sp/xzr) rejected
        let mut dest_31 = [Some(0x8b04_007f), Some(ubfx_u32(31, 31))];
        assert!(!fold_register_operations(&mut dest_31));

        // flag-setting adds rejected
        let mut adds = [Some(0xab04_0062), Some(ubfx_u32(2, 2))];
        assert!(!fold_register_operations(&mut adds));
    }

    #[test]
    fn folds_zero_stores_only_when_zero_register_is_dead_after() {
        // mov x1, #0; str w1, [x0]; mov x1, #0x50 -> str wzr, [x0]; mov x1, #0x50
        let mut one = [Some(0xd280_0001), Some(0xb900_0001), Some(0xd280_0a01)];
        assert!(fold_register_operations(&mut one));
        assert_eq!(one, [None, Some(0xb900_001f), Some(0xd280_0a01)]);

        // mov x1, #0; str x1, [x0]; str x1, [x0, #8]; adrp x1, 0 -> both use xzr
        let mut pair = [
            Some(0xd280_0001),
            Some(0xf900_0001),
            Some(0xf900_0401),
            Some(0x9000_0001),
        ];
        assert!(fold_register_operations(&mut pair));
        assert_eq!(
            pair,
            [
                None,
                Some(0xf900_001f),
                Some(0xf900_041f),
                Some(0x9000_0001)
            ]
        );

        // Negative: x1 live at end of region (no overwriting instruction).
        let mut live_end = [Some(0xd280_0001), Some(0xb900_0001)];
        assert!(!fold_register_operations(&mut live_end));

        // Negative: next instruction is MOVK x1 (reads x1!).
        let mut live_movk = [Some(0xd280_0001), Some(0xb900_0001), Some(0xf2a0_0021)];
        assert!(!fold_register_operations(&mut live_movk));

        // Negative: x1 is also the store base address.
        let mut base_alias = [Some(0xd280_0001), Some(0xb900_0021), Some(0xd280_0a01)];
        assert!(!fold_register_operations(&mut base_alias));
    }

    #[test]
    fn folds_add_imm_into_unsigned_loads_and_dead_base_stores() {
        // add x0, sp, #0x48; ldr w0, [x0] -> ldr w0, [sp, #0x48]
        let mut ld = [Some(0x9101_23e0), Some(0xb940_0000)];
        assert!(fold_register_operations(&mut ld));
        assert_eq!(ld, [None, Some(0xb940_4be0)]);

        // add x1, sp, #0x1, lsl #12; add x1, x1, #0x3d0; str x16, [x1]; mov x1, #2
        let mut st = [
            Some(0x9140_07e1),
            Some(0x910f_4021),
            Some(0xf900_0030),
            Some(0xd280_0041),
        ];
        assert!(fold_register_operations(&mut st));
        assert_eq!(
            st,
            [
                Some(0x9140_07e1),
                None,
                Some(0xf901_e830),
                Some(0xd280_0041)
            ]
        );

        // Negative: unaligned add+ldr x (offset 0x4 is not a multiple of 8).
        let mut unaligned = [Some(0x9100_13e0), Some(0xf940_0000)];
        assert!(!fold_register_operations(&mut unaligned));

        // Negative: store with live base (next instruction reads x1).
        let mut live_store_base = [Some(0x9101_23e1), Some(0xf900_0030), Some(0xf900_0431)];
        assert!(!fold_register_operations(&mut live_store_base));

        // Negative: store value register equals add destination.
        let mut store_self = [Some(0x9101_23e1), Some(0xf900_0021), Some(0xd280_0041)];
        assert!(!fold_register_operations(&mut store_self));

        // Negative: load into different register leaves add_dst live.
        let mut load_other = [Some(0x9101_23e1), Some(0xf940_0020)];
        assert!(!fold_register_operations(&mut load_other));

        // Negative: combined offset exceeds scaled imm12 (0x8000 for 8-byte ldr).
        let mut overflow = [Some(0x9140_23e0), Some(0xf940_0000)];
        assert!(!fold_register_operations(&mut overflow));
    }
}
