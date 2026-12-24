// Folds adjacent AArch64 physical-register operations before layout:
// - self-MOV removal,
// - MUL+ADD/SUB into MADD/MSUB,
// - LSL/LSR/ASR into shifted-register ALU forms when the consumer overwrites
//   the temporary, and
// - 64-bit non-flag-setting ADD/SUB/LSL/MUL/MADD/MSUB immediately followed by
//   in-place `UBFX Xd, Xd, #0, #32` into the equivalent 32-bit `W` instruction
//   (which computes the low 32 bits and zero-extends bits 32..63 in hardware).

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
}
