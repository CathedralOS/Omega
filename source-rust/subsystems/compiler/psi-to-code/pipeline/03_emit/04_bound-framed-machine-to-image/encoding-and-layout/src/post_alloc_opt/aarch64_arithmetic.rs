// Folds adjacent AArch64 physical-register operations before layout (self-MOV
// removal, MUL+ADD/SUB into MADD/MSUB, and LSL/LSR/ASR into shifted-register
// ALU forms) when the consumer overwrites the temporary so live-out registers
// keep their values.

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
        if let Some((prior, producer)) = previous
            && let Some(fused) = fuse(producer, word)
        {
            words[prior] = None;
            words[index] = Some(fused);
            changed = true;
            previous = None;
        } else {
            previous = Some((index, word));
        }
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
