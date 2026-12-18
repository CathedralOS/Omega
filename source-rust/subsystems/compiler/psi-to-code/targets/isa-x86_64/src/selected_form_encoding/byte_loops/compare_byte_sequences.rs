// Encodes and validates the inline x86-64 byte-sequence equality loop.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Label {
    Loop,
    Equal,
    Done,
}

#[derive(Clone, Copy)]
enum Op {
    Zero(u8),
    Inc(u8),
    Test64(u8),
    Cmp64(u8, u8),
    LoadByte(u8, u8, u8),
    Jcc(u8, Label),
}

fn encode_bytes(regs: [u8; 8]) -> Result<Vec<u8>, Error> {
    let [lb, lc, rb, rc, cur, lbyte, rbyte, res] = regs;
    let stream = [
        (None, Op::Zero(cur)),
        (None, Op::Zero(lbyte)),
        (None, Op::Zero(rbyte)),
        (None, Op::Zero(res)),
        // Check lengths before touching memory so mismatched or zero-length slices never load a byte.
        (None, Op::Cmp64(rc, lc)),
        (None, Op::Jcc(CC_NE, Label::Done)),
        (None, Op::Test64(lc)),
        (None, Op::Jcc(CC_E, Label::Equal)),
        (Some(Label::Loop), Op::LoadByte(lbyte, lb, cur)),
        (None, Op::LoadByte(rbyte, rb, cur)),
        (None, Op::Cmp64(rbyte, lbyte)),
        (None, Op::Jcc(CC_NE, Label::Done)),
        (None, Op::Inc(cur)),
        (None, Op::Cmp64(lc, cur)),
        (None, Op::Jcc(CC_NE, Label::Loop)),
        (Some(Label::Equal), Op::Inc(res)),
        (Some(Label::Done), Op::Zero(cur)),
    ];
    assemble_labeled_stream(&stream, |bytes, op, patches| match op {
        Op::Zero(r) => append_self_clear(bytes, r),
        Op::Inc(r) => append_inc(bytes, r),
        Op::Test64(r) => append_self_test(bytes, r),
        Op::Cmp64(src, dst) => rr64(bytes, 0x39, src, dst),
        Op::LoadByte(val, base, idx) => append_indexed_byte_load(bytes, val, base, idx, 0),
        Op::Jcc(cc, target) => append_jcc_rel32(bytes, cc, target, patches),
    })
}

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
) -> Result<[u8; 8], Error> {
    let regs = byte_loop_registers::<8>(
        physical,
        alternative,
        Family::CompareByteSequences,
        operands,
        4,
    )?;
    // Reject rsp (code 4) as the cursor because SIB index 4 encodes "no index".
    if displacement != 0 || regs[4] == 4 {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(regs)
}

fn finish(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    canonical_effects_encoding(
        physical,
        operands,
        bytes,
        4,
        MemEff::CompareByteSequencesV1 {
            left_base_operand: 0,
            left_count_operand: 1,
            right_base_operand: 2,
            right_count_operand: 3,
        },
    )
}

pub(in super::super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = request(physical, alternative, operands, displacement)?;
    finish(physical, operands, &encode_bytes(regs)?)
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = request(physical, alternative, operands, displacement)?;
    check_canonical(&encode_bytes(regs)?, bytes)?;
    finish(physical, operands, bytes)
}
