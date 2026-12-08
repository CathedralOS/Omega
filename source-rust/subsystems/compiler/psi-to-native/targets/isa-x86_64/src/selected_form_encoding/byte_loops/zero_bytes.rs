use super::*;

fn encode_bytes([dst, count, cursor]: [u8; 3]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(22);
    append_self_clear(&mut bytes, cursor);
    append_self_test(&mut bytes, count);
    bytes.extend([0x74, 0]);
    let jz_patch = bytes.len() - 1;
    let loop_start = bytes.len();
    let store_rex = rex(false, 0, cursor, dst);
    if store_rex != 0x40 {
        bytes.push(store_rex);
    }
    bytes.push(0xc6);
    append_indexed_displacement(&mut bytes, 0, dst, cursor, 0);
    bytes.push(0);
    append_inc(&mut bytes, cursor);
    rr64(&mut bytes, 0x39, count, cursor);
    let back_disp = (loop_start as isize - (bytes.len() as isize + 2)) as i8;
    bytes.extend([0x72, back_disp as u8]);
    bytes[jz_patch] = (bytes.len() - loop_start) as u8;
    bytes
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
        2,
        MemEff::ZeroBytesV1 {
            destination_pointer_operand: 0,
            count_operand: 1,
        },
    )
}

pub(in super::super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = byte_loop_registers::<3>(physical, alternative, Family::ZeroBytes, operands, 2)?;
    finish(physical, operands, &encode_bytes(regs))
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = byte_loop_registers::<3>(physical, alternative, Family::ZeroBytes, operands, 2)?;
    check_canonical(&encode_bytes(regs), bytes)?;
    finish(physical, operands, bytes)
}
