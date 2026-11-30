use super::*;

fn encode_bytes([src, dst, count, cursor, byte]: [u8; 5]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(36);
    append_self_clear(&mut bytes, cursor);
    append_self_clear(&mut bytes, byte);
    append_self_test(&mut bytes, count);
    bytes.extend([0x74, 25]);
    append_indexed_byte_load(&mut bytes, byte, src, cursor, 0);
    bytes.extend([
        rex(false, byte, cursor, dst),
        0x88,
        modrm(2, byte, 4),
        ((cursor & 7) << 3) | (dst & 7),
        0,
        0,
        0,
        0,
    ]);
    append_inc(&mut bytes, cursor);
    rr64(&mut bytes, 0x39, count, cursor);
    bytes.extend([0x72, 0xe7]);
    bytes
}

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
) -> Result<[u8; 5], Error> {
    let regs = byte_loop_registers::<5>(physical, alternative, Family::CopyBytes, operands, 3)?;
    if displacement != 0 {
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
        3,
        MemEff::CopyBytesV1 {
            source_pointer_operand: 0,
            destination_pointer_operand: 1,
            count_operand: 2,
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
    finish(physical, operands, &encode_bytes(regs))
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let regs = request(physical, alternative, operands, displacement)?;
    check_canonical(&encode_bytes(regs), bytes)?;
    finish(physical, operands, bytes)
}
