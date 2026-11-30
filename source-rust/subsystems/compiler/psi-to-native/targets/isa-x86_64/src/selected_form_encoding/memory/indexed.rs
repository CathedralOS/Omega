use super::*;

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<(u16, [u8; 3]), Error> {
    guard_canonical(physical)?;
    let (family, width) = match kind {
        Kind::Load8Indexed => (Family::Load8Indexed, 1u16),
        Kind::Load16Indexed => (Family::Load16Indexed, 2),
        Kind::Load32Indexed => (Family::Load32Indexed, 4),
        Kind::Load64Indexed => (Family::Load64Indexed, 8),
        _ => return Err(Error::EncodedFormMismatch),
    };
    if displacement != 0 || alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::EncodedFormMismatch);
    }
    let regs: [u8; 3] = resolve_registers(physical, operands)?
        .try_into()
        .map_err(|_| Error::EncodedFormMismatch)?;
    if regs[1] == 4 {
        return Err(Error::EncodedFormMismatch);
    }
    Ok((width, regs))
}

fn encode_bytes(width: u16, [base, index, dst]: [u8; 3]) -> Vec<u8> {
    let mut bytes = vec![rex(width != 4, dst, index, base)];
    match width {
        1 => bytes.extend([0x0f, 0xb6]),
        2 => bytes.extend([0x0f, 0xb7]),
        _ => bytes.push(0x8b),
    }
    let mode = if width == 1 {
        2
    } else {
        u8::from(base & 7 == 5)
    };
    bytes.push(modrm(mode, dst, 4));
    bytes.push(((width.trailing_zeros() as u8) << 6) | ((index & 7) << 3) | (base & 7));
    if mode == 1 {
        bytes.push(0);
    } else if mode == 2 {
        bytes.extend([0; 4]);
    }
    bytes
}

fn finish(
    width: u16,
    operands: &[RegisterViewId],
    bytes: Vec<u8>,
) -> ValidatedX86_64SelectedFormEncoding {
    ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: vec![operands[0], operands[1]],
            register_writes: vec![operands[2]],
            writes_rflags: false,
            encoded: MachineEncodedEffects {
                external_operand_reads: vec![0, 1],
                external_operand_writes: vec![2],
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: Vec::new(),
                memory: if width == 1 {
                    MemEff::ReadIndexedPointerV1 {
                        pointer_operand: 0,
                        index_operand: 1,
                        byte_count: 1,
                    }
                } else {
                    MemEff::ReadScaledIndexV1 {
                        pointer_operand: 0,
                        index_operand: 1,
                        element_bytes: width,
                    }
                },
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: Trap::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    }
}

pub(super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (width, regs) = request(physical, kind, alternative, operands, displacement)?;
    Ok(finish(width, operands, encode_bytes(width, regs)))
}

pub(super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (width, regs) = request(physical, kind, alternative, operands, displacement)?;
    if bytes.is_empty() {
        return Err(Error::MalformedEncoding);
    }
    if bytes != encode_bytes(width, regs) {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(finish(width, operands, bytes.to_vec()))
}
