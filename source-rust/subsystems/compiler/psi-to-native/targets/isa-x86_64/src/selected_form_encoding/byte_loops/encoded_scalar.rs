use super::*;

fn step_size(step: Step) -> usize {
    match step {
        Step::Zero(_) | Step::Copy(..) | Step::Or(..) | Step::Compare(..) => 3,
        Step::ByteCount(..)
        | Step::SubOne(_)
        | Step::AddOne(_)
        | Step::SignByte(_)
        | Step::ShiftLeft8(_)
        | Step::ShiftRight8(_) => 4,
        Step::LoadByte(..) | Step::ZeroBranch(..) => 9,
        Step::StoreByte(..) => 8,
        Step::TestSigned(..) => 13,
        Step::LessBranch(_) => 6,
        Step::Branch(_) => 5,
    }
}

fn assemble(plan: &[Step]) -> Result<Vec<u8>, Error> {
    let mut offset = 0;
    let offsets: Vec<usize> = plan
        .iter()
        .map(|&s| {
            let p = offset;
            offset += step_size(s);
            p
        })
        .collect();
    let mut bytes = Vec::with_capacity(offset);
    let push_jmp = |bytes: &mut Vec<u8>, prefix: &[u8], target: usize| -> Result<(), Error> {
        let pos = *offsets.get(target).ok_or(Error::MalformedEncoding)?;
        bytes.extend_from_slice(prefix);
        let disp = i32::try_from(pos as i64 - (bytes.len() as i64 + 4))
            .map_err(|_| Error::MalformedEncoding)?;
        bytes.extend(disp.to_le_bytes());
        Ok(())
    };
    for &step in plan {
        match step {
            Step::Zero(r) => append_self_clear(&mut bytes, r),
            Step::Copy(dst, src) => rr64(&mut bytes, 0x89, src, dst),
            Step::Or(dst, src) => rr64(&mut bytes, 0x09, src, dst),
            Step::Compare(l, r) => rr64(&mut bytes, 0x39, r, l),
            Step::ByteCount(dst, src) => {
                bytes.extend([rex64(dst, 0, src), 0x0f, 0xb6, modrm(3, dst, src)])
            }
            Step::SignByte(r) => bytes.extend([rex64(r, 0, r), 0x0f, 0xbe, modrm(3, r, r)]),
            Step::SubOne(r) => bytes.extend([rex64(0, 0, r), 0x83, modrm(3, 5, r), 1]),
            Step::AddOne(r) => bytes.extend([rex64(0, 0, r), 0x83, modrm(3, 0, r), 1]),
            Step::ShiftLeft8(r) => bytes.extend([rex64(0, 0, r), 0xc1, modrm(3, 4, r), 8]),
            Step::ShiftRight8(r) => bytes.extend([rex64(0, 0, r), 0xc1, modrm(3, 5, r), 8]),
            Step::LoadByte(dst, b, i) => append_indexed_byte_load(&mut bytes, dst, b, i, 0),
            Step::StoreByte(src, b, i) => bytes.extend([
                rex(false, src, i, b),
                0x88,
                modrm(2, src, 4),
                ((i & 7) << 3) | (b & 7),
                0,
                0,
                0,
                0,
            ]),
            Step::TestSigned(r, target) => {
                bytes.extend([rex64(0, 0, r), 0xf7, modrm(3, 0, r)]);
                bytes.extend(0x100u32.to_le_bytes());
                push_jmp(&mut bytes, &[0x0f, CC_E], target)?;
            }
            Step::ZeroBranch(r, target) => {
                append_self_test(&mut bytes, r);
                push_jmp(&mut bytes, &[0x0f, CC_E], target)?;
            }
            Step::LessBranch(target) => push_jmp(&mut bytes, &[0x0f, CC_B], target)?,
            Step::Branch(target) => push_jmp(&mut bytes, &[0xe9], target)?,
        }
    }
    Ok(bytes)
}

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<(bool, [u8; 6]), Error> {
    guard_canonical(physical)?;
    let load = kind == Kind::LoadEncodedScalar;
    let family = if load {
        Family::LoadEncodedScalar
    } else {
        Family::StoreEncodedScalar
    };
    if !matches!(kind, Kind::LoadEncodedScalar | Kind::StoreEncodedScalar)
        || alternative != (MachineAlternativeKey { family, variant: 0 })
    {
        return Err(Error::EncodedFormMismatch);
    }
    let regs: [u8; 6] = resolve_registers(physical, operands)?
        .try_into()
        .map_err(|_| Error::OperandCountMismatch)?;
    let inputs = if load { 2 } else { 3 };
    for scratch in inputs..6 {
        if regs[..scratch].contains(&regs[scratch]) {
            return Err(Error::EncodedFormMismatch);
        }
    }
    Ok((load, regs))
}

fn finish(
    physical: &ValidatedPhysicalRegisterModel,
    load: bool,
    operands: &[RegisterViewId],
    bytes: Vec<u8>,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let inputs = if load { 2 } else { 3 };
    let flags = physical
        .model()
        .view_named("condition_flags")
        .ok_or(Error::NonCanonicalPhysicalModel)?
        .units
        .clone();
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: operands[..inputs].to_vec(),
            register_writes: operands[inputs..].to_vec(),
            writes_rflags: true,
            encoded: MachineEncodedEffects {
                external_operand_reads: (0..inputs as u16).collect(),
                external_operand_writes: (inputs as u16..6).collect(),
                implicit_unit_uses: vec![],
                implicit_unit_defs: vec![],
                implicit_unit_clobbers: flags,
                memory: if load {
                    MemEff::ReadEncodedScalarV1 {
                        pointer_operand: 0,
                        codec_operand: 1,
                    }
                } else {
                    MemEff::WriteEncodedScalarV1 {
                        pointer_operand: 0,
                        codec_operand: 1,
                    }
                },
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    })
}

pub(in super::super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (load, regs) = request(physical, kind, alternative, operands)?;
    let bytes = assemble(&encoded_scalar_plan(load, regs, Step::Zero(regs[2])))?;
    finish(physical, load, operands, bytes)
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (load, regs) = request(physical, kind, alternative, operands)?;
    let expected = assemble(&encoded_scalar_plan(load, regs, Step::Zero(regs[2])))?;
    check_canonical(&expected, bytes)?;
    finish(physical, load, operands, bytes.to_vec())
}
