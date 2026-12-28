// Encodes and validates inline encoded-scalar load/store sequences with little-endian fast paths.

use super::super::emit::append_base_displacement;
use super::*;

fn cmp_imm32(bytes: &mut Vec<u8>, register: u8, immediate: i32) {
    if let Ok(imm8) = i8::try_from(immediate) {
        bytes.extend([
            rex64(0, 0, register),
            0x83,
            modrm(3, 7, register),
            imm8 as u8,
        ]);
    } else {
        bytes.extend([rex64(0, 0, register), 0x81, modrm(3, 7, register)]);
        bytes.extend(immediate.to_le_bytes());
    }
}

fn append_store_fast(bytes: &mut Vec<u8>, address: u8, value: u8, width: u8) {
    match width {
        8 => {
            bytes.extend([rex64(value, 0, address), 0x89]);
            append_base_displacement(bytes, value, address, 0);
        }
        4 => {
            let prefix = rex(false, value, 0, address);
            if prefix != 0x40 {
                bytes.push(prefix);
            }
            bytes.push(0x89);
            append_base_displacement(bytes, value, address, 0);
        }
        2 => {
            bytes.push(0x66);
            let prefix = rex(false, value, 0, address);
            if prefix != 0x40 {
                bytes.push(prefix);
            }
            bytes.push(0x89);
            append_base_displacement(bytes, value, address, 0);
        }
        1 => {
            let prefix = rex(false, value, 0, address);
            // Registers 4..7 need an explicit REX (`0x40`) so 8-bit `mov` addresses
            // spl/bpl/sil/dil instead of the legacy high-byte registers ah/ch/dh/bh.
            if prefix != 0x40 || (value & 7) >= 4 {
                bytes.push(prefix);
            }
            bytes.push(0x88);
            append_base_displacement(bytes, value, address, 0);
        }
        _ => unreachable!(),
    }
}

fn append_load_fast(bytes: &mut Vec<u8>, address: u8, result: u8, opcode_kind: u16) {
    match opcode_kind {
        8 => {
            bytes.extend([rex64(result, 0, address), 0x8b]);
            append_base_displacement(bytes, result, address, 0);
        }
        4 => {
            let prefix = rex(false, result, 0, address);
            if prefix != 0x40 {
                bytes.push(prefix);
            }
            bytes.push(0x8b);
            append_base_displacement(bytes, result, address, 0);
        }
        // 260 (`0x104`) is the signed 4-byte little-endian codec; `movsxd` sign-extends to 64 bits.
        260 => {
            bytes.extend([rex64(result, 0, address), 0x63]);
            append_base_displacement(bytes, result, address, 0);
        }
        2 => {
            let prefix = rex(false, result, 0, address);
            if prefix != 0x40 {
                bytes.push(prefix);
            }
            bytes.extend([0x0f, 0xb7]);
            append_base_displacement(bytes, result, address, 0);
        }
        1 => {
            let prefix = rex(false, result, 0, address);
            if prefix != 0x40 {
                bytes.push(prefix);
            }
            bytes.extend([0x0f, 0xb6]);
            append_base_displacement(bytes, result, address, 0);
        }
        _ => unreachable!(),
    }
}

fn assemble_with_fast_path(
    load: bool,
    registers: [u8; 6],
    slow_plan: &[Step],
) -> Result<Vec<u8>, Error> {
    let slow_bytes = assemble(slow_plan)?;
    let mut bytes = Vec::with_capacity(96 + slow_bytes.len());
    let mut done_patches = Vec::with_capacity(5);
    let emit_branch_done = |bytes: &mut Vec<u8>, done_patches: &mut Vec<usize>| {
        bytes.push(0xe9);
        done_patches.push(bytes.len());
        bytes.extend([0_u8; 4]);
    };
    if load {
        let [address, codec, scratch, _, _, result] = registers;
        // Fast paths for canonical little-endian 8-byte (u64/i64), u32, i32, u16, and u8 loads.
        // Masking with `!0x100` (`-0x101`) clears the signedness bit so signed and unsigned 8-byte
        // loads share the same 64-bit `mov`.
        rr64(&mut bytes, 0x89, codec, scratch);
        bytes.extend([rex64(0, 0, scratch), 0x81, modrm(3, 4, scratch)]);
        bytes.extend((-0x101_i32).to_le_bytes());
        cmp_imm32(&mut bytes, scratch, 8);
        let jnz_pos = bytes.len();
        bytes.extend([0x75, 0]);
        append_load_fast(&mut bytes, address, result, 8);
        emit_branch_done(&mut bytes, &mut done_patches);
        bytes[jnz_pos + 1] = (bytes.len() - (jnz_pos + 2)) as u8;

        for kind in [4_u16, 260, 2, 1] {
            cmp_imm32(&mut bytes, codec, i32::from(kind));
            let jnz_pos = bytes.len();
            bytes.extend([0x75, 0]);
            append_load_fast(&mut bytes, address, result, kind);
            emit_branch_done(&mut bytes, &mut done_patches);
            bytes[jnz_pos + 1] = (bytes.len() - (jnz_pos + 2)) as u8;
        }
    } else {
        let [address, codec, value, scratch, _, _] = registers;
        // Fast paths for canonical little-endian signed/unsigned 8, 4, 2, and 1-byte stores.
        // Signed and unsigned stores write identical low bytes, so we clear bit 8 (`!0x100`) first.
        rr64(&mut bytes, 0x89, codec, scratch);
        bytes.extend([rex64(0, 0, scratch), 0x81, modrm(3, 4, scratch)]);
        bytes.extend((-0x101_i32).to_le_bytes());
        for width in [8_u8, 4, 2, 1] {
            cmp_imm32(&mut bytes, scratch, i32::from(width));
            let jnz_pos = bytes.len();
            bytes.extend([0x75, 0]);
            append_store_fast(&mut bytes, address, value, width);
            emit_branch_done(&mut bytes, &mut done_patches);
            bytes[jnz_pos + 1] = (bytes.len() - (jnz_pos + 2)) as u8;
        }
    }
    let done_pos = bytes.len() + slow_bytes.len();
    bytes.extend_from_slice(&slow_bytes);
    for patch in done_patches {
        let rel = i32::try_from(done_pos as i64 - (patch as i64 + 4))
            .map_err(|_| Error::MalformedEncoding)?;
        bytes[patch..patch + 4].copy_from_slice(&rel.to_le_bytes());
    }
    Ok(bytes)
}

fn assemble(plan: &[Step]) -> Result<Vec<u8>, Error> {
    let mut offsets = Vec::with_capacity(plan.len());
    let mut patches: Vec<(usize, usize)> = Vec::with_capacity(plan.len().min(8));
    let mut bytes = Vec::with_capacity(plan.len() * 8);
    let push_jmp =
        |bytes: &mut Vec<u8>, patches: &mut Vec<(usize, usize)>, prefix: &[u8], target: usize| {
            bytes.extend_from_slice(prefix);
            patches.push((bytes.len(), target));
            bytes.extend([0u8; 4]);
        };
    for &step in plan {
        offsets.push(bytes.len());
        match step {
            Step::Zero(reg) => append_self_clear(&mut bytes, reg),
            Step::Copy(destination, source) => rr64(&mut bytes, 0x89, source, destination),
            Step::Or(destination, source) => rr64(&mut bytes, 0x09, source, destination),
            Step::Compare(left, right) => rr64(&mut bytes, 0x39, right, left),
            Step::ByteCount(destination, source) => {
                let prefix = rex(false, destination, 0, source);
                if prefix != 0x40 || source >= 4 {
                    bytes.push(prefix);
                }
                bytes.extend([0x0f, 0xb6, modrm(3, destination, source)]);
            }
            Step::SignByte(reg) => {
                bytes.extend([rex64(reg, 0, reg), 0x0f, 0xbe, modrm(3, reg, reg)])
            }
            Step::SubOne(reg) => bytes.extend([rex64(0, 0, reg), 0x83, modrm(3, 5, reg), 1]),
            Step::AddOne(reg) => bytes.extend([rex64(0, 0, reg), 0x83, modrm(3, 0, reg), 1]),
            Step::ShiftLeft8(reg) => bytes.extend([rex64(0, 0, reg), 0xc1, modrm(3, 4, reg), 8]),
            Step::ShiftRight8(reg) => bytes.extend([rex64(0, 0, reg), 0xc1, modrm(3, 5, reg), 8]),
            Step::LoadByte(destination, base, index) => {
                append_indexed_byte_load(&mut bytes, destination, base, index, 0)
            }
            Step::StoreByte(source, base, index) => {
                let prefix = rex(false, source, index, base);
                if prefix != 0x40 || source >= 4 {
                    bytes.push(prefix);
                }
                bytes.push(0x88);
                append_indexed_displacement(&mut bytes, source, base, index, 0);
            }
            Step::TestSigned(reg, target) => {
                bytes.extend([rex64(0, 0, reg), 0xf7, modrm(3, 0, reg)]);
                bytes.extend(0x100u32.to_le_bytes());
                push_jmp(&mut bytes, &mut patches, &[0x0f, CC_E], target);
            }
            Step::ZeroBranch(reg, target) => {
                append_self_test(&mut bytes, reg);
                push_jmp(&mut bytes, &mut patches, &[0x0f, CC_E], target);
            }
            Step::LessBranch(target) => push_jmp(&mut bytes, &mut patches, &[0x0f, CC_B], target),
            Step::Branch(target) => push_jmp(&mut bytes, &mut patches, &[0xe9], target),
        }
    }
    for (patch_offset, target) in patches {
        let position = *offsets.get(target).ok_or(Error::MalformedEncoding)?;
        let disp = i32::try_from(position as i64 - (patch_offset as i64 + 4))
            .map_err(|_| Error::MalformedEncoding)?;
        bytes[patch_offset..patch_offset + 4].copy_from_slice(&disp.to_le_bytes());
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
    // Every scratch/output register must be distinct from all preceding operands so
    // fast-path and slow-path mutations never clobber a live input.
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
                implicit_state: selected_instructions::ImplicitMachineState::None,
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
    let (load, registers) = request(physical, kind, alternative, operands)?;
    let bytes = assemble_with_fast_path(
        load,
        registers,
        &encoded_scalar_plan(load, registers, Step::Zero(registers[2])),
    )?;
    finish(physical, load, operands, bytes)
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (load, registers) = request(physical, kind, alternative, operands)?;
    let expected = assemble_with_fast_path(
        load,
        registers,
        &encoded_scalar_plan(load, registers, Step::Zero(registers[2])),
    )?;
    check_canonical(&expected, bytes)?;
    finish(physical, load, operands, bytes.to_vec())
}
