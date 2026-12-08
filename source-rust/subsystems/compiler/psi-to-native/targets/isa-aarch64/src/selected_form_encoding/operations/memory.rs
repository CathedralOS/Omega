use super::super::selected_forms::{request_registers, resolve_registers};
use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use crate::immediate_offset::{
    ADD_IMMEDIATE, address_words, aligned_frame_address_words, append_page_steps,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    FrameStorageSlotId, MachineAlternativeFamily as Fam, MachineAlternativeKey,
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior as Trap, PackedByteWidth,
    SelectedInstructionKind as Kind,
};

fn mem_footprint(
    operands: &[RegisterViewId],
    read_idx: Vec<u16>,
    write_idx: Vec<u16>,
    implicit_unit_uses: Vec<register_model::RegisterUnitId>,
    memory: MemEff,
    trap: Trap,
) -> Footprint {
    Footprint {
        register_reads: read_idx.iter().map(|&i| operands[usize::from(i)]).collect(),
        register_writes: write_idx
            .iter()
            .map(|&i| operands[usize::from(i)])
            .collect(),
        writes_nzcv: false,
        encoded: MachineEncodedEffects {
            external_operand_reads: read_idx,
            external_operand_writes: write_idx,
            implicit_unit_uses,
            implicit_unit_defs: Vec::new(),
            implicit_unit_clobbers: Vec::new(),
            memory,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap,
            control: MachineEncodedControlEffect::FallThroughV1,
        },
    }
}

pub fn encode_aarch64_selected_frame_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
    alignment_bytes: u16,
) -> Result<Encoded, Error> {
    let store = matches!(kind, Kind::Store64 { .. });
    let family = if store {
        Fam::Store64
    } else {
        Fam::FrameAddress
    };
    if matches!(
        kind,
        Kind::Store64 {
            slot: FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Incoming { .. },
            ..
        }
    ) || matches!(
        kind,
        Kind::FrameAddress {
            slot: FrameStorageSlotId::ActivationBase,
            byte_offset
        } if byte_offset != 0 || displacement != 0 || alignment_bytes != 1
    ) || physical.identity() != crate::canonical_aarch64_physical_register_model_identity()
        || !matches!(kind, Kind::Store64 { .. } | Kind::FrameAddress { .. })
        || alternative != (MachineAlternativeKey { family, variant: 0 })
        || (store && !displacement.is_multiple_of(8))
    {
        return Err(Error::EncodedFormMismatch);
    }
    let regs = resolve_registers(physical, operands)?;
    let (reg, scratch) = match regs.as_slice() {
        [v, s] if store && v != s => (*v, Some(*s)),
        [r] if !store => (*r, None),
        _ => return Err(Error::EncodedFormMismatch),
    };
    let words = if alignment_bytes != 1 {
        let (Kind::FrameAddress { byte_offset, .. } | Kind::Store64 { byte_offset, .. }) = kind
        else {
            return Err(Error::EncodedFormMismatch);
        };
        if scratch.is_some() && !byte_offset.is_multiple_of(8) {
            return Err(Error::EncodedFormMismatch);
        }
        let addr = scratch.unwrap_or(reg);
        let mut w = aligned_frame_address_words(addr, displacement, alignment_bytes, byte_offset)
            .ok_or(Error::EncodedFormMismatch)?;
        if scratch.is_some() {
            w.push(enc::ldst_imm(0xf900_0000, reg, addr, 0));
        }
        w
    } else if let Some(scratch) = scratch {
        if displacement <= 4095 * 8 {
            // Unsigned scaled-offset `str xReg, [sp, #displacement]` covers
            // 0..=32,760 bytes directly without a scratch address add.
            vec![enc::ldst_imm(0xf900_0000, reg, 31, displacement / 8)]
        } else {
            let pages = u64::from(displacement >> 12);
            let mut w = Vec::new();
            append_page_steps(&mut w, ADD_IMMEDIATE, scratch, 31, pages);
            w.push(enc::ldst_imm(
                0xf900_0000,
                reg,
                scratch,
                (displacement & 4095) / 8,
            ));
            w
        }
    } else {
        address_words(reg, 31, u64::from(displacement))
    };
    let sp = physical.model().view_named("sp").expect("canonical sp");
    let (reads, writes, mem, trap) = if store {
        (
            vec![0],
            vec![1],
            MemEff::WriteFrameStorageV1 {
                stack_pointer: sp.id,
                byte_count: 8,
            },
            Trap::MayArchitecturalFaultV1,
        )
    } else {
        (vec![], vec![0], MemEff::NoneV1, Trap::NeverV1)
    };
    Ok(Encoded {
        bytes: enc::to_bytes(&words),
        footprint: mem_footprint(operands, reads, writes, sp.units.clone(), mem, trap),
    })
}

pub fn validate_aarch64_selected_frame_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: u32,
    alignment_bytes: u16,
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let expected = encode_aarch64_selected_frame_form(
        physical,
        kind,
        alternative,
        operands,
        displacement,
        alignment_bytes,
    )?;
    enc::check_bytes(bytes, &expected.bytes)?;
    Ok(expected)
}

fn accessor_scalar_ordinary(
    kind: Kind,
    alternative: MachineAlternativeKey,
) -> Result<(Kind, MachineAlternativeKey), Error> {
    let Kind::AccessorScalarAccess {
        form, byte_offset, ..
    } = kind
    else {
        return Ok((kind, alternative));
    };
    if alternative.family != Fam::AccessorScalarAccess(form) || alternative.variant != 0 {
        return Err(Error::EncodedFormMismatch);
    }
    let ordinary = form
        .ordinary_kind(byte_offset)
        .ok_or(Error::EncodedFormMismatch)?;
    let semantic = form.ordinary_semantic().ok_or(Error::EncodedFormMismatch)?;
    Ok((
        ordinary,
        MachineAlternativeKey {
            family: semantic.into(),
            variant: 0,
        },
    ))
}

pub fn encode_aarch64_selected_memory_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<Encoded, Error> {
    let (kind, alternative) = accessor_scalar_ordinary(kind, alternative)?;
    if matches!(
        kind,
        Kind::SaveFloatingControl { .. } | Kind::RestoreFloatingControl { .. }
    ) {
        return super::super::floating_control::encode_aarch64_selected_floating_control_form(
            physical,
            kind,
            alternative,
            operands,
            displacement,
        );
    }
    let disp = u32::try_from(displacement).map_err(|_| Error::EncodedFormMismatch)?;
    match kind {
        Kind::Store64 { .. } | Kind::FrameAddress { .. } => {
            encode_aarch64_selected_frame_form(physical, kind, alternative, operands, disp, 1)
        }
        Kind::Load8Indexed | Kind::Load16Indexed | Kind::Load32Indexed | Kind::Load64Indexed => {
            if disp != 0 {
                return Err(Error::EncodedFormMismatch);
            }
            let (family, opcode, byte_count) = match kind {
                Kind::Load8Indexed => (Fam::Load8Indexed, 0x3860_6800_u32, 1_u16),
                Kind::Load16Indexed => (Fam::Load16Indexed, 0x7860_7800_u32, 2_u16),
                Kind::Load32Indexed => (Fam::Load32Indexed, 0xb860_7800_u32, 4_u16),
                Kind::Load64Indexed => (Fam::Load64Indexed, 0xf860_7800_u32, 8_u16),
                _ => unreachable!(),
            };
            let [base, idx, dst] =
                request_registers::<3>(physical, alternative, family, operands, 3)?;
            let mem = if byte_count == 1 {
                MemEff::ReadIndexedPointerV1 {
                    pointer_operand: 0,
                    index_operand: 1,
                    byte_count: 1,
                }
            } else {
                MemEff::ReadScaledIndexV1 {
                    pointer_operand: 0,
                    index_operand: 1,
                    element_bytes: byte_count,
                }
            };
            Ok(Encoded {
                bytes: enc::rrr(opcode, dst, base, idx).to_le_bytes().to_vec(),
                footprint: mem_footprint(
                    operands,
                    vec![0, 1],
                    vec![2],
                    vec![],
                    mem,
                    Trap::MayArchitecturalFaultV1,
                ),
            })
        }
        Kind::LoadPacked { byte_offset, width } | Kind::StorePacked { byte_offset, width } => {
            let load = matches!(kind, Kind::LoadPacked { .. });
            let family = if load {
                match width {
                    PackedByteWidth::Three => Fam::LoadPacked3,
                    PackedByteWidth::Five => Fam::LoadPacked5,
                    PackedByteWidth::Six => Fam::LoadPacked6,
                    PackedByteWidth::Seven => Fam::LoadPacked7,
                }
            } else {
                Fam::StorePacked
            };
            let w = width.byte_size();
            let [base, val, scratch] =
                request_registers::<3>(physical, alternative, family, operands, 2)?;
            if (load && base == val)
                || byte_offset != disp
                || disp
                    .checked_add(u32::from(w) - 1)
                    .is_none_or(|last| last > 4095)
            {
                return Err(Error::EncodedFormMismatch);
            }
            let mut words = Vec::with_capacity(usize::from(w) * 2);
            if !load {
                words.push(enc::mov(scratch, val));
            }
            for byte in 0..u32::from(w) {
                let off = disp + byte;
                if load {
                    let dst = if byte == 0 { val } else { scratch };
                    words.push(enc::ldst_imm(0x3940_0000, dst, base, off));
                    if byte != 0 {
                        words.push(
                            0xaa00_0000
                                | (u32::from(scratch) << 16)
                                | ((byte * 8) << 10)
                                | (u32::from(val) << 5)
                                | u32::from(val),
                        );
                    }
                } else {
                    words.push(enc::ldst_imm(0x3900_0000, scratch, base, off));
                    if byte + 1 != u32::from(w) {
                        words.push(enc::ubfm(true, scratch, scratch, 8, 63));
                    }
                }
            }
            let (reads, writes, mem) = if load {
                (
                    vec![0],
                    vec![1, 2],
                    MemEff::ReadPointerV1 {
                        pointer_operand: 0,
                        byte_count: u16::from(w),
                    },
                )
            } else {
                (
                    vec![0, 1],
                    vec![2],
                    MemEff::WritePointerV1 { pointer_operand: 0 },
                )
            };
            Ok(Encoded {
                bytes: enc::to_bytes(&words),
                footprint: mem_footprint(
                    operands,
                    reads,
                    writes,
                    vec![],
                    mem,
                    Trap::MayArchitecturalFaultV1,
                ),
            })
        }
        Kind::Store {
            byte_offset,
            byte_size,
        } => {
            let opcode = match byte_size {
                1 => 0x3900_0000_u32,
                2 => 0x7900_0000,
                4 => 0xb900_0000,
                8 => 0xf900_0000,
                _ => return Err(Error::EncodedFormMismatch),
            };
            let scale = u32::from(byte_size);
            let [base, val] =
                request_registers::<2>(physical, alternative, Fam::Store, operands, 2)?;
            if byte_offset != disp || !disp.is_multiple_of(scale) || disp / scale > 4095 {
                return Err(Error::EncodedFormMismatch);
            }
            Ok(Encoded {
                bytes: enc::ldst_imm(opcode, val, base, disp / scale)
                    .to_le_bytes()
                    .to_vec(),
                footprint: mem_footprint(
                    operands,
                    vec![0, 1],
                    vec![],
                    vec![],
                    MemEff::WritePointerV1 { pointer_operand: 0 },
                    Trap::MayArchitecturalFaultV1,
                ),
            })
        }
        Kind::AddressOffset { byte_offset } => {
            let [base, dst] =
                request_registers::<2>(physical, alternative, Fam::AddressOffset, operands, 2)?;
            if byte_offset != disp {
                return Err(Error::EncodedFormMismatch);
            }
            Ok(Encoded {
                bytes: enc::to_bytes(&address_words(dst, base, u64::from(disp))),
                footprint: mem_footprint(
                    operands,
                    vec![0],
                    vec![1],
                    vec![],
                    MemEff::NoneV1,
                    Trap::NeverV1,
                ),
            })
        }
        Kind::Load8 { byte_offset }
        | Kind::Load16 { byte_offset }
        | Kind::Load32 { byte_offset }
        | Kind::Load64 { byte_offset } => {
            let (family, width, opcode) = match kind {
                Kind::Load8 { .. } => (Fam::Load8, 1_u32, 0x3940_0000_u32),
                Kind::Load16 { .. } => (Fam::Load16, 2, 0x7940_0000),
                Kind::Load32 { .. } => (Fam::Load32, 4, 0xb940_0000),
                Kind::Load64 { .. } => (Fam::Load64, 8, 0xf940_0000),
                _ => unreachable!(),
            };
            if physical.identity() != crate::canonical_aarch64_physical_register_model_identity()
                || byte_offset != disp
                || alternative != (MachineAlternativeKey { family, variant: 0 })
                || !disp.is_multiple_of(width)
                || disp / width > 4095
            {
                return Err(Error::EncodedFormMismatch);
            }
            let [base, dst]: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::EncodedFormMismatch)?;
            Ok(Encoded {
                bytes: enc::ldst_imm(opcode, dst, base, disp / width)
                    .to_le_bytes()
                    .to_vec(),
                footprint: mem_footprint(
                    operands,
                    vec![0],
                    vec![1],
                    vec![],
                    MemEff::ReadPointerV1 {
                        pointer_operand: 0,
                        byte_count: width as u16,
                    },
                    Trap::MayArchitecturalFaultV1,
                ),
            })
        }
        _ => Err(Error::AlternativeMismatch),
    }
}

pub fn validate_aarch64_selected_memory_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let (norm_kind, norm_alt) = accessor_scalar_ordinary(kind, alternative)?;
    if matches!(
        norm_kind,
        Kind::SaveFloatingControl { .. } | Kind::RestoreFloatingControl { .. }
    ) {
        return super::super::floating_control::validate_aarch64_selected_floating_control_form(
            physical,
            norm_kind,
            norm_alt,
            operands,
            displacement,
            bytes,
        );
    }
    let expected =
        encode_aarch64_selected_memory_form(physical, kind, alternative, operands, displacement)?;
    enc::check_bytes(bytes, &expected.bytes)?;
    Ok(expected)
}
