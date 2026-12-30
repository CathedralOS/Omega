// Encodes and validates AArch64 frame-relative, pointer-offset, indexed,
// packed (3/5/6/7-byte), and scalar/vector memory forms.
use super::super::selected_forms::{request_registers, resolve_gpr64};
use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use crate::immediate_offset::{
    ADD_IMMEDIATE, address_word_count_for, aligned_frame_address_bytes, append_address_bytes,
    append_page_step_bytes, page_step_word_count_for,
};
use register_model::{RegisterUnitId, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    FrameStorageSlotId, MachineAlternativeFamily as Fam, MachineAlternativeKey,
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior as Trap, PackedByteWidth,
    SelectedInstructionKind as Kind,
};

fn canonical_sp_view(
    physical: &ValidatedPhysicalRegisterModel,
) -> &'static (RegisterViewId, Vec<RegisterUnitId>) {
    static CANONICAL_SP_VIEW: std::sync::OnceLock<(RegisterViewId, Vec<RegisterUnitId>)> =
        std::sync::OnceLock::new();
    CANONICAL_SP_VIEW.get_or_init(|| {
        let sp = physical.model().view_named("sp").expect("canonical sp");
        (sp.id, sp.units.clone())
    })
}

fn resolve_exact_gprs<const N: usize>(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<[u8; N], Error> {
    if operands.len() != N {
        return Err(Error::EncodedFormMismatch);
    }
    let mut output_bytes = [0u8; N];
    for (slot, &id) in output_bytes.iter_mut().zip(operands.iter()) {
        *slot = resolve_gpr64(physical, id)?;
    }
    Ok(output_bytes)
}

fn mem_footprint(
    operands: &[RegisterViewId],
    read_index: Vec<u16>,
    write_index: Vec<u16>,
    implicit_unit_uses: Vec<register_model::RegisterUnitId>,
    memory: MemEff,
    trap: Trap,
) -> Footprint {
    Footprint {
        register_reads: read_index
            .iter()
            .map(|&operand_index| operands[usize::from(operand_index)])
            .collect(),
        register_writes: write_index
            .iter()
            .map(|&operand_index| operands[usize::from(operand_index)])
            .collect(),
        writes_nzcv: false,
        encoded: MachineEncodedEffects {
            external_operand_reads: read_index,
            external_operand_writes: write_index,
            implicit_state: selected_instructions::ImplicitMachineState::None,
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

fn resolve_fp_reg(
    bank: target_aarch64::Aarch64RegisterBank,
    physical: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Result<u8, Error> {
    bank.encoding(physical, id)
        .filter(|_| {
            physical
                .model()
                .view(id)
                .is_some_and(|view| view.allocatable)
        })
        .ok_or(Error::EncodedFormMismatch)
}

fn resolve_vec_reg(
    physical: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Result<u8, Error> {
    resolve_fp_reg(target_aarch64::Aarch64RegisterBank::Q, physical, id)
}

#[derive(Clone, Copy)]
enum FrameAccessKind {
    GprLoad,
    GprStore,
    Fp(target_aarch64::Aarch64RegisterBank, bool),
}

fn frame_ldst_encoded(
    physical: &ValidatedPhysicalRegisterModel,
    bytes: Vec<u8>,
    operands: &[RegisterViewId],
    reads: Vec<u16>,
    writes: Vec<u16>,
    is_load: Option<bool>,
    byte_count: u16,
    trap: Trap,
) -> Encoded {
    let (sp_id, sp_units) = canonical_sp_view(physical);
    let stack_pointer = *sp_id;
    let memory = match is_load {
        Some(true) => MemEff::ReadFrameStorageV1 {
            stack_pointer,
            byte_count,
        },
        Some(false) => MemEff::WriteFrameStorageV1 {
            stack_pointer,
            byte_count,
        },
        None => MemEff::NoneV1,
    };
    Encoded {
        bytes,
        footprint: mem_footprint(operands, reads, writes, sp_units.clone(), memory, trap),
    }
}

#[derive(Clone, Copy)]
struct FrameLdStEncoding {
    scaled_op: u32,
    unscaled_op: u32,
    scale: u32,
}

#[derive(Clone, Copy)]
struct FrameSlotAddress {
    displacement: u32,
    alignment_bytes: u16,
    byte_offset: u32,
}

// Selects the shortest valid sp-relative addressing tier: dynamic alignment
// masking, single scaled immediate (<= 4095*scale), single unscaled ldur/stur
// (<= 255), page-stepped `add` + scaled immediate, or general materialization.
fn encode_frame_ldst_bytes(
    encoding: FrameLdStEncoding,
    rt: u8,
    address_register: u8,
    address: FrameSlotAddress,
) -> Result<Vec<u8>, Error> {
    let FrameLdStEncoding {
        scaled_op,
        unscaled_op,
        scale,
    } = encoding;
    let FrameSlotAddress {
        displacement,
        alignment_bytes,
        byte_offset,
    } = address;
    if alignment_bytes != 1 {
        let mut bytes = aligned_frame_address_bytes(
            address_register,
            displacement,
            alignment_bytes,
            byte_offset,
        )
        .ok_or(Error::EncodedFormMismatch)?;
        bytes.extend_from_slice(&enc::ldst_imm(scaled_op, rt, address_register, 0).to_le_bytes());
        Ok(bytes)
    } else if displacement.is_multiple_of(scale) && displacement / scale <= 4095 {
        Ok(enc::ldst_imm(scaled_op, rt, 31, displacement / scale)
            .to_le_bytes()
            .to_vec())
    } else if displacement <= 255 {
        Ok(
            (unscaled_op | (displacement << 12) | (31 << 5) | u32::from(rt))
                .to_le_bytes()
                .to_vec(),
        )
    } else if displacement.is_multiple_of(scale) {
        let pages = u64::from(displacement >> 12);
        let mut bytes = Vec::with_capacity(
            (page_step_word_count_for(address_register, 31, pages) as usize + 1) * 4,
        );
        append_page_step_bytes(&mut bytes, ADD_IMMEDIATE, address_register, 31, pages);
        let ldst = enc::ldst_imm(
            scaled_op,
            rt,
            address_register,
            (displacement & 4095) / scale,
        );
        bytes.extend_from_slice(&ldst.to_le_bytes());
        Ok(bytes)
    } else {
        let mut bytes = Vec::with_capacity(
            (address_word_count_for(address_register, 31, u64::from(displacement)) as usize + 1)
                * 4,
        );
        append_address_bytes(&mut bytes, address_register, 31, u64::from(displacement));
        bytes.extend_from_slice(&enc::ldst_imm(scaled_op, rt, address_register, 0).to_le_bytes());
        Ok(bytes)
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
    use FrameAccessKind as Access;
    use target_aarch64::Aarch64RegisterBank as Bank;
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::EncodedFormMismatch);
    }
    #[rustfmt::skip]
    #[allow(clippy::wildcard_enum_match_arm)]
    let frame_spec = match kind {
        Kind::Load8Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::Load8Frame, 1_u32, 0x3940_0000_u32, 0x3840_0000_u32, Access::GprLoad)),
        Kind::Load16Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::Load16Frame, 2, 0x7940_0000, 0x7840_0000, Access::GprLoad)),
        Kind::Load32Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::Load32Frame, 4, 0xb940_0000, 0xb840_0000, Access::GprLoad)),
        Kind::Load64Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::Load64Frame, 8, 0xf940_0000, 0xf840_0000, Access::GprLoad)),
        Kind::Store8Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::Store8Frame, 1, 0x3900_0000, 0x3800_0000, Access::GprStore)),
        Kind::Store16Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::Store16Frame, 2, 0x7900_0000, 0x7800_0000, Access::GprStore)),
        Kind::Store32Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::Store32Frame, 4, 0xb900_0000, 0xb800_0000, Access::GprStore)),
        Kind::LoadFloat64Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::LoadFloat64Frame, 8, 0xfd40_0000, 0xfc40_0000, Access::Fp(Bank::D, true))),
        Kind::StoreFloat64Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::StoreFloat64Frame, 8, 0xfd00_0000, 0xfc00_0000, Access::Fp(Bank::D, false))),
        Kind::PackedLoad128Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::PackedLoad128Frame, 16, 0x3dc0_0000, 0x3cc0_0000, Access::Fp(Bank::Q, true))),
        Kind::PackedStore128Frame { slot, byte_offset } => Some((slot, byte_offset, Fam::PackedStore128Frame, 16, 0x3d80_0000, 0x3c80_0000, Access::Fp(Bank::Q, false))),
        _ => None,
    };
    if let Some((slot, byte_offset, family, scale, scaled_op, unscaled_op, access)) = frame_spec {
        let is_load = matches!(access, Access::GprLoad | Access::Fp(_, true));
        if matches!(slot.expand(), FrameStorageSlotId::ActivationBase)
            || (!is_load && matches!(slot.expand(), FrameStorageSlotId::Incoming { .. }))
            || alternative != (MachineAlternativeKey { family, variant: 0 })
        {
            return Err(Error::EncodedFormMismatch);
        }
        let (rt, addr_reg, reads, writes) = match access {
            Access::GprLoad => {
                let [dst] = resolve_exact_gprs::<1>(physical, operands)?;
                (dst, dst, vec![], vec![0])
            }
            Access::GprStore => {
                let [value, scratch] = resolve_exact_gprs::<2>(physical, operands)?;
                if value == scratch {
                    return Err(Error::EncodedFormMismatch);
                }
                (value, scratch, vec![0], vec![1])
            }
            Access::Fp(bank, true) => {
                let &[fp_id, scratch_id] = operands else {
                    return Err(Error::EncodedFormMismatch);
                };
                (
                    resolve_fp_reg(bank, physical, fp_id)?,
                    resolve_gpr64(physical, scratch_id)?,
                    vec![],
                    vec![0, 1],
                )
            }
            Access::Fp(bank, false) => {
                let &[fp_id, scratch_id] = operands else {
                    return Err(Error::EncodedFormMismatch);
                };
                (
                    resolve_fp_reg(bank, physical, fp_id)?,
                    resolve_gpr64(physical, scratch_id)?,
                    vec![0],
                    vec![1],
                )
            }
        };
        let bytes = encode_frame_ldst_bytes(
            FrameLdStEncoding {
                scaled_op,
                unscaled_op,
                scale,
            },
            rt,
            addr_reg,
            FrameSlotAddress {
                displacement,
                alignment_bytes,
                byte_offset,
            },
        )?;
        return Ok(frame_ldst_encoded(
            physical,
            bytes,
            operands,
            reads,
            writes,
            Some(is_load),
            scale as u16,
            Trap::MayArchitecturalFaultV1,
        ));
    }
    if let Kind::PackedLoad128FramePair { slot, byte_offset }
    | Kind::PackedStore128FramePair { slot, byte_offset } = kind
    {
        let is_load = matches!(kind, Kind::PackedLoad128FramePair { .. });
        let (family, pair_op) = if is_load {
            (Fam::PackedLoad128FramePair, 0xad40_0000_u32)
        } else {
            (Fam::PackedStore128FramePair, 0xad00_0000_u32)
        };
        if matches!(slot.expand(), FrameStorageSlotId::ActivationBase)
            || (!is_load && matches!(slot.expand(), FrameStorageSlotId::Incoming { .. }))
            || alternative != (MachineAlternativeKey { family, variant: 0 })
        {
            return Err(Error::EncodedFormMismatch);
        }
        let &[vec0_id, vec1_id, scratch_id] = operands else {
            return Err(Error::EncodedFormMismatch);
        };
        let vec0 = resolve_vec_reg(physical, vec0_id)?;
        let vec1 = resolve_vec_reg(physical, vec1_id)?;
        // AArch64 `ldp Qt1, Qt2` with `t1 == t2` is UNPREDICTABLE.
        if is_load && vec0 == vec1 {
            return Err(Error::EncodedFormMismatch);
        }
        let scratch = resolve_gpr64(physical, scratch_id)?;
        let pair_word = |rn: u8, offset: u32| -> u32 {
            pair_op
                | (((offset / 16) & 0x7f) << 15)
                | (u32::from(vec1) << 10)
                | (u32::from(rn) << 5)
                | u32::from(vec0)
        };
        let bytes = if alignment_bytes != 1 {
            let mut out =
                aligned_frame_address_bytes(scratch, displacement, alignment_bytes, byte_offset)
                    .ok_or(Error::EncodedFormMismatch)?;
            out.extend_from_slice(&pair_word(scratch, 0).to_le_bytes());
            out
        } else if displacement.is_multiple_of(16) && displacement <= 1008 {
            pair_word(31, displacement).to_le_bytes().to_vec()
        } else {
            let mut out = Vec::with_capacity(
                (address_word_count_for(scratch, 31, u64::from(displacement)) as usize + 1) * 4,
            );
            append_address_bytes(&mut out, scratch, 31, u64::from(displacement));
            out.extend_from_slice(&pair_word(scratch, 0).to_le_bytes());
            out
        };
        let (reads, writes) = if is_load {
            (vec![], vec![0, 1, 2])
        } else {
            (vec![0, 1], vec![2])
        };
        return Ok(frame_ldst_encoded(
            physical,
            bytes,
            operands,
            reads,
            writes,
            Some(is_load),
            32,
            Trap::MayArchitecturalFaultV1,
        ));
    }
    let store = matches!(kind, Kind::Store64 { .. });
    let family = if store {
        Fam::Store64
    } else {
        Fam::FrameAddress
    };
    if matches!(
        kind,
        Kind::Store64 {
            slot, .. } if matches!(slot.expand(),FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Incoming {..})
    ) || matches!(
        kind,
        Kind::FrameAddress {
            slot, byte_offset } if matches!(slot.expand(),FrameStorageSlotId::ActivationBase) && (byte_offset != 0 || displacement != 0 || alignment_bytes != 1)
    ) || !matches!(kind, Kind::Store64 { .. } | Kind::FrameAddress { .. })
        || alternative != (MachineAlternativeKey { family, variant: 0 })
        || (store && !displacement.is_multiple_of(8))
    {
        return Err(Error::EncodedFormMismatch);
    }
    let (register, scratch) = if store {
        let [value_register, scratch_register] = resolve_exact_gprs::<2>(physical, operands)?;
        if value_register == scratch_register {
            return Err(Error::EncodedFormMismatch);
        }
        (value_register, Some(scratch_register))
    } else {
        let [result_register] = resolve_exact_gprs::<1>(physical, operands)?;
        (result_register, None)
    };
    let bytes = if alignment_bytes != 1 {
        let (Kind::FrameAddress { byte_offset, .. } | Kind::Store64 { byte_offset, .. }) = kind
        else {
            return Err(Error::EncodedFormMismatch);
        };
        if scratch.is_some() && !byte_offset.is_multiple_of(8) {
            return Err(Error::EncodedFormMismatch);
        }
        let address = scratch.unwrap_or(register);
        let mut out =
            aligned_frame_address_bytes(address, displacement, alignment_bytes, byte_offset)
                .ok_or(Error::EncodedFormMismatch)?;
        if scratch.is_some() {
            out.extend_from_slice(&enc::ldst_imm(0xf900_0000, register, address, 0).to_le_bytes());
        }
        out
    } else if let Some(scratch) = scratch {
        if displacement <= 4095 * 8 {
            // Unsigned scaled-offset `str xReg, [sp, #displacement]` covers
            // 0..=32,760 bytes directly without a scratch address add.
            enc::ldst_imm(0xf900_0000, register, 31, displacement / 8)
                .to_le_bytes()
                .to_vec()
        } else {
            let pages = u64::from(displacement >> 12);
            let page_steps = page_step_word_count_for(scratch, 31, pages) as usize;
            let mut out = Vec::with_capacity((page_steps + 1) * 4);
            append_page_step_bytes(&mut out, ADD_IMMEDIATE, scratch, 31, pages);
            out.extend_from_slice(
                &enc::ldst_imm(0xf900_0000, register, scratch, (displacement & 4095) / 8)
                    .to_le_bytes(),
            );
            out
        }
    } else {
        let mut out = Vec::with_capacity(
            address_word_count_for(register, 31, u64::from(displacement)) as usize * 4,
        );
        append_address_bytes(&mut out, register, 31, u64::from(displacement));
        out
    };
    Ok(frame_ldst_encoded(
        physical,
        bytes,
        operands,
        if store { vec![0] } else { vec![] },
        if store { vec![1] } else { vec![0] },
        store.then_some(false),
        8,
        if store {
            Trap::MayArchitecturalFaultV1
        } else {
            Trap::NeverV1
        },
    ))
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
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    if let Some((byte_offset, family, width, opcode)) = match kind {
        Kind::Load8 { byte_offset } => Some((byte_offset, Fam::Load8, 1_u32, 0x3940_0000_u32)),
        Kind::Load16 { byte_offset } => Some((byte_offset, Fam::Load16, 2, 0x7940_0000)),
        Kind::Load32 { byte_offset } => Some((byte_offset, Fam::Load32, 4, 0xb940_0000)),
        Kind::Load64 { byte_offset } => Some((byte_offset, Fam::Load64, 8, 0xf940_0000)),
        _ => None,
    } {
        if physical.identity() != crate::canonical_aarch64_physical_register_model_identity()
            || byte_offset != disp
            || alternative != (MachineAlternativeKey { family, variant: 0 })
            || !disp.is_multiple_of(width)
            || disp / width > 4095
        {
            return Err(Error::EncodedFormMismatch);
        }
        let [base, destination] = resolve_exact_gprs::<2>(physical, operands)?;
        return Ok(Encoded {
            bytes: enc::ldst_imm(opcode, destination, base, disp / width)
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
        });
    }
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Kind::Store64 { .. }
        | Kind::FrameAddress { .. }
        | Kind::Load8Frame { .. }
        | Kind::Load16Frame { .. }
        | Kind::Load32Frame { .. }
        | Kind::Load64Frame { .. }
        | Kind::Store8Frame { .. }
        | Kind::Store16Frame { .. }
        | Kind::Store32Frame { .. }
        | Kind::PackedLoad128Frame { .. }
        | Kind::PackedStore128Frame { .. }
        | Kind::PackedLoad128FramePair { .. }
        | Kind::PackedStore128FramePair { .. } => {
            encode_aarch64_selected_frame_form(physical, kind, alternative, operands, disp, 1)
        }
        Kind::Load8Indexed
        | Kind::Load16Indexed
        | Kind::Load32Indexed
        | Kind::Load64Indexed
        | Kind::LoadIndexed { .. }
        | Kind::StoreIndexed { .. } => {
            let access = kind.indexed_memory().ok_or(Error::EncodedFormMismatch)?;
            let byte_size = access.byte_size;
            let scale = access.scale;
            if access.byte_offset != 0 || disp != 0 || (scale != 1 && scale != byte_size) {
                return Err(Error::EncodedFormMismatch);
            }
            let is_store = access.is_store();
            let sign_extend = access.signed;
            let [base, index_register, value_register] =
                request_registers::<3>(physical, alternative, access.family, operands, 3)?;
            let size_bits = match byte_size {
                1 => 0x0000_0000_u32,
                2 => 0x4000_0000_u32,
                4 => 0x8000_0000_u32,
                _ => 0xc000_0000_u32,
            };
            // Register offset opc=10 sign-extends a byte, halfword or word
            // into an X register. The index scale and fault behavior stay put.
            let operation_bits = if is_store {
                0
            } else if sign_extend {
                0x0080_0000_u32
            } else {
                0x0040_0000_u32
            };
            let scale_bit = if byte_size > 1 && scale == byte_size {
                0x0000_1000_u32
            } else {
                0
            };
            let opcode = 0x3820_6800_u32 | size_bits | operation_bits | scale_bit;
            let (uses, defs, mem) = if is_store {
                (
                    vec![0, 1, 2],
                    vec![],
                    MemEff::WriteIndexedPointerV1 {
                        pointer_operand: 0,
                        index_operand: 1,
                    },
                )
            } else {
                (
                    vec![0, 1],
                    vec![2],
                    MemEff::ReadIndexedPointerV1 {
                        pointer_operand: 0,
                        index_operand: 1,
                        byte_count: u16::from(byte_size),
                    },
                )
            };
            Ok(Encoded {
                bytes: enc::rrr(opcode, value_register, base, index_register)
                    .to_le_bytes()
                    .to_vec(),
                footprint: mem_footprint(
                    operands,
                    uses,
                    defs,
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
            let byte_width = width.byte_size();
            let [base, value_register, scratch] =
                request_registers::<3>(physical, alternative, family, operands, 2)?;
            if (load && base == value_register)
                || byte_offset != disp
                || disp
                    .checked_add(u32::from(byte_width) - 1)
                    .is_none_or(|last| last > 4095)
            {
                return Err(Error::EncodedFormMismatch);
            }
            // Assemble/disassemble 3/5/6/7-byte packed values one byte at a
            // time so we never read or write past the end of the packed field.
            let mut words = enc::WordBuf::<16>::new();
            if !load {
                words.push(enc::mov(scratch, value_register));
            }
            for byte in 0..u32::from(byte_width) {
                let offset = disp + byte;
                if load {
                    let destination = if byte == 0 { value_register } else { scratch };
                    words.push(enc::ldst_imm(0x3940_0000, destination, base, offset));
                    if byte != 0 {
                        words.push(
                            0xaa00_0000
                                | (u32::from(scratch) << 16)
                                | ((byte * 8) << 10)
                                | (u32::from(value_register) << 5)
                                | u32::from(value_register),
                        );
                    }
                } else {
                    words.push(enc::ldst_imm(0x3900_0000, scratch, base, offset));
                    if byte + 1 != u32::from(byte_width) {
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
                        byte_count: u16::from(byte_width),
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
                bytes: words.into_bytes(),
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
            let [base, value_register] =
                request_registers::<2>(physical, alternative, Fam::Store, operands, 2)?;
            if byte_offset != disp || !disp.is_multiple_of(scale) || disp / scale > 4095 {
                return Err(Error::EncodedFormMismatch);
            }
            Ok(Encoded {
                bytes: enc::ldst_imm(opcode, value_register, base, disp / scale)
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
            let mut bytes =
                Vec::with_capacity(address_word_count_for(dst, base, u64::from(disp)) as usize * 4);
            append_address_bytes(&mut bytes, dst, base, u64::from(disp));
            Ok(Encoded {
                bytes,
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
        encode_aarch64_selected_memory_form(physical, norm_kind, norm_alt, operands, displacement)?;
    enc::check_bytes(bytes, &expected.bytes)?;
    Ok(expected)
}
