use super::*;

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<(RegisterViewId, Option<RegisterViewId>, u32), Error> {
    if matches!(
        kind,
        Kind::Store64 {
            slot: FrameStorageSlotId::ActivationBase,
            ..
        }
    ) || matches!(kind, Kind::FrameAddress { slot: FrameStorageSlotId::ActivationBase, byte_offset } if byte_offset != 0)
    {
        return Err(Error::EncodedFormMismatch);
    }
    let (family, store, member) = match kind {
        Kind::Store64 { byte_offset, .. } => (Family::Store64, true, byte_offset),
        Kind::FrameAddress { byte_offset, .. } => (Family::FrameAddress, false, byte_offset),
        _ => return Err(Error::AlternativeMismatch),
    };
    if physical.identity() != crate::canonical_x86_64_physical_register_model_identity()
        || alternative != (MachineAlternativeKey { family, variant: 0 })
    {
        return Err(Error::AlternativeMismatch);
    }
    resolve_registers(physical, operands)?;
    match *operands {
        [value, scratch] if store && value != scratch => Ok((scratch, Some(value), member)),
        [address] if !store => Ok((address, None, member)),
        _ => Err(Error::OperandCountMismatch),
    }
}

fn check_activation_base(kind: Kind, displacement: i64, alignment_bytes: u16) -> Result<(), Error> {
    if matches!(
        kind,
        Kind::FrameAddress {
            slot: FrameStorageSlotId::ActivationBase,
            ..
        }
    ) && (displacement != 0 || alignment_bytes != 1)
    {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

fn finish(
    physical: &ValidatedPhysicalRegisterModel,
    address: RegisterViewId,
    value: Option<RegisterViewId>,
    alignment_bytes: u16,
    bytes: Vec<u8>,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let store = value.is_some();
    let catalog = crate::x86_64_register_constraint_catalog_for(physical);
    let key = if store {
        crate::X86_64_STORE64
    } else {
        crate::X86_64_FRAME_ADDRESS
    };
    let constraint = catalog.constraint(key).ok_or(Error::AlternativeMismatch)?;
    let stack_pointer = physical
        .model()
        .view_named("rsp")
        .ok_or(Error::EncodedFormMismatch)?
        .id;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: value.into_iter().collect(),
            register_writes: vec![address],
            writes_rflags: alignment_bytes != 1,
            encoded: MachineEncodedEffects {
                external_operand_reads: if store { vec![0] } else { Vec::new() },
                external_operand_writes: vec![u16::from(store)],
                implicit_unit_uses: constraint.implicit_uses.clone(),
                implicit_unit_defs: constraint.implicit_defs.clone(),
                implicit_unit_clobbers: constraint.clobbers.clone(),
                memory: if store {
                    MemEff::WriteFrameStorageV1 {
                        stack_pointer,
                        byte_count: 8,
                    }
                } else {
                    MemEff::NoneV1
                },
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: if store {
                    Trap::MayArchitecturalFaultV1
                } else {
                    Trap::NeverV1
                },
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    })
}

pub fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    alignment_bytes: u16,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    check_activation_base(kind, displacement, alignment_bytes)?;
    let (address, value, member) = request(physical, kind, alternative, operands)?;
    let disp = i32::try_from(displacement).map_err(|_| Error::MemoryDisplacementOutsideI32)?;
    let mut bytes = if alignment_bytes == 1 {
        crate::frame_protocol::encode_frame_address_signed(physical, address, disp)
            .map_err(|_| Error::EncodedFormMismatch)?
    } else {
        let offset = u32::try_from(disp).map_err(|_| Error::EncodedFormMismatch)?;
        crate::encode_x86_64_aligned_frame_address(
            physical,
            address,
            offset,
            alignment_bytes,
            member,
        )
        .map_err(|_| Error::EncodedFormMismatch)?
    };
    if let Some(value) = value {
        bytes.extend_from_slice(
            &crate::encode_x86_64_pointer_memory(physical, value, address, 0, 8, false)
                .map_err(|_| Error::EncodedFormMismatch)?,
        );
    }
    finish(physical, address, value, alignment_bytes, bytes)
}

pub fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    alignment_bytes: u16,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    check_activation_base(kind, displacement, alignment_bytes)?;
    let (address, value, member) = request(physical, kind, alternative, operands)?;
    let disp = i32::try_from(displacement).map_err(|_| Error::MemoryDisplacementOutsideI32)?;
    let addr_bytes = if let Some(value) = value {
        crate::frame_protocol::decode_pointer_store_suffix(physical, value, address, bytes)
            .ok_or(Error::EncodedFormMismatch)?
    } else {
        bytes
    };
    if !crate::frame_protocol::validate_frame_address(
        physical,
        address,
        disp,
        alignment_bytes,
        member,
        addr_bytes,
    ) {
        return Err(Error::EncodedFormMismatch);
    }
    finish(physical, address, value, alignment_bytes, bytes.to_vec())
}
