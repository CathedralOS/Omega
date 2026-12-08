use super::emit::{append_base_displacement, modrm, rex, rex64, rr64};
use super::request_validation::{guard_canonical, resolve_registers};
use super::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior as Trap, RegisterViewId, SelectedInstructionKind as Kind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};
use selected_instructions::FrameStorageSlotId;

pub(super) mod frame;

mod indexed;

mod packed;

fn accessor_scalar_target(
    kind: Kind,
    alternative: MachineAlternativeKey,
) -> Result<Option<(Kind, MachineAlternativeKey)>, Error> {
    let Kind::AccessorScalarAccess {
        form, byte_offset, ..
    } = kind
    else {
        return Ok(None);
    };
    if alternative
        != (MachineAlternativeKey {
            family: Family::AccessorScalarAccess(form),
            variant: 0,
        })
    {
        return Err(Error::EncodedFormMismatch);
    }
    let ordinary = form
        .ordinary_kind(byte_offset)
        .ok_or(Error::EncodedFormMismatch)?;
    let family = form
        .ordinary_semantic()
        .ok_or(Error::EncodedFormMismatch)?
        .into();
    Ok(Some((
        ordinary,
        MachineAlternativeKey { family, variant: 0 },
    )))
}

fn store_width(kind: Kind) -> Result<u8, Error> {
    match kind {
        Kind::Store {
            byte_size: w @ (1 | 2 | 4 | 8),
            ..
        } => Ok(w),
        Kind::Store { .. } => Err(Error::EncodedFormMismatch),
        Kind::Load8 { .. } => Ok(1),
        Kind::Load16 { .. } => Ok(2),
        Kind::Load32 { .. } => Ok(4),
        _ => Ok(8),
    }
}

fn ordinary_request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<(Vec<u8>, X86_64SelectedFormFootprint), Error> {
    if matches!(
        kind,
        Kind::Store64 {
            slot: FrameStorageSlotId::Incoming { .. },
            ..
        }
    ) {
        return Err(Error::EncodedFormMismatch);
    }
    guard_canonical(physical)?;
    let width = store_width(kind)?;
    let (family, opcode, key) = match kind {
        Kind::Store { .. } => (
            Family::Store,
            if width == 1 { 0x88 } else { 0x89 },
            crate::X86_64_STORE,
        ),
        Kind::AddressOffset { .. } => (Family::AddressOffset, 0x8d, crate::X86_64_ADDRESS_OFFSET),
        Kind::Load8 { .. } => (Family::Load8, 0xb6, crate::X86_64_LOAD8),
        Kind::Load16 { .. } => (Family::Load16, 0xb7, crate::X86_64_LOAD16),
        Kind::Load32 { .. } => (Family::Load32, 0x8b, crate::X86_64_LOAD32),
        Kind::Load64 { .. } => (Family::Load64, 0x8b, crate::X86_64_LOAD64),
        _ => return Err(Error::AlternativeMismatch),
    };
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    if operands.len() != 2 {
        return Err(Error::OperandCountMismatch);
    }
    let regs = resolve_registers(physical, operands)?;
    let (base, reg) = (regs[0], regs[1]);
    let disp = i32::try_from(displacement).map_err(|_| Error::MemoryDisplacementOutsideI32)?;
    if matches!(
        kind,
        selected_instructions::load_width_triple_pattern!(byte_offset, ..)
            | Kind::Load64 { byte_offset }
            | Kind::Store { byte_offset, .. }
            | Kind::AddressOffset { byte_offset }
            if i64::from(byte_offset) != displacement
    ) {
        return Err(Error::EncodedFormMismatch);
    }
    let narrow_load = matches!(kind, Kind::Load8 { .. } | Kind::Load16 { .. });
    let mut bytes = Vec::with_capacity(9);
    if width == 2 && !narrow_load {
        bytes.push(0x66);
    }
    bytes.push(rex(width == 8 || narrow_load, reg, 0, base));
    if narrow_load {
        bytes.push(0x0f);
    }
    bytes.push(opcode);
    append_base_displacement(&mut bytes, reg, base, disp);

    let catalog = crate::x86_64_register_constraint_catalog_for(physical);
    let constraint = catalog
        .constraint(key)
        .expect("canonical memory constraint");
    let (reads, writes, memory, trap) = match kind {
        Kind::Store { .. } => (
            vec![0u16, 1],
            vec![],
            MemEff::WritePointerV1 { pointer_operand: 0 },
            Trap::MayArchitecturalFaultV1,
        ),
        Kind::AddressOffset { .. } => (vec![0], vec![1], MemEff::NoneV1, Trap::NeverV1),
        _ => (
            vec![0],
            vec![1],
            MemEff::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: u16::from(width),
            },
            Trap::MayArchitecturalFaultV1,
        ),
    };
    let footprint = X86_64SelectedFormFootprint {
        register_reads: reads.iter().map(|&i| operands[i as usize]).collect(),
        register_writes: writes.iter().map(|&i| operands[i as usize]).collect(),
        writes_rflags: false,
        encoded: MachineEncodedEffects {
            external_operand_reads: reads,
            external_operand_writes: writes,
            implicit_unit_uses: constraint.implicit_uses.clone(),
            implicit_unit_defs: constraint.implicit_defs.clone(),
            implicit_unit_clobbers: constraint.clobbers.clone(),
            memory,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap,
            control: MachineEncodedControlEffect::FallThroughV1,
        },
    };
    Ok((bytes, footprint))
}

pub fn encode_x86_64_selected_memory_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    if let Some((ord, alt)) = accessor_scalar_target(kind, alternative)? {
        return encode_x86_64_selected_memory_form(physical, ord, alt, operands, displacement);
    }
    if matches!(
        kind,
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
    ) {
        return frame::encode(physical, kind, alternative, operands, displacement, 1);
    }
    if matches!(
        kind,
        Kind::SaveFloatingControl { .. } | Kind::RestoreFloatingControl { .. }
    ) {
        return super::floating_control::encode_x86_64_selected_floating_control_form(
            physical,
            kind,
            alternative,
            operands,
            displacement,
        );
    }
    if matches!(kind, Kind::LoadPacked { .. } | Kind::StorePacked { .. }) {
        return packed::encode(physical, kind, alternative, operands, displacement);
    }
    if kind.indexed_load_bytes().is_some() {
        return indexed::encode(physical, kind, alternative, operands, displacement);
    }
    let (bytes, footprint) = ordinary_request(physical, kind, alternative, operands, displacement)?;
    Ok(ValidatedX86_64SelectedFormEncoding { bytes, footprint })
}

pub fn validate_x86_64_selected_memory_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    if let Some((ord, alt)) = accessor_scalar_target(kind, alternative)? {
        return validate_x86_64_selected_memory_form(
            physical,
            ord,
            alt,
            operands,
            displacement,
            bytes,
        );
    }
    if matches!(
        kind,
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
    ) {
        return frame::validate(
            physical,
            kind,
            alternative,
            operands,
            displacement,
            1,
            bytes,
        );
    }
    if matches!(
        kind,
        Kind::SaveFloatingControl { .. } | Kind::RestoreFloatingControl { .. }
    ) {
        return super::floating_control::validate_x86_64_selected_floating_control_form(
            physical,
            kind,
            alternative,
            operands,
            displacement,
            bytes,
        );
    }
    if matches!(kind, Kind::LoadPacked { .. } | Kind::StorePacked { .. }) {
        return packed::validate(physical, kind, alternative, operands, displacement, bytes);
    }
    if kind.indexed_load_bytes().is_some() {
        return indexed::validate(physical, kind, alternative, operands, displacement, bytes);
    }
    let (expected, footprint) =
        ordinary_request(physical, kind, alternative, operands, displacement)?;
    if bytes.len() != expected.len() {
        return Err(Error::MalformedEncoding);
    }
    if bytes != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint,
    })
}
