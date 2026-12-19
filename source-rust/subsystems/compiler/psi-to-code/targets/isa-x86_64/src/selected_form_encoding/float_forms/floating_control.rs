// Encodes and validates MXCSR save (`stmxcsr`) and restore (`ldmxcsr`) at boundary stack slots.

use super::*;
pub(crate) use target_x86_64::form_effects::floating_control::effects;

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<(bool, u32), Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let semantic = match kind {
        Kind::SaveFloatingControl {
            slot: LocalStorageSlotId::Boundary { .. },
        } => MachineSemanticKind::SaveFloatingControl,
        Kind::RestoreFloatingControl {
            slot: LocalStorageSlotId::Boundary { .. },
        } => MachineSemanticKind::RestoreFloatingControl,
        _ => return Err(Error::EncodedFormMismatch),
    };
    // Boundary MXCSR slots must be non-negative, 8-byte aligned `[rsp + offset]` displacements.
    if physical.identity() != crate::canonical_x86_64_physical_register_model_identity()
        || !operands.is_empty()
        || alternative
            != (MachineAlternativeKey {
                family: semantic.into(),
                variant: 0,
            })
        || !(0..=i64::from(i32::MAX)).contains(&displacement)
        || displacement % 8 != 0
    {
        return Err(Error::EncodedFormMismatch);
    }
    let offset = u32::try_from(displacement).map_err(|_| Error::EncodedFormMismatch)?;
    Ok((
        semantic == MachineSemanticKind::RestoreFloatingControl,
        offset,
    ))
}

fn encode_bytes(restore: bool, offset: u32) -> Result<Vec<u8>, Error> {
    if restore {
        crate::encode_ldmxcsr_rsp_displacement(offset)
    } else {
        crate::encode_stmxcsr_rsp_displacement(offset)
    }
    .map_err(|_| Error::EncodedFormMismatch)
}

fn finish(restore: bool, bytes: Vec<u8>) -> ValidatedX86_64SelectedFormEncoding {
    ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: Vec::new(),
            register_writes: Vec::new(),
            writes_rflags: false,
            encoded: effects(restore),
        },
    }
}

pub(crate) fn encode_x86_64_selected_floating_control_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (restore, offset) = request(physical, kind, alternative, operands, displacement)?;
    Ok(finish(restore, encode_bytes(restore, offset)?))
}

pub(crate) fn validate_x86_64_selected_floating_control_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (restore, offset) = request(physical, kind, alternative, operands, displacement)?;
    let expected = encode_bytes(restore, offset)?;
    if bytes != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(finish(restore, expected))
}
