// Encodes and validates AArch64 FPCR save/restore boundary forms targeting
// 8-byte-aligned stack slots relative to `sp`.
use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    LocalStorageSlotId, MachineAlternativeKey, MachineSemanticKind, SelectedInstructionKind as Kind,
};
pub(crate) use target_aarch64::form_effects::floating_control::effects;

pub fn encode_aarch64_selected_floating_control_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<Encoded, Error> {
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
    let Ok(offset) = u32::try_from(displacement) else {
        return Err(Error::EncodedFormMismatch);
    };
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity()
        || !operands.is_empty()
        || alternative
            != (MachineAlternativeKey {
                family: semantic.into(),
                variant: 0,
            })
        || !offset.is_multiple_of(8)
    {
        return Err(Error::EncodedFormMismatch);
    }
    let restore = semantic == MachineSemanticKind::RestoreFloatingControl;
    let bytes = if restore {
        crate::encode_restore_fpcr_from_sp_displacement(offset)
    } else {
        crate::encode_save_fpcr_to_sp_displacement(offset)
    }
    .map_err(|_| Error::EncodedFormMismatch)?;
    Ok(Encoded {
        bytes,
        footprint: Footprint {
            register_reads: Vec::new(),
            register_writes: Vec::new(),
            writes_nzcv: false,
            encoded: effects(restore),
        },
    })
}

pub(crate) fn validate_aarch64_selected_floating_control_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let expected = encode_aarch64_selected_floating_control_form(
        physical,
        kind,
        alternative,
        operands,
        displacement,
    )?;
    if bytes != expected.bytes.as_slice() {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(expected)
}
