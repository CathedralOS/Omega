// Encodes and validates AArch64 FPCR save/restore boundary forms targeting
// 8-byte-aligned stack slots relative to `sp`.
use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{MachineAlternativeKey, SelectedInstructionKind as Kind};
pub(crate) use target_aarch64::form_effects::floating_control::effects;

pub fn encode_aarch64_selected_floating_control_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<Encoded, Error> {
    let (restore, offset) = normalized_foreign_call_plan::floating_control_request(
        physical,
        crate::canonical_aarch64_physical_register_model_identity(),
        kind,
        alternative,
        operands,
        displacement,
        i64::from(u32::MAX),
    )
    .ok_or(Error::EncodedFormMismatch)?;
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
