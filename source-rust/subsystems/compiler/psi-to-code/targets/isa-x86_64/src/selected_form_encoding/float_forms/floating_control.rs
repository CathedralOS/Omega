// Encodes and validates MXCSR save (`stmxcsr`) and restore (`ldmxcsr`) at boundary stack slots.

use super::*;
pub(crate) use target_x86_64::form_effects::floating_control::effects;

pub(crate) fn encode_x86_64_selected_floating_control_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (restore, offset) = normalized_foreign_call_plan::floating_control_request(
        physical,
        crate::canonical_x86_64_physical_register_model_identity(),
        kind,
        alternative,
        operands,
        displacement,
        i64::from(i32::MAX),
    )
    .ok_or(Error::EncodedFormMismatch)?;
    let bytes = if restore {
        crate::encode_ldmxcsr_rsp_displacement(offset)
    } else {
        crate::encode_stmxcsr_rsp_displacement(offset)
    }
    .map_err(|_| Error::EncodedFormMismatch)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: Vec::new(),
            register_writes: Vec::new(),
            writes_rflags: false,
            encoded: effects(restore),
        },
    })
}

pub(crate) fn validate_x86_64_selected_floating_control_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let expected = encode_x86_64_selected_floating_control_form(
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
