use super::super::{
    MachineAlternativeKey, SelectedInstructionKind, ValidatedPhysicalRegisterModel,
    ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError as Error,
    X86_64SelectedFormFootprint,
};
use register_model::{RegisterOperandAccess, RegisterViewId, views_with_access};
use target::NativeTarget;

pub fn encode_x86_64_selected_system_call_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    number: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let [n0, n1, n2, n3, n4, n5, n6, n7] = number.to_le_bytes();
    let bytes = [0x48, 0xb8, n0, n1, n2, n3, n4, n5, n6, n7, 0x0f, 0x05];
    validate_x86_64_selected_system_call_form(
        target,
        physical,
        kind,
        alternative,
        operand_views,
        operand_accesses,
        number,
        &bytes,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn validate_x86_64_selected_system_call_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    number: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let encoded = target_x86_64::inspection::selected_system_call_effects(
        target,
        physical,
        kind,
        alternative,
        operand_views,
        operand_accesses,
        number,
        bytes,
    )
    .ok_or(Error::EncodedFormMismatch)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint: X86_64SelectedFormFootprint {
            register_reads: views_with_access(
                operand_views,
                operand_accesses,
                RegisterOperandAccess::Use,
            ),
            register_writes: views_with_access(
                operand_views,
                operand_accesses,
                RegisterOperandAccess::Def,
            ),
            writes_rflags: true,
            encoded,
        },
    })
}
