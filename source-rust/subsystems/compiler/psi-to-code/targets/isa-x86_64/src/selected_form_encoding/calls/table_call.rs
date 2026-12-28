// Encodes and validates x86-64 indirect table-call sequences (`mov r11, [reg + disp32]; call r11`).

use super::super::{
    MachineAlternativeKey, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};
use register_model::{RegisterOperandAccess, RegisterViewId, views_with_access};
use selected_instructions::SelectedNormalizedForeignCall;

pub fn encode_x86_64_selected_table_call_form(
    record: &SelectedNormalizedForeignCall,
    alternative: MachineAlternativeKey,
    views: &[RegisterViewId],
    accesses: &[RegisterOperandAccess],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (register, offset) = target_x86_64::form_effects::table_call::table_address(record)
        .ok_or(Error::EncodedFormMismatch)?;
    let [o0, o1, o2, o3] = offset.to_le_bytes();
    // `mov r11, [reg + disp32]; call r11` using caller-saved `r11` as the indirect target scratch.
    let bytes = [
        0x4c | (register >> 3),
        0x8b,
        0x98 | (register & 7),
        o0,
        o1,
        o2,
        o3,
        0x41,
        0xff,
        0xd3,
    ];
    validate_x86_64_selected_table_call_form(record, alternative, views, accesses, &bytes)
}

pub fn validate_x86_64_selected_table_call_form(
    record: &SelectedNormalizedForeignCall,
    alternative: MachineAlternativeKey,
    views: &[RegisterViewId],
    accesses: &[RegisterOperandAccess],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let encoded = target_x86_64::inspection::selected_table_call_effects(
        record,
        alternative,
        views,
        accesses,
        bytes,
    )
    .ok_or(Error::EncodedFormMismatch)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint: X86_64SelectedFormFootprint {
            register_reads: views_with_access(views, accesses, RegisterOperandAccess::Use),
            register_writes: views_with_access(views, accesses, RegisterOperandAccess::Def),
            writes_rflags: true,
            encoded,
        },
    })
}
