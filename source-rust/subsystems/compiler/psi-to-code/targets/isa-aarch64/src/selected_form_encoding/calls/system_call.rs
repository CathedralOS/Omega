// Encodes and validates Linux AArch64 `svc #0` system-call forms with a
// fixed 4-word `movz`/`movk` materialization of the syscall number into `x8`.

use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use register_model::{
    RegisterOperandAccess, RegisterViewId, ValidatedPhysicalRegisterModel, views_with_access,
};
use selected_instructions::{MachineAlternativeKey, SelectedInstructionKind};
use target::NativeTarget;

pub fn encode_aarch64_selected_system_call_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    number: i64,
) -> Result<Encoded, Error> {
    // Always emit all four halfwords into `x8` so the sequence has a fixed
    // 20-byte footprint regardless of the syscall number.
    let syscall_number = number as u64;
    let bytes = enc::words_to_bytes_20([
        enc::movz(8, syscall_number as u16, 0),
        enc::movk(8, (syscall_number >> 16) as u16, 1),
        enc::movk(8, (syscall_number >> 32) as u16, 2),
        enc::movk(8, (syscall_number >> 48) as u16, 3),
        enc::SVC_0,
    ]);
    validate_aarch64_selected_system_call_form(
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

pub fn validate_aarch64_selected_system_call_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    number: i64,
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let effects = target_aarch64::inspection::selected_system_call_effects(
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
    Ok(Encoded {
        bytes: bytes.to_vec(),
        footprint: Footprint {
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
            writes_nzcv: true,
            encoded: effects,
        },
    })
}
