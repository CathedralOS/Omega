// Encodes and validates x86-64 Linux `syscall` supervisor-call sequences with `rax` call-number setup.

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
    let mut bytes = Vec::with_capacity(12);
    // Linux supervisor calls clobber flags and use RAX as the call number.
    // Pick the shortest encoding that zero-extends or loads the 64-bit call number
    // (`xor eax, eax` / `mov eax, imm32` / `movabs rax, imm64`), then emit `syscall`.
    if number == 0 {
        super::super::emit::append_self_clear(&mut bytes, 0);
    } else if let Ok(immediate) = u32::try_from(number) {
        bytes.push(0xb8);
        bytes.extend(immediate.to_le_bytes());
    } else {
        bytes.extend([0x48, 0xb8]);
        bytes.extend(number.to_le_bytes());
    }
    bytes.extend([0x0f, 0x05]);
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
