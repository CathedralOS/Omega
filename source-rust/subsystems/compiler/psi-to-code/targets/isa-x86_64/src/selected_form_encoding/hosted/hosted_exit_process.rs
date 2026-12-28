// Encodes and validates the hosted x86-64 process-exit syscall sequence (`mov edi, reg; mov eax, sys_exit; syscall; ud2`).

use super::super::request_validation::resolve_registers;
use super::super::{
    MachineAlternativeFamily, MachineAlternativeKey, RegisterViewId, SelectedInstructionKind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};
use target::NativeTarget;
pub use target_x86_64::inspection::decode_x86_64_selected_hosted_exit_process_i32;

fn request(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<(u8, u32), Error> {
    let syscall = crate::hosted_exit_syscall_number(target).ok_or(Error::EncodedFormMismatch)?;
    if physical.identity() != crate::canonical_x86_64_physical_register_model_identity()
        || kind != SelectedInstructionKind::HostedExitProcessI32
        || alternative
            != (MachineAlternativeKey {
                family: MachineAlternativeFamily::HostedExitProcessI32,
                variant: 0,
            })
    {
        return Err(Error::EncodedFormMismatch);
    }
    let registers = resolve_registers(physical, operands)?;
    let &[reg] = registers.as_slice() else {
        return Err(Error::EncodedFormMismatch);
    };
    Ok((reg, syscall))
}

fn finish(
    target: NativeTarget,
    operands: &[RegisterViewId],
    bytes: Vec<u8>,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let encoded = target_x86_64::form_effects::hosted_exit_process::effects(target)
        .map_err(|_| Error::EncodedFormMismatch)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: operands.to_vec(),
            register_writes: Vec::new(),
            writes_rflags: true,
            encoded,
        },
    })
}

pub fn encode_x86_64_selected_hosted_exit_process_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (register, syscall) = request(target, physical, kind, alternative, operands)?;
    let [s0, s1, s2, s3] = syscall.to_le_bytes();
    // Exit consumes only the i32 status in EDI and cannot return normally.
    // Skip the `mov edi, reg` when the status is already in `rdi` (code 7), and append
    // `ud2` (`0x0f 0x0b`) after `syscall` so execution traps if the kernel ever returns.
    let mut bytes = Vec::with_capacity(12);
    if register != 7 {
        bytes.extend([
            0x40 | ((register >> 3) << 2),
            0x89,
            0xc7 | ((register & 7) << 3),
        ]);
    }
    bytes.extend([0xb8, s0, s1, s2, s3, 0x0f, 0x05, 0x0f, 0x0b]);
    finish(target, operands, bytes)
}

pub fn validate_x86_64_selected_hosted_exit_process_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (register, _) = request(target, physical, kind, alternative, operands)?;
    if target_x86_64::inspection::decode_hosted_exit_process_register(target, bytes)
        != Some(register)
    {
        return Err(Error::EncodedFormMismatch);
    }
    finish(target, operands, bytes.to_vec())
}
