// Encodes and validates the hosted x86-64 single-byte stdout write syscall sequence with failure trap.

use super::super::request_validation::resolve_registers;
use super::super::{
    MachineAlternativeFamily, MachineAlternativeKey, RegisterViewId, SelectedInstructionKind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};
use selected_instructions::LocalStorageSlotId;
use target::NativeTarget;
pub use target_x86_64::inspection::decode_x86_64_selected_hosted_write_byte_i32;

fn request(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<(u8, i32), Error> {
    if !crate::hosted_syscall_target(target)
        || physical.identity() != crate::canonical_x86_64_physical_register_model_identity()
        || !matches!(
            kind,
            SelectedInstructionKind::HostedWriteByteI32 {
                slot } if matches!(slot.expand(),LocalStorageSlotId::Boundary { .. })
        )
        || alternative
            != (MachineAlternativeKey {
                family: MachineAlternativeFamily::HostedWriteByteI32,
                variant: 0,
            })
        || !(0..=i64::from(i32::MAX)).contains(&displacement)
    {
        return Err(Error::EncodedFormMismatch);
    }
    let registers = resolve_registers(physical, operands)?;
    let &[reg] = registers.as_slice() else {
        return Err(Error::EncodedFormMismatch);
    };
    let disp = i32::try_from(displacement).map_err(|_| Error::EncodedFormMismatch)?;
    Ok((reg, disp))
}

fn finish(operands: &[RegisterViewId], bytes: Vec<u8>) -> ValidatedX86_64SelectedFormEncoding {
    ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: operands.to_vec(),
            register_writes: Vec::new(),
            writes_rflags: true,
            encoded: target_x86_64::form_effects::hosted_write_byte::effects(),
        },
    }
}

pub fn encode_x86_64_selected_hosted_write_byte_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (register, disp) = request(target, physical, kind, alternative, operands, displacement)?;
    let kernel = crate::hosted_kernel::hosted_kernel(target).ok_or(Error::EncodedFormMismatch)?;
    let disp_bytes = disp.to_le_bytes();
    let write_bytes = kernel.write.to_le_bytes();
    // Spill the byte to the boundary slot `[rsp + disp]`, invoke `write(1, &slot, 1)`, and trap
    // with `ud2` on error: BSD/macOS kernels report failure via CF=1 (`jc` jumps straight to `ud2`),
    // while all targets require `rax > 0` (`test rax, rax; jg +2; ud2`).
    let mut bytes = Vec::with_capacity(if kernel.carry_reports_failure { 42 } else { 40 });
    bytes.extend_from_slice(&[
        0x40 | ((register >> 3) << 2),
        0x88,
        0x84 | ((register & 7) << 3),
        0x24,
        disp_bytes[0],
        disp_bytes[1],
        disp_bytes[2],
        disp_bytes[3],
        0xbf,
        1,
        0,
        0,
        0,
        0x48,
        0x8d,
        0xb4,
        0x24,
        disp_bytes[0],
        disp_bytes[1],
        disp_bytes[2],
        disp_bytes[3],
        0xba,
        1,
        0,
        0,
        0,
        0xb8,
        write_bytes[0],
        write_bytes[1],
        write_bytes[2],
        write_bytes[3],
        0x0f,
        0x05,
    ]);
    if kernel.carry_reports_failure {
        bytes.extend_from_slice(&[0x72, 0x05]);
    }
    bytes.extend_from_slice(&[0x48, 0x85, 0xc0, 0x7f, 0x02, 0x0f, 0x0b]);
    Ok(finish(operands, bytes))
}

pub fn validate_x86_64_selected_hosted_write_byte_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (register, disp) = request(target, physical, kind, alternative, operands, displacement)?;
    if target_x86_64::inspection::decode_hosted_write_byte_register(target, bytes)
        != Some((register, disp as u32))
    {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(finish(operands, bytes.to_vec()))
}
