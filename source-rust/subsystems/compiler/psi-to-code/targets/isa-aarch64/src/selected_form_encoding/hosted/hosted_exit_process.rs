// Encodes and validates the 16-byte AArch64 `exit_process(status)` syscall
// sequence for Linux (`svc #0`) and macOS (`svc #0x80`), trapping on return.
use super::super::selected_forms::resolve_gpr64;
use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily as Fam, MachineAlternativeKey, SelectedInstructionKind as Kind,
};
use target::NativeTarget;
pub use target_aarch64::inspection::decode_aarch64_selected_hosted_exit_process_i32;

fn build_hosted_exit_process_bytes(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<[u8; 16], Error> {
    if ![NativeTarget::linux_arm64(), NativeTarget::macos_arm64()].contains(&target)
        || physical.identity() != crate::canonical_aarch64_physical_register_model_identity()
        || kind != Kind::HostedExitProcessI32
        || alternative
            != (MachineAlternativeKey {
                family: Fam::HostedExitProcessI32,
                variant: 0,
            })
    {
        return Err(Error::EncodedFormMismatch);
    }
    let register = match operands {
        [only] => resolve_gpr64(physical, *only)?,
        _ => {
            for &id in operands {
                let _ = resolve_gpr64(physical, id)?;
            }
            return Err(Error::EncodedFormMismatch);
        }
    };
    // mov w0, w(reg); mov x16, #1 (Darwin) / mov x8, #94 (Linux exit_group);
    // svc; trailing `brk #0` traps if the kernel ever returns from exit.
    let darwin = target == NativeTarget::macos_arm64();
    Ok(enc::words_to_bytes_16([
        0x2a00_03e0 | (u32::from(register) << 16),
        if darwin { 0xd280_0030 } else { 0xd280_0bc8 },
        if darwin { enc::SVC_80 } else { enc::SVC_0 },
        enc::BRK_0,
    ]))
}

fn finish_hosted_exit_process(
    target: NativeTarget,
    operands: &[RegisterViewId],
    bytes: [u8; 16],
) -> Result<Encoded, Error> {
    Ok(Encoded {
        bytes: bytes.to_vec(),
        footprint: Footprint {
            register_reads: operands.to_vec(),
            register_writes: Vec::new(),
            writes_nzcv: true,
            encoded: target_aarch64::form_effects::hosted_exit_process::effects(target)
                .map_err(|_| Error::EncodedFormMismatch)?,
        },
    })
}

pub fn encode_aarch64_selected_hosted_exit_process_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Encoded, Error> {
    let bytes = build_hosted_exit_process_bytes(target, physical, kind, alternative, operands)?;
    finish_hosted_exit_process(target, operands, bytes)
}

pub fn validate_aarch64_selected_hosted_exit_process_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let expected = build_hosted_exit_process_bytes(target, physical, kind, alternative, operands)?;
    if bytes != expected.as_slice() {
        return Err(Error::EncodedFormMismatch);
    }
    finish_hosted_exit_process(target, operands, expected)
}
