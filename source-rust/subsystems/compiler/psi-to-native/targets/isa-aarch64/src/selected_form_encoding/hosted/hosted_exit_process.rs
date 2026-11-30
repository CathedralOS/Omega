use super::super::selected_forms::resolve_registers;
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

pub fn encode_aarch64_selected_hosted_exit_process_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Encoded, Error> {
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
    let regs = resolve_registers(physical, operands)?;
    let [reg] = regs.as_slice() else {
        return Err(Error::EncodedFormMismatch);
    };
    let darwin = target == NativeTarget::macos_arm64();
    let words = [
        0x2a00_03e0 | (u32::from(*reg) << 16),
        if darwin { 0xd280_0030 } else { 0xd280_0bc8 },
        if darwin { enc::SVC_80 } else { enc::SVC_0 },
        enc::BRK_0,
    ];
    Ok(Encoded {
        bytes: enc::to_bytes(&words),
        footprint: Footprint {
            register_reads: operands.to_vec(),
            register_writes: Vec::new(),
            writes_nzcv: true,
            encoded: target_aarch64::form_effects::hosted_exit_process::effects(target)
                .map_err(|_| Error::EncodedFormMismatch)?,
        },
    })
}

pub fn validate_aarch64_selected_hosted_exit_process_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let expected = encode_aarch64_selected_hosted_exit_process_form(
        target,
        physical,
        kind,
        alternative,
        operands,
    )?;
    if bytes != expected.bytes.as_slice() {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(expected)
}
