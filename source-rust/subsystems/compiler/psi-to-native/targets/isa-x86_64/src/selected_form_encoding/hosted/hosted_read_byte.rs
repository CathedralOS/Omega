use super::super::{
    MachineAlternativeFamily, MachineAlternativeKey, RegisterViewId, SelectedInstructionKind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};
use selected_instructions::LocalStorageSlotId;
use target::NativeTarget;
pub use target_x86_64::inspection::decode_x86_64_selected_hosted_read_byte;

fn request(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<u32, Error> {
    if !crate::hosted_syscall_target(target)
        || physical.identity() != crate::canonical_x86_64_physical_register_model_identity()
        || !matches!(
            kind,
            SelectedInstructionKind::HostedReadByte {
                slot: LocalStorageSlotId::Structural { .. }
            }
        )
        || alternative
            != (MachineAlternativeKey {
                family: MachineAlternativeFamily::HostedReadByte,
                variant: 0,
            })
        || !operands.is_empty()
        || displacement < 0
        || displacement % 4 != 0
        || displacement > 2_147_483_640
    {
        return Err(Error::EncodedFormMismatch);
    }
    u32::try_from(displacement).map_err(|_| Error::EncodedFormMismatch)
}

fn finish(bytes: Vec<u8>) -> ValidatedX86_64SelectedFormEncoding {
    ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: Vec::new(),
            register_writes: Vec::new(),
            writes_rflags: true,
            encoded: target_x86_64::form_effects::hosted_read_byte::effects(),
        },
    }
}

pub fn encode_x86_64_selected_hosted_read_byte_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let disp = request(target, physical, kind, alternative, operands, displacement)?;
    let bytes = if target == NativeTarget::macos_x64() {
        crate::encode_darwin_read_byte_to_stack(disp, disp + 4)
    } else {
        crate::encode_linux_read_byte_to_stack(disp, disp + 4)
    }
    .map_err(|_| Error::EncodedFormMismatch)?;
    Ok(finish(bytes))
}

pub fn validate_x86_64_selected_hosted_read_byte_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let disp = request(target, physical, kind, alternative, operands, displacement)?;
    if decode_x86_64_selected_hosted_read_byte(target, bytes) != Some(disp) {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(finish(bytes.to_vec()))
}
