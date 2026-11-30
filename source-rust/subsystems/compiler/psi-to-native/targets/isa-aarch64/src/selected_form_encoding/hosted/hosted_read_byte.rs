use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    LocalStorageSlotId, MachineAlternativeFamily as Fam, MachineAlternativeKey,
    SelectedInstructionKind as Kind,
};
use target::NativeTarget;
pub(crate) use target_aarch64::form_effects::hosted_read_byte::effects;
pub use target_aarch64::inspection::decode_aarch64_selected_hosted_read_byte;

pub fn encode_aarch64_selected_hosted_read_byte_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<Encoded, Error> {
    if ![NativeTarget::linux_arm64(), NativeTarget::macos_arm64()].contains(&target)
        || physical.identity() != crate::canonical_aarch64_physical_register_model_identity()
        || !matches!(
            kind,
            Kind::HostedReadByte {
                slot: LocalStorageSlotId::Structural { .. }
            }
        )
        || alternative
            != (MachineAlternativeKey {
                family: Fam::HostedReadByte,
                variant: 0,
            })
        || !operands.is_empty()
        || displacement < 0
        || displacement % 4 != 0
        || displacement
            .checked_add(4)
            .is_none_or(|p| u32::try_from(p).is_err())
    {
        return Err(Error::EncodedFormMismatch);
    }
    let disp = u32::try_from(displacement).map_err(|_| Error::EncodedFormMismatch)?;
    let bytes = if target == NativeTarget::macos_arm64() {
        crate::encode_macos_read_byte_to_stack(disp, disp + 4)
    } else {
        crate::encode_linux_read_byte_to_stack(disp, disp + 4)
    }
    .map_err(|_| Error::EncodedFormMismatch)?;
    Ok(Encoded {
        bytes,
        footprint: Footprint {
            register_reads: Vec::new(),
            register_writes: Vec::new(),
            writes_nzcv: true,
            encoded: effects(target),
        },
    })
}

pub fn validate_aarch64_selected_hosted_read_byte_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let expected = encode_aarch64_selected_hosted_read_byte_form(
        target,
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
