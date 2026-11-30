use super::super::selected_forms::resolve_registers;
use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeKey, MachineEncodedEffects, SelectedInstructionKind,
    float_bit_transfer_properties,
};

pub(in crate::selected_form_encoding) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    values: &[RegisterViewId],
) -> Result<Encoded, Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    let (family, to_bits, wide) =
        float_bit_transfer_properties(kind).ok_or(Error::AlternativeMismatch)?;
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    let [source, destination] = values else {
        return Err(Error::OperandCountMismatch);
    };
    let (float_id, bits_id) = if to_bits {
        (*source, *destination)
    } else {
        (*destination, *source)
    };
    let float_view = physical
        .model()
        .view(float_id)
        .ok_or(Error::UnknownOrNonGpr64View(float_id))?;
    let float_reg = float_view
        .name
        .strip_prefix('d')
        .and_then(|s| s.parse::<u8>().ok())
        .filter(|n| *n <= 31)
        .filter(|_| float_view.bits == 64 && float_view.allocatable)
        .ok_or(Error::UnknownOrNonGpr64View(float_id))?;
    let bits_reg = resolve_registers(physical, &[bits_id])?[0];
    let word = if to_bits {
        enc::fmov_to_g(wide, bits_reg, float_reg)
    } else {
        enc::fmov_to_v(wide, float_reg, bits_reg)
    };
    Ok(Encoded {
        bytes: word.to_le_bytes().to_vec(),
        footprint: Footprint {
            register_reads: vec![values[0]],
            register_writes: vec![values[1]],
            writes_nzcv: false,
            encoded: MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]),
        },
    })
}
