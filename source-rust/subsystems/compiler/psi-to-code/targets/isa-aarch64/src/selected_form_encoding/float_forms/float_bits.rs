// Encodes bitwise `fmov` transfers between allocatable AArch64 `d` views and
// 64-bit GPRs without interpreting the bit pattern.
use super::super::selected_forms::resolve_gpr64;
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
    let float_register = target_aarch64::Aarch64RegisterBank::D
        .encoding(physical, float_id)
        .filter(|_| {
            physical
                .model()
                .view(float_id)
                .is_some_and(|view| view.allocatable)
        })
        // @Cleanup: reuses the GPR64 error variant for rejected D-bank views.
        .ok_or(Error::UnknownOrNonGpr64View(float_id))?;
    let bits_register = resolve_gpr64(physical, bits_id)?;
    let word = if to_bits {
        enc::fmov_to_g(wide, bits_register, float_register)
    } else {
        enc::fmov_to_v(wide, float_register, bits_register)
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
