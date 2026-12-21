// Encodes and validates AArch64 unconditional relative `b imm26` jump forms.

use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use register_model::ValidatedPhysicalRegisterModel;
use selected_instructions::{
    MachineAlternativeFamily as Fam, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior,
};

fn jump_footprint(physical: &ValidatedPhysicalRegisterModel) -> Footprint {
    let pc = physical
        .model()
        .view_named("pc")
        .expect("canonical model has PC")
        .units
        .clone();
    Footprint {
        register_reads: vec![],
        register_writes: vec![],
        writes_nzcv: false,
        encoded: MachineEncodedEffects {
            external_operand_reads: vec![],
            external_operand_writes: vec![],
            implicit_state: selected_instructions::ImplicitMachineState::None,
            implicit_unit_uses: pc.clone(),
            implicit_unit_defs: pc,
            implicit_unit_clobbers: vec![],
            memory: MachineEncodedMemoryEffect::NoneV1,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::UnconditionalRelativeBranchV1,
        },
    }
}

pub fn encode_aarch64_selected_jump_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    displacement: i64,
) -> Result<Encoded, Error> {
    // `b` encodes a signed 26-bit word offset from itself (±128 MiB).
    if displacement % 4 != 0 {
        return Err(Error::BranchDisplacementMisaligned);
    }
    let words = displacement / 4;
    if !(-(1_i64 << 25)..(1_i64 << 25)).contains(&words) {
        return Err(Error::BranchDisplacementOutsideImm26);
    }
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    if alternative
        != (MachineAlternativeKey {
            family: Fam::Jump,
            variant: 0,
        })
    {
        return Err(Error::AlternativeMismatch);
    }
    Ok(Encoded {
        bytes: enc::b(words as i32).to_le_bytes().to_vec(),
        footprint: jump_footprint(physical),
    })
}

pub fn validate_aarch64_selected_jump_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    displacement: i64,
    bytes: &[u8],
) -> Result<Encoded, Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    if alternative
        != (MachineAlternativeKey {
            family: Fam::Jump,
            variant: 0,
        })
    {
        return Err(Error::AlternativeMismatch);
    }
    if bytes.len() != 4 {
        return Err(Error::MalformedEncoding);
    }
    let expected = encode_aarch64_selected_jump_form(physical, alternative, displacement)
        .map_err(|_| Error::EncodedFormMismatch)?;
    if bytes != expected.bytes.as_slice() {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(expected)
}
