// Encodes and validates the x86-64 unconditional near jump (`jmp rel32`, `0xe9`).

use super::super::{
    MachineAlternativeFamily, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, ValidatedPhysicalRegisterModel,
    ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError as Error,
    X86_64SelectedFormFootprint,
};

fn jump_footprint(physical: &ValidatedPhysicalRegisterModel) -> X86_64SelectedFormFootprint {
    let pc = physical
        .model()
        .view_named("rip")
        .expect("canonical RIP")
        .units
        .clone();
    X86_64SelectedFormFootprint {
        register_reads: vec![],
        register_writes: vec![],
        writes_rflags: false,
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

fn encode_jump_bytes(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    displacement: i64,
) -> Result<[u8; 5], Error> {
    super::super::request_validation::guard_canonical(physical)?;
    if alternative
        != (MachineAlternativeKey {
            family: MachineAlternativeFamily::Jump,
            variant: 0,
        })
    {
        return Err(Error::AlternativeMismatch);
    }
    // `jmp rel32` updates only `rip` and leaves `rflags` untouched.
    let displacement_i32 = i32::try_from(displacement).map_err(|_| Error::EncodedFormMismatch)?;
    let [b0, b1, b2, b3] = displacement_i32.to_le_bytes();
    Ok([0xe9, b0, b1, b2, b3])
}

pub fn encode_x86_64_selected_jump_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let encoded = encode_jump_bytes(physical, alternative, displacement)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: encoded.to_vec(),
        footprint: jump_footprint(physical),
    })
}

pub fn validate_x86_64_selected_jump_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let expected = encode_jump_bytes(physical, alternative, displacement)?;
    if bytes != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: expected.to_vec(),
        footprint: jump_footprint(physical),
    })
}
