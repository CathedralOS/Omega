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

pub fn encode_x86_64_selected_jump_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    super::super::request_validation::guard_canonical(physical)?;
    if alternative
        != (MachineAlternativeKey {
            family: MachineAlternativeFamily::Jump,
            variant: 0,
        })
    {
        return Err(Error::AlternativeMismatch);
    }
    let d = i32::try_from(displacement).map_err(|_| Error::EncodedFormMismatch)?;
    let mut bytes = vec![0xe9];
    bytes.extend(d.to_le_bytes());
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: jump_footprint(physical),
    })
}

pub fn validate_x86_64_selected_jump_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let expected = encode_x86_64_selected_jump_form(physical, alternative, displacement)?;
    if bytes != expected.bytes() {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(expected)
}
