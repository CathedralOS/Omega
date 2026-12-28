// Declares machine effects and encoder-resolved size bounds (9..=12 bytes) for
// the x86-64 hosted process-exit syscall/stub sequence.

use register_model::RegisterConstraintKey;
use selected_instructions::{
    MachineEffectDeclaration, MachineEncodedEffects, MachineSizeKnowledge,
};
use target::NativeTarget;

pub fn effects(
    _target: NativeTarget,
) -> Result<MachineEncodedEffects, crate::form_effects::MissingRegister> {
    let cached = super::cached_units();
    Ok(MachineEncodedEffects::hosted_exit_process_v1(
        cached.slice(cached.rip).to_vec(),
        cached.slice(cached.hosted_exit_clobbers).to_vec(),
    ))
}

pub fn declaration(
    target: NativeTarget,
    constraint: RegisterConstraintKey,
) -> Result<MachineEffectDeclaration, crate::form_effects::MissingRegister> {
    Ok(MachineEffectDeclaration::hosted_exit_process(
        constraint,
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 9,
            maximum_bytes: Some(12),
        },
        effects(target)?,
    ))
}
