// Declares machine effects and encoder-resolved size bounds (9..=12 bytes) for
// the x86-64 hosted process-exit syscall/stub sequence.

use register_model::RegisterConstraintKey;
use selected_instructions::MachineAlternativeFamily;
use selected_instructions::MachineBarrier;
use selected_instructions::MachineEffectDeclaration;
use selected_instructions::MachineEncodedControlEffect;
use selected_instructions::MachineEncodedEffects;
use selected_instructions::MachineEncodedMemoryEffect;
use selected_instructions::MachineEncodedStackEffect;
use selected_instructions::MachineEncodedTrapBehavior;
use selected_instructions::MachineMemoryEffect;
use selected_instructions::MachineSemanticKind;
use selected_instructions::MachineSizeKnowledge;
use selected_instructions::MachineTrapBehavior;
use target::NativeTarget;

pub fn effects(
    _target: NativeTarget,
) -> Result<MachineEncodedEffects, crate::form_effects::MissingRegister> {
    let cached = super::cached_units();
    Ok(MachineEncodedEffects {
        external_operand_reads: vec![0],
        external_operand_writes: Vec::new(),
        implicit_state: selected_instructions::ImplicitMachineState::None,
        implicit_unit_uses: cached.slice(cached.rip).to_vec(),
        implicit_unit_defs: Vec::new(),
        implicit_unit_clobbers: cached.slice(cached.hosted_exit_clobbers).to_vec(),
        memory: MachineEncodedMemoryEffect::NoneV1,
        stack: MachineEncodedStackEffect::UnchangedV1,
        trap: MachineEncodedTrapBehavior::HostedExitReturnedV1,
        control: MachineEncodedControlEffect::HostedExitOrTrapV1,
    })
}

pub fn declaration(
    target: NativeTarget,
    constraint: RegisterConstraintKey,
) -> Result<MachineEffectDeclaration, crate::form_effects::MissingRegister> {
    Ok(MachineEffectDeclaration::single(
        MachineSemanticKind::HostedExitProcessI32,
        constraint,
        MachineMemoryEffect::NoneV1,
        MachineTrapBehavior::HostedExitReturnedV1,
        MachineBarrier::ExternalEffect,
        MachineAlternativeFamily::HostedExitProcessI32,
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 9,
            maximum_bytes: Some(12),
        },
        effects(target)?,
    ))
}
