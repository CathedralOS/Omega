// Effect and size declarations for the hosted 32-bit process-exit sequence on Linux and macOS ARM64.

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
    target: NativeTarget,
) -> Result<MachineEncodedEffects, crate::form_effects::MissingRegister> {
    let units = crate::form_effects::cached_units();
    // Linux passes the syscall number in x8 while macOS uses x16; the 16-byte
    // sequence ends with a trailing BRK so control traps if exit ever returns.
    let clobbers = if target == NativeTarget::macos_arm64() {
        units.slice(units.hosted_exit_macos_clobbers).to_vec()
    } else {
        units.slice(units.hosted_exit_linux_clobbers).to_vec()
    };
    Ok(MachineEncodedEffects {
        external_operand_reads: vec![0],
        external_operand_writes: Vec::new(),
        implicit_state: selected_instructions::ImplicitMachineState::None,
        implicit_unit_uses: units.slice(units.pc_units).to_vec(),
        implicit_unit_defs: Vec::new(),
        implicit_unit_clobbers: clobbers,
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
        MachineSizeKnowledge::ExactBytes(16),
        effects(target)?,
    ))
}
