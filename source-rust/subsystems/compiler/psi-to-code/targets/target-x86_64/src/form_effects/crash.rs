// Declares machine effects for x86-64 user-mode crash (`ud2`, 2 bytes) and
// privileged crash/halt sequences (4 bytes).

use register_model::RegisterInstructionConstraint;
use selected_instructions::{
    MachineAlternativeFamily, MachineBarrier, MachineEffectDeclaration, MachineEncodedEffects,
    MachineMemoryEffect, MachineSemanticKind, MachineSizeKnowledge, MachineTrapBehavior,
};

pub fn declaration(constraint: &RegisterInstructionConstraint) -> MachineEffectDeclaration {
    MachineEffectDeclaration::crash(constraint, 2)
}

pub fn privileged_declaration(
    constraint: &RegisterInstructionConstraint,
) -> MachineEffectDeclaration {
    MachineEffectDeclaration::single(
        MachineSemanticKind::PrivilegedCrash,
        constraint.key,
        MachineMemoryEffect::NoneV1,
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::ControlFlow,
        MachineAlternativeFamily::PrivilegedCrash,
        MachineSizeKnowledge::ExactBytes(4),
        MachineEncodedEffects::privileged_stop_v1(&constraint.implicit_uses, &constraint.clobbers),
    )
}
