// Declares the immediate x86-64 I/O port-write (`out dx, al`) effect and fixed byte width.

use register_model::RegisterConstraintKey;
use selected_instructions::MachineAlternativeFamily;
use selected_instructions::MachineBarrier;
use selected_instructions::MachineEffectDeclaration;
use selected_instructions::MachineEncodedEffects;
use selected_instructions::MachineEncodedTrapBehavior;
use selected_instructions::MachineMemoryEffect;
use selected_instructions::MachineSemanticKind;
use selected_instructions::MachineSizeKnowledge;
use selected_instructions::MachineTrapBehavior;

pub fn effects() -> MachineEncodedEffects {
    MachineEncodedEffects {
        implicit_unit_clobbers: {
            let cached = super::cached_units();
            cached.slice(cached.port_write_clobbers).to_vec()
        },
        trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ..MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new())
    }
}

pub fn declaration(constraint: RegisterConstraintKey) -> MachineEffectDeclaration {
    MachineEffectDeclaration::single(
        MachineSemanticKind::PortWrite,
        constraint,
        MachineMemoryEffect::NoneV1,
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::ExternalEffect,
        MachineAlternativeFamily::PortWrite,
        MachineSizeKnowledge::ExactBytes(IMMEDIATE_PORT_WRITE_WIDTH as u16),
        effects(),
    )
}

// Matches `inspection::decode_immediate_port_write`: `mov r10, imm64` (10) +
// `mov edx, r10d` (3) + `mov r11, imm64` (10) + `mov eax, r11d` (3) + `out dx, al` (1).
pub const IMMEDIATE_PORT_WRITE_WIDTH: usize = 27;
