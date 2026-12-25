// Declares machine effects for saving (`stmxcsr`) and restoring (`ldmxcsr`)
// x86-64 `MXCSR` floating-point control state in a 4-byte stack frame slot.

use register_model::RegisterConstraintKey;
use selected_instructions::MachineBarrier;
use selected_instructions::MachineEffectDeclaration;
use selected_instructions::MachineEncodedControlEffect;
use selected_instructions::MachineEncodedEffects;
use selected_instructions::MachineEncodedMemoryEffect;
use selected_instructions::MachineEncodedStackEffect;
use selected_instructions::MachineEncodedTrapBehavior;
use selected_instructions::MachineMemoryEffect;
use selected_instructions::MachineSemanticKind;
use selected_instructions::MachineTrapBehavior;

pub fn effects(restore: bool) -> MachineEncodedEffects {
    let cached = super::cached_units();
    MachineEncodedEffects {
        external_operand_reads: Vec::new(),
        external_operand_writes: Vec::new(),
        implicit_state: selected_instructions::ImplicitMachineState::None,
        implicit_unit_uses: if restore {
            cached.slice(cached.rsp).to_vec()
        } else {
            cached.slice(cached.rsp_mxcsr).to_vec()
        },
        implicit_unit_defs: if restore {
            cached.slice(cached.mxcsr).to_vec()
        } else {
            Vec::new()
        },
        implicit_unit_clobbers: Vec::new(),
        memory: if restore {
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer: cached.rsp_view,
                byte_count: 4,
            }
        } else {
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer: cached.rsp_view,
                byte_count: 4,
            }
        },
        stack: MachineEncodedStackEffect::UnchangedV1,
        trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        control: MachineEncodedControlEffect::FallThroughV1,
    }
}

pub fn declaration(
    semantic: MachineSemanticKind,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    let restore = semantic == MachineSemanticKind::RestoreFloatingControl;
    MachineEffectDeclaration::single(
        semantic,
        constraint,
        if restore {
            MachineMemoryEffect::ReadFrameStorageV1
        } else {
            MachineMemoryEffect::WriteFrameStorageV1
        },
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::ExternalEffect,
        semantic.into(),
        // 4 bytes with `disp8` or zero offset, up to 8 bytes with SIB + `disp32`.
        crate::encoder_resolved(4, Some(8)),
        effects(restore),
    )
}
