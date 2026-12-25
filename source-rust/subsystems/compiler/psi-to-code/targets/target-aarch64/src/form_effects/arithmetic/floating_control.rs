// Declares frame-storage memory effects, FPCR unit usage, and barriers for
// AArch64 save/restore floating-point control (`FPCR`) forms.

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
use selected_instructions::MachineSizeKnowledge;
use selected_instructions::MachineTrapBehavior;

pub fn clobbers(_restore: bool) -> Vec<register_model::RegisterUnitId> {
    let units = crate::form_effects::cached_units();
    units.slice(units.floating_control_clobbers).to_vec()
}

pub fn effects(restore: bool) -> MachineEncodedEffects {
    let units = crate::form_effects::cached_units();
    MachineEncodedEffects {
        external_operand_reads: Vec::new(),
        external_operand_writes: Vec::new(),
        implicit_state: selected_instructions::ImplicitMachineState::None,
        implicit_unit_uses: units.slice(units.sp_fpcr_units).to_vec(),
        implicit_unit_defs: if restore {
            units.slice(units.fpcr_units).to_vec()
        } else {
            Vec::new()
        },
        implicit_unit_clobbers: units.slice(units.floating_control_clobbers).to_vec(),
        memory: if restore {
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer: units.sp_view,
                byte_count: 8,
            }
        } else {
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer: units.sp_view,
                byte_count: 8,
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
    // Both save and restore act as an `ExternalEffect` barrier so floating-point
    // operations cannot migrate across a rounding-mode or FPCR change.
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
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 8,
            maximum_bytes: Some(crate::form_effects::MAX_FPCR_SEQUENCE_BYTES),
        },
        effects(restore),
    )
}
