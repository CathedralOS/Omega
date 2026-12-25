// Effect and size declarations for AArch64 system-register read/write and CPU feature-probe forms.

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

pub fn effects(read: bool) -> MachineEncodedEffects {
    let units = crate::form_effects::cached_units();
    let clobbers = if read {
        units.slice(units.reg_access_read_clobbers).to_vec()
    } else {
        units.slice(units.reg_access_write_clobbers).to_vec()
    };
    MachineEncodedEffects {
        implicit_state: if read {
            selected_instructions::ImplicitMachineState::ControlRead
        } else {
            selected_instructions::ImplicitMachineState::ControlWrite
        },
        implicit_unit_clobbers: clobbers,
        trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ..MachineEncodedEffects::fallthrough_v1(
            if read { vec![] } else { vec![0] },
            if read { vec![0] } else { vec![] },
        )
    }
}

pub fn declaration(read: bool, constraint: RegisterConstraintKey) -> MachineEffectDeclaration {
    MachineEffectDeclaration::single(
        if read {
            MachineSemanticKind::SystemRegisterRead
        } else {
            MachineSemanticKind::SystemRegisterWrite
        },
        constraint,
        MachineMemoryEffect::NoneV1,
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::ExternalEffect,
        if read {
            MachineAlternativeFamily::SystemRegisterRead
        } else {
            MachineAlternativeFamily::SystemRegisterWrite
        },
        MachineSizeKnowledge::ExactBytes(4),
        effects(read),
    )
}

pub fn probe_effects() -> MachineEncodedEffects {
    use selected_instructions::{MachineEncodedMemoryEffect, MachineEncodedStackEffect};
    let stack_pointer = crate::form_effects::cached_units().sp_view;
    let byte_count = MachineEncodedStackEffect::AARCH64_CPU_PROBE_BYTES;
    MachineEncodedEffects {
        implicit_state: selected_instructions::ImplicitMachineState::None,
        implicit_unit_uses: crate::aarch64_physical_register_model_ref()
            .view_named("sp")
            .expect("canonical stack pointer")
            .units
            .clone(),
        memory: MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
            stack_pointer,
            byte_count,
        },
        stack: MachineEncodedStackEffect::TemporaryBytesV1 {
            stack_pointer,
            byte_count,
        },
        trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ..MachineEncodedEffects::fallthrough_v1(Vec::new(), vec![0])
    }
}

// @Volatile: must match the exact byte length emitted by `isa-aarch64` for `CpuFeatureProbe`.
pub const PROBE_BYTES: u16 = 352;

pub fn cpu_probe(constraint: RegisterConstraintKey) -> MachineEffectDeclaration {
    MachineEffectDeclaration::single(
        MachineSemanticKind::CpuFeatureProbe,
        constraint,
        MachineMemoryEffect::TemporaryStackStorageV1,
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::ExternalEffect,
        MachineAlternativeFamily::CpuFeatureProbe,
        MachineSizeKnowledge::ExactBytes(PROBE_BYTES),
        probe_effects(),
    )
}
