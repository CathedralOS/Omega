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

pub fn size(target: NativeTarget) -> MachineSizeKnowledge {
    let address = crate::form_effects::MAX_ADDRESS_BYTES;
    if target == NativeTarget::macos_arm64() {
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 64,
            maximum_bytes: Some(56 + 2 * address),
        }
    } else {
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 56,
            maximum_bytes: Some(52 + address),
        }
    }
}

pub fn effects(target: NativeTarget) -> MachineEncodedEffects {
    let units = crate::form_effects::cached_units();
    let clobbers = if target == NativeTarget::macos_arm64() {
        units.hosted_read_macos_clobbers.to_vec()
    } else {
        units.hosted_read_linux_clobbers.to_vec()
    };
    MachineEncodedEffects {
        external_operand_reads: Vec::new(),
        external_operand_writes: Vec::new(),
        implicit_unit_uses: units.sp_pc_units.to_vec(),
        implicit_unit_defs: Vec::new(),
        implicit_unit_clobbers: clobbers,
        memory: MachineEncodedMemoryEffect::HostedReadByteV1 {
            stack_pointer: units.sp_view,
        },
        stack: MachineEncodedStackEffect::UnchangedV1,
        trap: MachineEncodedTrapBehavior::HostedReadFailureV1,
        control: MachineEncodedControlEffect::HostedReadReturnOrTrapV1,
    }
}

pub fn declaration(
    target: NativeTarget,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    MachineEffectDeclaration::single(
        MachineSemanticKind::HostedReadByte,
        constraint,
        MachineMemoryEffect::HostedReadByteV1,
        MachineTrapBehavior::HostedReadFailureV1,
        MachineBarrier::ExternalEffect,
        MachineAlternativeFamily::HostedReadByte,
        size(target),
        effects(target),
    )
}
