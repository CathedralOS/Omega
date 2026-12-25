// Effect and size declarations for the hosted single-byte stdout write sequence on Linux and macOS ARM64.

use crate::form_effects::non_aliasing_address_word_count;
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

pub fn effects(target: NativeTarget) -> MachineEncodedEffects {
    let units = crate::form_effects::cached_units();
    let clobbers = if target == NativeTarget::macos_arm64() {
        units.slice(units.hosted_write_macos_clobbers).to_vec()
    } else {
        units.slice(units.hosted_write_linux_clobbers).to_vec()
    };
    MachineEncodedEffects {
        external_operand_reads: vec![0],
        external_operand_writes: Vec::new(),
        implicit_state: selected_instructions::ImplicitMachineState::None,
        implicit_unit_uses: units.slice(units.sp_pc_units).to_vec(),
        implicit_unit_defs: Vec::new(),
        implicit_unit_clobbers: clobbers,
        memory: MachineEncodedMemoryEffect::HostedWriteByteV1 {
            stack_pointer: units.sp_view,
        },
        stack: MachineEncodedStackEffect::UnchangedV1,
        trap: MachineEncodedTrapBehavior::HostedWriteFailureV1,
        control: MachineEncodedControlEffect::HostedWriteReturnOrTrapV1,
    }
}

pub fn declaration(
    target: NativeTarget,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    MachineEffectDeclaration::single(
        MachineSemanticKind::HostedWriteByteI32,
        constraint,
        MachineMemoryEffect::HostedWriteByteV1,
        MachineTrapBehavior::HostedWriteFailureV1,
        MachineBarrier::ExternalEffect,
        MachineAlternativeFamily::HostedWriteByteI32,
        {
            // macOS needs one extra word (40 vs. 36 bytes) to test the carry
            // flag for BSD syscall errors; stack displacements past 4095 bytes
            // prepend canonical address formation for x1 = sp + disp (up to 3 words).
            let short = if target == NativeTarget::macos_arm64() {
                40
            } else {
                36
            };
            let max_address_bytes = (non_aliasing_address_word_count(u32::MAX as u64) * 4) as u16;
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: short,
                maximum_bytes: Some(short + max_address_bytes),
            }
        },
        effects(target),
    )
}
