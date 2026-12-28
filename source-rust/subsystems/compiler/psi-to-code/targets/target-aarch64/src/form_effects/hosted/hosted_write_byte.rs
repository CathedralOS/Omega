// Effect and size declarations for the hosted single-byte stdout write sequence on Linux and macOS ARM64.

use crate::form_effects::non_aliasing_address_word_count;
use register_model::RegisterConstraintKey;
use selected_instructions::{
    MachineEffectDeclaration, MachineEncodedEffects, MachineSizeKnowledge,
};
use target::NativeTarget;

pub fn effects(target: NativeTarget) -> MachineEncodedEffects {
    let units = crate::form_effects::cached_units();
    let clobbers = units
        .slice(if target == NativeTarget::macos_arm64() {
            units.hosted_write_macos_clobbers
        } else {
            units.hosted_write_linux_clobbers
        })
        .to_vec();
    MachineEncodedEffects::hosted_write_byte_v1(
        units.sp_view,
        units.slice(units.sp_pc_units).to_vec(),
        clobbers,
    )
}

pub fn declaration(
    target: NativeTarget,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    // macOS needs one extra word (40 vs. 36 bytes) to test the carry
    // flag for BSD syscall errors; stack displacements past 4095 bytes
    // prepend canonical address formation for x1 = sp + disp (up to 3 words).
    let short = if target == NativeTarget::macos_arm64() {
        40
    } else {
        36
    };
    let max_address_bytes = (non_aliasing_address_word_count(u32::MAX as u64) * 4) as u16;
    MachineEffectDeclaration::hosted_write_byte(
        constraint,
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: short,
            maximum_bytes: Some(short + max_address_bytes),
        },
        effects(target),
    )
}
