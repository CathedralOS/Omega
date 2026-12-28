// Declares machine effects and exact leaf byte widths for the x86-64 hosted
// single-byte stdout write sequence.

use register_model::RegisterConstraintKey;
use selected_instructions::{
    MachineEffectDeclaration, MachineEncodedEffects, MachineSizeKnowledge,
};
use target::NativeTarget;

// Darwin reports syscall failure via CF (42 bytes including the carry check),
// whereas Linux returns negative errno in `rax` (40 bytes).
pub fn leaf_bytes(target: NativeTarget) -> u16 {
    if crate::hosted_kernel::hosted_kernel(target)
        .is_some_and(|kernel| kernel.carry_reports_failure)
    {
        42
    } else {
        40
    }
}

pub fn effects() -> MachineEncodedEffects {
    let cached = super::cached_units();
    MachineEncodedEffects::hosted_write_byte_v1(
        cached.rsp_view,
        cached.slice(cached.rsp_rip).to_vec(),
        cached.slice(cached.hosted_io_clobbers).to_vec(),
    )
}

pub fn declaration(
    target: NativeTarget,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    MachineEffectDeclaration::hosted_write_byte(
        constraint,
        MachineSizeKnowledge::ExactBytes(leaf_bytes(target)),
        effects(),
    )
}
