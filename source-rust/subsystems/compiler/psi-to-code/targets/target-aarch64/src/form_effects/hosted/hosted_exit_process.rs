// Effect and size declarations for the hosted 32-bit process-exit sequence on Linux and macOS ARM64.

use register_model::RegisterConstraintKey;
use selected_instructions::{
    MachineEffectDeclaration, MachineEncodedEffects, MachineSizeKnowledge,
};
use target::NativeTarget;

pub fn effects(
    target: NativeTarget,
) -> Result<MachineEncodedEffects, crate::form_effects::MissingRegister> {
    let units = crate::form_effects::cached_units();
    // Linux passes the syscall number in x8 while macOS uses x16; the 16-byte
    // sequence ends with a trailing BRK so control traps if exit ever returns.
    let clobbers = units
        .slice(if target == NativeTarget::macos_arm64() {
            units.hosted_exit_macos_clobbers
        } else {
            units.hosted_exit_linux_clobbers
        })
        .to_vec();
    Ok(MachineEncodedEffects::hosted_exit_process_v1(
        units.slice(units.pc_units).to_vec(),
        clobbers,
    ))
}

pub fn declaration(
    target: NativeTarget,
    constraint: RegisterConstraintKey,
) -> Result<MachineEffectDeclaration, crate::form_effects::MissingRegister> {
    Ok(MachineEffectDeclaration::hosted_exit_process(
        constraint,
        MachineSizeKnowledge::ExactBytes(16),
        effects(target)?,
    ))
}
