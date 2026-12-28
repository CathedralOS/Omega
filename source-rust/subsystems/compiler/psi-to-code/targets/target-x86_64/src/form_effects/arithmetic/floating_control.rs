// Declares machine effects for saving (`stmxcsr`) and restoring (`ldmxcsr`)
// x86-64 `MXCSR` floating-point control state in a 4-byte stack frame slot.

use register_model::RegisterConstraintKey;
use selected_instructions::{MachineEffectDeclaration, MachineEncodedEffects, MachineSemanticKind};

pub fn effects(restore: bool) -> MachineEncodedEffects {
    let cached = super::cached_units();
    MachineEncodedEffects::floating_control_v1(
        restore,
        cached.rsp_view,
        4,
        cached
            .slice(if restore {
                cached.rsp
            } else {
                cached.rsp_mxcsr
            })
            .to_vec(),
        if restore {
            cached.slice(cached.mxcsr).to_vec()
        } else {
            Vec::new()
        },
        Vec::new(),
    )
}

pub fn declaration(
    semantic: MachineSemanticKind,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    let restore = semantic == MachineSemanticKind::RestoreFloatingControl;
    // 4 bytes with `disp8` or zero offset, up to 8 bytes with SIB + `disp32`.
    MachineEffectDeclaration::floating_control(
        semantic,
        constraint,
        crate::encoder_resolved(4, Some(8)),
        effects(restore),
    )
}
