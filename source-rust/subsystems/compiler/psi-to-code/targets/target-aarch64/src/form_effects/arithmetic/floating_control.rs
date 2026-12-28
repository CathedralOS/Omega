// Declares frame-storage memory effects, FPCR unit usage, and barriers for
// AArch64 save/restore floating-point control (`FPCR`) forms.

use register_model::RegisterConstraintKey;
use selected_instructions::{
    MachineEffectDeclaration, MachineEncodedEffects, MachineSemanticKind, MachineSizeKnowledge,
};

pub fn clobbers(_restore: bool) -> Vec<register_model::RegisterUnitId> {
    let units = crate::form_effects::cached_units();
    units.slice(units.floating_control_clobbers).to_vec()
}

pub fn effects(restore: bool) -> MachineEncodedEffects {
    let units = crate::form_effects::cached_units();
    MachineEncodedEffects::floating_control_v1(
        restore,
        units.sp_view,
        8,
        units.slice(units.sp_fpcr_units).to_vec(),
        if restore {
            units.slice(units.fpcr_units).to_vec()
        } else {
            Vec::new()
        },
        units.slice(units.floating_control_clobbers).to_vec(),
    )
}

pub fn declaration(
    semantic: MachineSemanticKind,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    // Both save and restore act as an `ExternalEffect` barrier so floating-point
    // operations cannot migrate across a rounding-mode or FPCR change.
    let restore = semantic == MachineSemanticKind::RestoreFloatingControl;
    MachineEffectDeclaration::floating_control(
        semantic,
        constraint,
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 8,
            maximum_bytes: Some(crate::form_effects::MAX_FPCR_SEQUENCE_BYTES),
        },
        effects(restore),
    )
}
