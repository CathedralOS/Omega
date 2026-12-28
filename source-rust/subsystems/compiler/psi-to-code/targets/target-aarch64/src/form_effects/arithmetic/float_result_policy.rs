// Declares register clobbers, trap behavior, and machine effects for AArch64
// trapping and saturating float-result policy forms.

use register_model::{RegisterConstraintKey, RegisterUnitId};
use selected_instructions::{
    FloatResultPolicyForm, MachineEffectDeclaration, MachineEncodedEffects,
};

pub fn clobbers(form: FloatResultPolicyForm) -> Vec<RegisterUnitId> {
    let units = crate::form_effects::cached_units();
    units
        .slice(if form.can_trap() {
            units.float_policy_trapping_clobbers
        } else {
            units.float_policy_saturating_clobbers
        })
        .to_vec()
}

pub fn effects(form: FloatResultPolicyForm) -> MachineEncodedEffects {
    MachineEncodedEffects::float_result_policy_v1(
        form.operand_count() as u16,
        clobbers(form),
        form.can_trap(),
    )
}

pub fn declaration(
    form: FloatResultPolicyForm,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    MachineEffectDeclaration::float_result_policy(
        form,
        constraint,
        crate::float_sizes::float_result_policy_size(form),
        effects(form),
    )
}
