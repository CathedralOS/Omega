// Declares machine effects, scratch clobbers, and sizes for x86-64 trapping and
// saturating float-result-policy forms.

use register_model::{RegisterConstraintKey, RegisterUnitId};
use selected_instructions::{
    FloatResultPolicyForm, MachineEffectDeclaration, MachineEncodedEffects, MachineSizeKnowledge,
};

// Trapping checks need only `xmm3` plus condition flags; saturating clamps need
// an additional `xmm4` scratch register to hold the clamp bound.
pub fn clobbers(form: FloatResultPolicyForm) -> Vec<RegisterUnitId> {
    let cached = super::cached_units();
    cached
        .slice(if form.can_trap() {
            cached.xmm3_cond_flags
        } else {
            cached.xmm3_xmm4_cond_flags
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

pub fn size(form: FloatResultPolicyForm) -> MachineSizeKnowledge {
    crate::float_sizes::float_result_policy_size(form)
}

pub fn declaration(
    form: FloatResultPolicyForm,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    MachineEffectDeclaration::float_result_policy(form, constraint, size(form), effects(form))
}
