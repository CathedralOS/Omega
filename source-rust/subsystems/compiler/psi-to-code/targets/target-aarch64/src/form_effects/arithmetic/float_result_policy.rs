// Declares register clobbers, trap behavior, and machine effects for AArch64
// trapping and saturating float-result policy forms.

use register_model::RegisterConstraintKey;
use register_model::RegisterUnitId;
use selected_instructions::FloatResultPolicyForm;
use selected_instructions::FloatResultPolicyKind;
use selected_instructions::MachineAlternativeFamily;
use selected_instructions::MachineBarrier;
use selected_instructions::MachineEffectDeclaration;
use selected_instructions::MachineEncodedEffects;
use selected_instructions::MachineMemoryEffect;
use selected_instructions::MachineSemanticKind;
use selected_instructions::MachineTrapBehavior;

pub fn clobbers(form: FloatResultPolicyForm) -> Vec<RegisterUnitId> {
    let units = crate::form_effects::cached_units();
    if form.can_trap() {
        units.slice(units.float_policy_trapping_clobbers).to_vec()
    } else {
        units.slice(units.float_policy_saturating_clobbers).to_vec()
    }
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
    // Trapping policies act as an `ExternalEffect` barrier so traps cannot
    // reorder across observable side effects; saturating policies never trap.
    let trapping = form.policy == FloatResultPolicyKind::Trapping;
    MachineEffectDeclaration::single(
        MachineSemanticKind::FloatResultPolicy(form),
        constraint,
        MachineMemoryEffect::NoneV1,
        if trapping {
            MachineTrapBehavior::TrappingIntegerV1
        } else {
            MachineTrapBehavior::NeverV1
        },
        if trapping {
            MachineBarrier::ExternalEffect
        } else {
            MachineBarrier::None
        },
        MachineAlternativeFamily::FloatResultPolicy(form),
        crate::float_sizes::float_result_policy_size(form),
        effects(form),
    )
}
