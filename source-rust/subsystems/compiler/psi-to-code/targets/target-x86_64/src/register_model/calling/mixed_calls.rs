// Generates mixed GPR+XMM unit-call constraint rows (`800..856` System V, `900..926` Microsoft) and normalized foreign-call base templates.

use super::{x86_64_microsoft_register_unit_call_keys, x86_64_system_v_register_unit_call_keys};
use register_model::call_constraint_keys;
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    ValidatedPhysicalRegisterModel, find_register_constraint,
};
pub fn x86_64_system_v_mixed_unit_call_keys() -> Vec<RegisterConstraintKey> {
    call_constraint_keys(800..856)
}

pub fn x86_64_microsoft_mixed_unit_call_keys() -> Vec<RegisterConstraintKey> {
    call_constraint_keys(900..926)
}

fn append_row(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    base: &RegisterInstructionConstraint,
    key: RegisterConstraintKey,
    views: &[&register_model::RegisterView],
) {
    let mut row = base.clone();
    row.key = key;
    row.operands = views
        .iter()
        .enumerate()
        .map(|(operand, view)| {
            register_model::RegisterOperandConstraint::fixed(
                operand as u16,
                RegisterOperandAccess::Use,
                view,
            )
        })
        .collect();
    constraints.push(row);
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    let physical = model.model();
    let Some(system_v) = constraints
        .iter()
        .find(|row| row.key == x86_64_system_v_register_unit_call_keys()[0])
        .cloned()
    else {
        return;
    };
    let mut sysv_gpr = Vec::with_capacity(6);
    for name in ["rdi", "rsi", "rdx", "rcx", "r8", "r9"] {
        let Some(view) = physical.view_named(name) else {
            return;
        };
        sysv_gpr.push(view);
    }
    let mut xmm_views = Vec::with_capacity(8);
    for name in [
        "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
    ] {
        let Some(view) = physical.view_named(name) else {
            return;
        };
        xmm_views.push(view);
    }
    // System V allocates GPRs (`rdi..r9`, 0..=6) and XMMs (`xmm0..xmm7`, 1..=8) from
    // independent banks, yielding `7 * 8 = 56` mixed unit-call rows (`800..856`).
    let mut selected_views = Vec::with_capacity(14);
    let mut keys = x86_64_system_v_mixed_unit_call_keys().into_iter();
    for general_count in 0..=6 {
        for float_count in 1..=8 {
            let Some(key) = keys.next() else { return };
            selected_views.clear();
            selected_views.extend_from_slice(&sysv_gpr[..general_count]);
            selected_views.extend_from_slice(&xmm_views[..float_count]);
            append_row(constraints, &system_v, key, &selected_views);
        }
    }
    let Some(microsoft) = constraints
        .iter()
        .find(|row| row.key == x86_64_microsoft_register_unit_call_keys()[0])
        .cloned()
    else {
        return;
    };
    // Microsoft x64 shares 4 positional slots between `rcx/rdx/r8/r9` and `xmm0..xmm3`,
    // so each arity 1..=4 enumerates non-zero `float_mask` bitmasks (`1 + 3 + 7 + 15 = 26` rows).
    let ms_gpr = [sysv_gpr[3], sysv_gpr[2], sysv_gpr[4], sysv_gpr[5]];
    let mut keys = x86_64_microsoft_mixed_unit_call_keys().into_iter();
    for arity in 1..=4 {
        for float_mask in 1..(1_u16 << arity) {
            let Some(key) = keys.next() else { return };
            selected_views.clear();
            for (position, &view) in ms_gpr.iter().take(arity).enumerate() {
                if float_mask & (1 << position) == 0 {
                    selected_views.push(view);
                }
            }
            for (position, &view) in xmm_views.iter().take(arity).enumerate() {
                if float_mask & (1 << position) != 0 {
                    selected_views.push(view);
                }
            }
            append_row(constraints, &microsoft, key, &selected_views);
        }
    }
}

pub(super) fn append_normalized_foreign_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    _model: &ValidatedPhysicalRegisterModel,
) {
    for (base_key, keys) in [
        (
            x86_64_system_v_register_unit_call_keys()[0],
            super::x86_64_system_v_normalized_foreign_call_keys(),
        ),
        (
            x86_64_microsoft_register_unit_call_keys()[0],
            super::x86_64_microsoft_normalized_foreign_call_keys(),
        ),
    ] {
        let Some(mut row) = find_register_constraint(constraints, base_key).cloned() else {
            return;
        };
        let [key] = keys.as_slice() else {
            return;
        };
        row.key = *key;
        constraints.push(row);
    }
}
