use super::{
    aarch64_aapcs64_register_unit_call_keys, aarch64_darwin_register_unit_call_keys,
    aarch64_register_unit_call_keys,
};
use register_model::call_constraint_keys;
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterOperandConstraint, ValidatedPhysicalRegisterModel, find_register_constraint,
};
pub fn aarch64_aapcs64_mixed_unit_call_keys() -> Vec<RegisterConstraintKey> {
    call_constraint_keys(800..872)
}

pub fn aarch64_darwin_mixed_unit_call_keys() -> Vec<RegisterConstraintKey> {
    call_constraint_keys(872..944)
}

pub fn aarch64_mixed_unit_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    if darwin {
        aarch64_darwin_mixed_unit_call_keys()
    } else {
        aarch64_aapcs64_mixed_unit_call_keys()
    }
}

pub fn aarch64_mixed_aggregate_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 1300 } else { 1100 };
    call_constraint_keys(first..first + 144)
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    for darwin in [false, true] {
        let base_key = aarch64_register_unit_call_keys(darwin)[0];
        let keys = aarch64_mixed_unit_call_keys(darwin);
        let Some(base) = find_register_constraint(constraints, base_key).cloned() else {
            continue;
        };
        let mut keys = keys.into_iter();
        for general_count in 0..=8 {
            for float_count in 1..=8 {
                let mut row = base.clone();
                let Some(key) = keys.next() else { return };
                row.key = key;
                let Some(operands) = (0..general_count)
                    .map(|position| format!("x{position}"))
                    .chain((0..float_count).map(|position| format!("d{position}")))
                    .enumerate()
                    .map(|(operand, name)| {
                        let view = model.model().view_named(&name)?;
                        Some(RegisterOperandConstraint::fixed(
                            operand as u16,
                            RegisterOperandAccess::Use,
                            view,
                        ))
                    })
                    .collect::<Option<Vec<_>>>()
                else {
                    return;
                };
                row.operands = operands;
                constraints.push(row);
            }
        }
    }
    for darwin in [false, true] {
        let unit_keys = aarch64_mixed_unit_call_keys(darwin);
        for (ordinal, key) in aarch64_mixed_aggregate_call_keys(darwin)
            .into_iter()
            .enumerate()
        {
            let Some(mut row) = constraints
                .iter()
                .find(|row| row.key == unit_keys[ordinal % 72])
                .cloned()
            else {
                return;
            };
            row.key = key;
            let result_count = ordinal / 72 + 1;
            for name in ["x0", "x1"].into_iter().take(result_count) {
                let Some(view) = model.model().view_named(name) else {
                    return;
                };
                row.operands.push(RegisterOperandConstraint::fixed(
                    row.operands.len() as u16,
                    RegisterOperandAccess::Def,
                    view,
                ));
                row.clobbers.retain(|unit| !view.write_units.contains(unit));
            }
            constraints.push(row);
        }
    }
}

pub(super) fn append_normalized_foreign_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    _model: &ValidatedPhysicalRegisterModel,
) {
    for (base_key, keys) in [
        (
            aarch64_aapcs64_register_unit_call_keys()[0],
            super::aarch64_aapcs64_normalized_foreign_call_keys(),
        ),
        (
            aarch64_darwin_register_unit_call_keys()[0],
            super::aarch64_darwin_normalized_foreign_call_keys(),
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

#[cfg(test)]
mod tests;
