use super::{
    AARCH64_AAPCS64_RETURN, AARCH64_DARWIN_RETURN, aarch64_mixed_unit_call_keys,
    aarch64_register_unit_call_keys,
};
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterOperandConstraint, ValidatedPhysicalRegisterModel, call_constraint_keys,
    find_register_constraint,
};

pub fn aarch64_vector128_unit_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 5000 } else { 4000 };
    call_constraint_keys(first..first + 72)
}

pub fn aarch64_vector128_scalar_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 5100 } else { 4100 };
    call_constraint_keys(first..first + 144)
}

pub fn aarch64_vector128_aggregate_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 5300 } else { 4300 };
    // 72 (x0) + 72 (x0,x1) + 153 (q0) + 72 (x8 indirect) = 369
    call_constraint_keys(first..first + 369)
}

pub fn aarch64_vector128_return_key(darwin: bool) -> RegisterConstraintKey {
    RegisterConstraintKey::ret(if darwin { 5000 } else { 4000 })
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    let Some(x0) = model.model().view_named("x0") else {
        return;
    };
    let Some(x1) = model.model().view_named("x1") else {
        return;
    };
    let Some(x8) = model.model().view_named("x8") else {
        return;
    };
    let Some(d0) = model.model().view_named("d0") else {
        return;
    };
    let Some(q0) = model.model().view_named("q0") else {
        return;
    };

    for darwin in [false, true] {
        // 1. Unit calls: (0..=8 x regs) x (1..=8 q regs)
        let base_key = aarch64_register_unit_call_keys(darwin)[0];
        let Some(base) = find_register_constraint(constraints, base_key).cloned() else {
            return;
        };
        let unit_keys = aarch64_vector128_unit_call_keys(darwin);
        let mut unit_iter = unit_keys.iter().copied();
        for general_count in 0..=8 {
            for vector_count in 1..=8 {
                let mut row = base.clone();
                let Some(key) = unit_iter.next() else {
                    return;
                };
                row.key = key;
                let Some(operands) = (0..general_count)
                    .map(|position| format!("x{position}"))
                    .chain((0..vector_count).map(|position| format!("q{position}")))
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

        // 2. Scalar-returning calls with vector128 inputs: x0 (72) then d0 (72)
        let mut scalar_iter = aarch64_vector128_scalar_call_keys(darwin).into_iter();
        for result_view in [x0, d0] {
            for &input_key in &unit_keys {
                let Some(mut row) = find_register_constraint(constraints, input_key).cloned()
                else {
                    return;
                };
                let Some(key) = scalar_iter.next() else {
                    return;
                };
                row.key = key;
                row.operands.push(RegisterOperandConstraint::fixed(
                    row.operands.len() as u16,
                    RegisterOperandAccess::Def,
                    result_view,
                ));
                row.clobbers
                    .retain(|unit| !result_view.write_units.contains(unit));
                constraints.push(row);
            }
        }

        // 3. Aggregate-returning calls:
        //    - vector128 inputs -> x0 (72)
        //    - vector128 inputs -> x0, x1 (72)
        //    - (register_unit [9] + mixed_unit [72] + vector128_unit [72]) -> q0 (153)
        //    - vector128 inputs -> indirect x8 Use (72)
        let mut agg_iter = aarch64_vector128_aggregate_call_keys(darwin).into_iter();
        for result_views in [vec![x0], vec![x0, x1]] {
            for &input_key in &unit_keys {
                let Some(mut row) = find_register_constraint(constraints, input_key).cloned()
                else {
                    return;
                };
                let Some(key) = agg_iter.next() else {
                    return;
                };
                row.key = key;
                for view in &result_views {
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
        let q0_inputs = aarch64_register_unit_call_keys(darwin)
            .into_iter()
            .chain(aarch64_mixed_unit_call_keys(darwin))
            .chain(unit_keys.iter().copied());
        for input_key in q0_inputs {
            let Some(mut row) = find_register_constraint(constraints, input_key).cloned() else {
                return;
            };
            let Some(key) = agg_iter.next() else {
                return;
            };
            row.key = key;
            row.operands.push(RegisterOperandConstraint::fixed(
                row.operands.len() as u16,
                RegisterOperandAccess::Def,
                q0,
            ));
            row.clobbers.retain(|unit| !q0.write_units.contains(unit));
            constraints.push(row);
        }
        for &input_key in &unit_keys {
            let Some(mut row) = find_register_constraint(constraints, input_key).cloned() else {
                return;
            };
            let Some(key) = agg_iter.next() else {
                return;
            };
            row.key = key;
            row.operands.push(RegisterOperandConstraint::fixed(
                row.operands.len() as u16,
                RegisterOperandAccess::Use,
                x8,
            ));
            constraints.push(row);
        }

        // 4. Vector128 return: q0 Use
        let return_base = if darwin {
            AARCH64_DARWIN_RETURN
        } else {
            AARCH64_AAPCS64_RETURN
        };
        let Some(mut ret_row) = find_register_constraint(constraints, return_base).cloned() else {
            return;
        };
        ret_row.key = aarch64_vector128_return_key(darwin);
        ret_row.operands = vec![RegisterOperandConstraint::fixed(
            0,
            RegisterOperandAccess::Use,
            q0,
        )];
        constraints.push(ret_row);
    }
}
