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

fn find_key_indices(
    constraints: &[RegisterInstructionConstraint],
    keys: &[RegisterConstraintKey],
) -> Option<Vec<usize>> {
    let mut indices = Vec::with_capacity(keys.len());
    let mut hint = 0usize;
    for &key in keys {
        if let Some(pos) = constraints[hint..].iter().position(|row| row.key == key) {
            let idx = hint + pos;
            indices.push(idx);
            hint = idx + 1;
        } else {
            let idx = constraints[..hint].iter().position(|row| row.key == key)?;
            indices.push(idx);
            hint = idx + 1;
        }
    }
    Some(indices)
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    const X_NAMES: [&str; 8] = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"];
    const Q_NAMES: [&str; 8] = ["q0", "q1", "q2", "q3", "q4", "q5", "q6", "q7"];
    let physical = model.model();
    let mut x_views = Vec::with_capacity(8);
    for name in X_NAMES {
        let Some(view) = physical.view_named(name) else {
            return;
        };
        x_views.push(view);
    }
    let mut q_views = Vec::with_capacity(8);
    for name in Q_NAMES {
        let Some(view) = physical.view_named(name) else {
            return;
        };
        q_views.push(view);
    }
    let Some(x8) = physical.view_named("x8") else {
        return;
    };
    let Some(d0) = physical.view_named("d0") else {
        return;
    };
    let x0 = x_views[0];
    let x1 = x_views[1];
    let q0 = q_views[0];

    constraints.reserve(2 * (72 + 144 + 369 + 1));

    for darwin in [false, true] {
        // 1. Unit calls: (0..=8 x regs) x (1..=8 q regs)
        let reg_unit_keys = aarch64_register_unit_call_keys(darwin);
        let mixed_unit_keys = aarch64_mixed_unit_call_keys(darwin);
        let Some(reg_unit_indices) = find_key_indices(constraints, &reg_unit_keys) else {
            return;
        };
        let Some(mixed_unit_indices) = find_key_indices(constraints, &mixed_unit_keys) else {
            return;
        };
        let base = constraints[reg_unit_indices[0]].clone();
        let unit_start = constraints.len();
        let unit_keys = aarch64_vector128_unit_call_keys(darwin);
        let mut unit_iter = unit_keys.iter().copied();
        for general_count in 0..=8 {
            for vector_count in 1..=8 {
                let mut row = base.clone();
                let Some(key) = unit_iter.next() else {
                    return;
                };
                row.key = key;
                let mut operands = Vec::with_capacity(general_count + vector_count);
                for (position, &view) in x_views.iter().take(general_count).enumerate() {
                    operands.push(RegisterOperandConstraint::fixed(
                        position as u16,
                        RegisterOperandAccess::Use,
                        view,
                    ));
                }
                for (position, &view) in q_views.iter().take(vector_count).enumerate() {
                    operands.push(RegisterOperandConstraint::fixed(
                        (general_count + position) as u16,
                        RegisterOperandAccess::Use,
                        view,
                    ));
                }
                row.operands = operands;
                constraints.push(row);
            }
        }

        // 2. Scalar-returning calls with vector128 inputs: x0 (72) then d0 (72)
        let mut scalar_iter = aarch64_vector128_scalar_call_keys(darwin).into_iter();
        for result_view in [x0, d0] {
            for offset in 0..72 {
                let mut row = constraints[unit_start + offset].clone();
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
        let x0_only = [x0];
        let x0_x1 = [x0, x1];
        for result_views in [&x0_only[..], &x0_x1[..]] {
            for offset in 0..72 {
                let mut row = constraints[unit_start + offset].clone();
                let Some(key) = agg_iter.next() else {
                    return;
                };
                row.key = key;
                for &view in result_views {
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
        for idx in reg_unit_indices
            .into_iter()
            .chain(mixed_unit_indices)
            .chain(unit_start..unit_start + 72)
        {
            let mut row = constraints[idx].clone();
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
        for offset in 0..72 {
            let mut row = constraints[unit_start + offset].clone();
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
