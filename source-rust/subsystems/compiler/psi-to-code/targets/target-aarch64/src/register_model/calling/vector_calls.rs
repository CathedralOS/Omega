// Defines AArch64 128-bit vector (`q0`..`q7`) call and return constraint keys
// and appends their catalog rows for AAPCS64 and Darwin/Windows ABIs.

use super::{
    AARCH64_AAPCS64_RETURN, AARCH64_DARWIN_RETURN, aarch64_mixed_unit_call_keys,
    aarch64_register_unit_call_keys,
};
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterOperandConstraint, ValidatedPhysicalRegisterModel, call_constraint_keys,
    find_register_constraint,
};

// Append the 56 private direct-call rows (7 extra GPR counts `x9`..`x15` x 8
// vector counts `q0`..`q7`) in a disjoint key block starting at 41000 so
// standard 0..=8 GPR ABI keys never renumber.
fn with_private_inputs(
    mut keys: Vec<RegisterConstraintKey>,
    darwin: bool,
    family: u16,
) -> Vec<RegisterConstraintKey> {
    let first = 41000 + u16::from(darwin) * 168 + family * 56;
    keys.extend(call_constraint_keys(first..first + 56));
    keys
}

pub fn aarch64_vector128_unit_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 5000 } else { 4000 };
    with_private_inputs(call_constraint_keys(first..first + 72), darwin, 0)
}

pub fn aarch64_vector128_scalar_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 5100 } else { 4100 };
    with_private_inputs(call_constraint_keys(first..first + 144), darwin, 1)
}

pub fn aarch64_vector128_aggregate_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 5300 } else { 4300 };
    // 72 (x0) + 72 (x0,x1) + 153 (q0) + 72 (x8 indirect) = 369
    with_private_inputs(call_constraint_keys(first..first + 369), darwin, 2)
}

pub fn aarch64_vector128_return_key(darwin: bool) -> RegisterConstraintKey {
    RegisterConstraintKey::ret(if darwin { 5000 } else { 4000 })
}

// Scan forward from the previous hit before wrapping; keys usually appear in
// catalog order, so this avoids allocating a lookup map while staying linear in
// the common case.
fn find_key_indices(
    constraints: &[RegisterInstructionConstraint],
    keys: &[RegisterConstraintKey],
) -> Option<Vec<usize>> {
    let mut indices = Vec::with_capacity(keys.len());
    let mut search_start_index = 0usize;
    for &key in keys {
        if let Some(match_offset) = constraints[search_start_index..]
            .iter()
            .position(|row| row.key == key)
        {
            let constraint_index = search_start_index + match_offset;
            indices.push(constraint_index);
            search_start_index = constraint_index + 1;
        } else {
            let constraint_index = constraints[..search_start_index]
                .iter()
                .position(|row| row.key == key)?;
            indices.push(constraint_index);
            search_start_index = constraint_index + 1;
        }
    }
    Some(indices)
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    const X_NAMES: [&str; 15] = [
        "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "x11", "x12", "x13", "x14",
        "x15",
    ];
    const Q_NAMES: [&str; 8] = ["q0", "q1", "q2", "q3", "q4", "q5", "q6", "q7"];
    let physical = model.model();
    let mut x_views = Vec::with_capacity(X_NAMES.len());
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
        for general_count in 0..=x_views.len() {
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
                // Strip the explicit return register's write units from clobbers
                // so the validator never sees a unit both defined and clobbered.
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
        for constraint_index in reg_unit_indices
            .into_iter()
            .chain(mixed_unit_indices)
            .chain(unit_start..unit_start + 72)
        {
            let mut row = constraints[constraint_index].clone();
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

        // The private families support unit and single integer results.
        // Aggregate call operations with an integer result use the same x0 def.
        for offset in 72..unit_keys.len() {
            let input = &constraints[unit_start + offset];
            let mut row = input.clone();
            row.operands.push(RegisterOperandConstraint::fixed(
                row.operands.len() as u16,
                RegisterOperandAccess::Def,
                x0,
            ));
            row.clobbers.retain(|unit| !x0.write_units.contains(unit));
            row.key = scalar_iter
                .next()
                .expect("one private scalar row per input");
            constraints.push(row.clone());
            row.key = agg_iter
                .next()
                .expect("one private aggregate row per input");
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
