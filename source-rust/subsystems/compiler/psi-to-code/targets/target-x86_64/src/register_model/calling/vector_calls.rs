// System V AMD64 128-bit vector-aggregate call and return constraint rows derived from the scalar call roster.

use super::{
    X86_64_SYSTEM_V_RETURN, x86_64_system_v_mixed_unit_call_keys,
    x86_64_system_v_register_unit_call_keys,
};
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterOperandConstraint, ValidatedPhysicalRegisterModel, call_constraint_keys,
    find_register_constraint,
};

pub fn x86_64_system_v_vector128_aggregate_call_keys() -> Vec<RegisterConstraintKey> {
    // 7 (register_unit) + 56 (mixed_unit) = 63
    call_constraint_keys(4000..4063)
}

pub fn x86_64_system_v_vector128_return_key() -> RegisterConstraintKey {
    RegisterConstraintKey::ret(4000)
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    let Some(xmm0) = model.model().view_named("xmm0") else {
        return;
    };
    let inputs = x86_64_system_v_register_unit_call_keys()
        .into_iter()
        .chain(x86_64_system_v_mixed_unit_call_keys());
    let mut keys = x86_64_system_v_vector128_aggregate_call_keys().into_iter();
    let mut cursor = 0;
    for input_key in inputs {
        let Some(pos) = constraints[cursor..]
            .iter()
            .position(|row| row.key == input_key)
            .map(|offset| cursor + offset)
            .or_else(|| {
                constraints[..cursor]
                    .iter()
                    .position(|row| row.key == input_key)
            })
        else {
            return;
        };
        cursor = pos + 1;
        let Some(key) = keys.next() else {
            return;
        };
        let mut row = constraints[pos].clone();
        row.key = key;
        row.operands.push(RegisterOperandConstraint::fixed(
            row.operands.len() as u16,
            RegisterOperandAccess::Def,
            xmm0,
        ));
        // Once `xmm0` is an explicit `Def` return value, we must drop its
        // write units from `clobbers` so catalog validation does not reject
        // the row for `DefClobberOverlap`.
        row.clobbers.retain(|unit| !xmm0.write_units.contains(unit));
        constraints.push(row);
    }

    let Some(mut ret_row) = find_register_constraint(constraints, X86_64_SYSTEM_V_RETURN).cloned()
    else {
        return;
    };
    ret_row.key = x86_64_system_v_vector128_return_key();
    ret_row.operands = vec![RegisterOperandConstraint::fixed(
        0,
        RegisterOperandAccess::Use,
        xmm0,
    )];
    constraints.push(ret_row);
}
