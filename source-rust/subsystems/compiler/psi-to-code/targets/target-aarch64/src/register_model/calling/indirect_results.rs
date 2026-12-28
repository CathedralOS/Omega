// Generates AArch64 indirect-aggregate call constraints by appending the fixed `x8` return-buffer pointer operand to each unit-call input shape.

use super::{aarch64_mixed_unit_call_keys, aarch64_register_unit_call_keys};
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterOperandConstraint, ValidatedPhysicalRegisterModel, find_constraint_index_cursor,
};
// 81 keys per ABI cover the 9 general-only shapes (0..=8 x-regs) plus 72 mixed-bank shapes.
pub fn aarch64_indirect_aggregate_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 2300 } else { 2200 };
    (first..first + 81)
        .map(RegisterConstraintKey::call)
        .collect()
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    // Both AAPCS64 and Darwin pass the indirect result buffer address in x8.
    let Some(pointer) = model.model().view_named("x8") else {
        return;
    };
    constraints.reserve(162);
    for darwin in [false, true] {
        let register_input_keys = aarch64_register_unit_call_keys(darwin);
        let mixed_input_keys = aarch64_mixed_unit_call_keys(darwin);
        let mut cursor = 0usize;
        for (input_key, key) in register_input_keys
            .into_iter()
            .chain(mixed_input_keys)
            .zip(aarch64_indirect_aggregate_call_keys(darwin))
        {
            let Some(constraint_index) =
                find_constraint_index_cursor(constraints, &mut cursor, input_key)
            else {
                return;
            };
            let mut row = constraints[constraint_index].clone();
            row.key = key;
            row.operands.push(RegisterOperandConstraint::fixed(
                row.operands.len() as u16,
                RegisterOperandAccess::Use,
                pointer,
            ));
            constraints.push(row);
        }
    }
}
