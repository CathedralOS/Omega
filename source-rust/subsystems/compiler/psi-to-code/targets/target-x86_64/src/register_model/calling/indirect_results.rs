// Derives indirect-aggregate-return call constraints (`2200..` System V, `2300..` Microsoft) by rotating the hidden sret pointer operand to the end.

use super::{
    call_keys::{private_unit_keys, system_v_abi_unit_keys},
    x86_64_microsoft_mixed_unit_call_keys, x86_64_microsoft_register_unit_call_keys,
    x86_64_system_v_mixed_unit_call_keys,
};
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, ValidatedPhysicalRegisterModel,
};
pub fn x86_64_indirect_aggregate_call_keys(microsoft: bool) -> Vec<RegisterConstraintKey> {
    let first = if microsoft { 2300 } else { 2200 };
    let count = if microsoft { 15 } else { 57 };
    (first..first + count)
        .map(RegisterConstraintKey::call)
        .collect()
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    for microsoft in [false, true] {
        let Some(pointer) = model
            .model()
            .view_named(if microsoft { "rcx" } else { "rdi" })
        else {
            return;
        };
        let inputs = if microsoft {
            x86_64_microsoft_register_unit_call_keys()
        } else {
            system_v_abi_unit_keys()
        };
        let mixed = if microsoft {
            x86_64_microsoft_mixed_unit_call_keys()
        } else {
            x86_64_system_v_mixed_unit_call_keys()
        };
        let mut keys = x86_64_indirect_aggregate_call_keys(microsoft).into_iter();
        let mut cursor = 0;
        // Keep the existing hidden-result keys stable.
        let extended = (!microsoft).then(private_unit_keys).into_iter().flatten();
        for input in inputs.into_iter().chain(mixed).chain(extended) {
            let Some(pos) = constraints[cursor..]
                .iter()
                .position(|row| row.key == input)
                .map(|offset| cursor + offset)
                .or_else(|| {
                    constraints[..cursor]
                        .iter()
                        .position(|row| row.key == input)
                })
            else {
                return;
            };
            cursor = pos + 1;
            let Some(position) = constraints[pos]
                .operands
                .iter()
                .position(|operand| operand.fixed_view == Some(pointer.id))
            else {
                continue;
            };
            let Some(key) = keys.next() else {
                return;
            };
            let mut row = constraints[pos].clone();
            row.key = key;
            // Move the hidden return-pointer operand (`rdi` or `rcx`) after the explicit
            // arguments so operand indices match the lowered call's trailing sret slot.
            let hidden = row.operands.remove(position);
            row.operands.push(hidden);
            for (ordinal, operand) in row.operands.iter_mut().enumerate() {
                operand.operand = ordinal as u16;
            }
            constraints.push(row);
        }
    }
}
