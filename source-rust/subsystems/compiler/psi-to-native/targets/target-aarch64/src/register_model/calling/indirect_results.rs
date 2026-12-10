use super::{aarch64_mixed_unit_call_keys, aarch64_register_unit_call_keys};
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterOperandConstraint, ValidatedPhysicalRegisterModel,
};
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
    let Some(pointer) = model.model().view_named("x8") else {
        return;
    };
    constraints.reserve(162);
    for darwin in [false, true] {
        let inputs = aarch64_register_unit_call_keys(darwin);
        let mixed = aarch64_mixed_unit_call_keys(darwin);
        let mut hint = 0usize;
        for (input, key) in inputs
            .into_iter()
            .chain(mixed)
            .zip(aarch64_indirect_aggregate_call_keys(darwin))
        {
            let idx = if let Some(pos) = constraints[hint..].iter().position(|r| r.key == input) {
                hint + pos
            } else if let Some(pos) = constraints[..hint].iter().position(|r| r.key == input) {
                pos
            } else {
                return;
            };
            hint = idx + 1;
            let mut row = constraints[idx].clone();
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
