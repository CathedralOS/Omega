use super::{x86_64_microsoft_mixed_unit_call_keys, x86_64_system_v_mixed_unit_call_keys};
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    ValidatedPhysicalRegisterModel,
};
pub fn x86_64_system_v_mixed_aggregate_call_keys() -> Vec<RegisterConstraintKey> {
    keys(1100..1212)
}

pub fn x86_64_microsoft_mixed_aggregate_call_keys() -> Vec<RegisterConstraintKey> {
    keys(1220..1246)
}

fn keys(variants: std::ops::Range<u32>) -> Vec<RegisterConstraintKey> {
    variants.map(RegisterConstraintKey::call).collect()
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    for (input_keys, output_keys, fragment_count) in [
        (
            x86_64_system_v_mixed_unit_call_keys(),
            x86_64_system_v_mixed_aggregate_call_keys(),
            2,
        ),
        (
            x86_64_microsoft_mixed_unit_call_keys(),
            x86_64_microsoft_mixed_aggregate_call_keys(),
            1,
        ),
    ] {
        let mut output_keys = output_keys.into_iter();
        for fragments in 1..=fragment_count {
            for input_key in &input_keys {
                let Some(mut row) = constraints
                    .iter()
                    .find(|row| row.key == *input_key)
                    .cloned()
                else {
                    return;
                };
                let Some(key) = output_keys.next() else {
                    return;
                };
                row.key = key;
                for name in ["rax", "rdx"].into_iter().take(fragments) {
                    let Some(view) = model.model().view_named(name) else {
                        return;
                    };
                    row.operands
                        .push(register_model::RegisterOperandConstraint::fixed(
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
}

#[cfg(test)]
mod tests;
