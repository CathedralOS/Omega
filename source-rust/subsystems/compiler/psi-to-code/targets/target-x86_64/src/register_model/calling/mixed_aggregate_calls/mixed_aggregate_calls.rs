// Mixed-bank aggregate-return call constraints for System V AMD64 and Microsoft x64.
//
// We derive the aggregate-returning call rows (`1100..1212` for System V with
// 1 or 2 GPR result fragments in `rax`/`rdx`, `1220..1246` for Microsoft with
// 1 GPR result fragment in `rax`) by cloning each mixed-unit call row,
// appending fixed `Def` operands for the result fragments, and removing those
// result registers' write units from `clobbers`.

// Provenance: unit tests live in `mixed_aggregate_calls/tests.rs`.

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

fn find_key_indices(
    constraints: &[RegisterInstructionConstraint],
    keys: &[RegisterConstraintKey],
) -> Option<Vec<usize>> {
    let mut indices = Vec::with_capacity(keys.len());
    let mut search_start_index = 0;
    for &key in keys {
        let constraint_index = constraints[search_start_index..]
            .iter()
            .position(|row| row.key == key)
            .map(|match_offset| search_start_index + match_offset)
            .or_else(|| {
                constraints[..search_start_index]
                    .iter()
                    .position(|row| row.key == key)
            })?;
        indices.push(constraint_index);
        search_start_index = constraint_index + 1;
    }
    Some(indices)
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    let physical = model.model();
    let (Some(rax), Some(rdx)) = (physical.view_named("rax"), physical.view_named("rdx")) else {
        return;
    };
    let result_views = [rax, rdx];
    for (input_keys, output_keys, maximum_result_fragment_count) in [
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
        let Some(input_constraint_indexes) = find_key_indices(constraints, &input_keys) else {
            return;
        };
        let mut output_keys = output_keys.into_iter();
        for result_fragment_count in 1..=maximum_result_fragment_count {
            for &input_index in &input_constraint_indexes {
                let mut row = constraints[input_index].clone();
                let Some(key) = output_keys.next() else {
                    return;
                };
                row.key = key;
                for &view in &result_views[..result_fragment_count] {
                    row.operands
                        .push(register_model::RegisterOperandConstraint::fixed(
                            row.operands.len() as u16,
                            RegisterOperandAccess::Def,
                            view,
                        ));
                    // Defined result fragments cannot remain listed as clobbers.
                    row.clobbers.retain(|unit| !view.write_units.contains(unit));
                }
                constraints.push(row);
            }
        }
    }
}

#[cfg(test)]
mod tests;
