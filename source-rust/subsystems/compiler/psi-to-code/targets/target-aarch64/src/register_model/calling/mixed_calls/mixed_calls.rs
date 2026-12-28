// We synthesize AArch64 mixed integer+float call constraints for both AAPCS64
// and Darwin/Windows by cloning each ABI's 0-argument unit-call row and filling
// fixed `x0..x7` (`0..=8` general inputs) paired with `d0..d7` (`1..=8` float
// inputs), yielding `9 * 8 = 72` mixed-unit rows per ABI (`800..872` and
// `872..944`). From those 72 unit rows we derive `2 * 72 = 144` mixed-aggregate
// rows per ABI (`1100..1244` and `1300..1444`) by appending 1 or 2 `Def` result
// operands (`x0`, `x1`) and stripping their write units from the row's clobber
// list. We also clone each ABI's base unit-call row to seed its normalized
// foreign-call key (`3000` / `3300`).

// Unit tests live in sibling `tests.rs`.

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
    const X_NAMES: [&str; 8] = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"];
    const D_NAMES: [&str; 8] = ["d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7"];
    let physical = model.model();
    let mut x_views = Vec::with_capacity(8);
    for name in X_NAMES {
        let Some(view) = physical.view_named(name) else {
            return;
        };
        x_views.push(view);
    }
    let mut d_views = Vec::with_capacity(8);
    for name in D_NAMES {
        let Some(view) = physical.view_named(name) else {
            return;
        };
        d_views.push(view);
    }

    constraints.reserve(2 * (72 + 144));
    let mut unit_starts: [Option<usize>; 2] = [None, None];
    for (abi_index, darwin) in [false, true].into_iter().enumerate() {
        let base_key = aarch64_register_unit_call_keys(darwin)[0];
        let keys = aarch64_mixed_unit_call_keys(darwin);
        let Some(base) = find_register_constraint(constraints, base_key).cloned() else {
            continue;
        };
        let start = constraints.len();
        let mut keys = keys.into_iter();
        for general_count in 0..=8 {
            for float_count in 1..=8 {
                let mut row = base.clone();
                let Some(key) = keys.next() else { return };
                row.key = key;
                let mut operands = Vec::with_capacity(general_count + float_count);
                for (position, &view) in x_views.iter().take(general_count).enumerate() {
                    operands.push(RegisterOperandConstraint::fixed(
                        position as u16,
                        RegisterOperandAccess::Use,
                        view,
                    ));
                }
                for (position, &view) in d_views.iter().take(float_count).enumerate() {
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
        unit_starts[abi_index] = Some(start);
    }
    let result_views_all = [x_views[0], x_views[1]];
    for (abi_index, darwin) in [false, true].into_iter().enumerate() {
        let Some(start) = unit_starts[abi_index] else {
            return;
        };
        for (ordinal, key) in aarch64_mixed_aggregate_call_keys(darwin)
            .into_iter()
            .enumerate()
        {
            let mut row = constraints[start + (ordinal % 72)].clone();
            row.key = key;
            let result_count = ordinal / 72 + 1;
            for &view in result_views_all.iter().take(result_count) {
                row.operands.push(RegisterOperandConstraint::fixed(
                    row.operands.len() as u16,
                    RegisterOperandAccess::Def,
                    view,
                ));
                // A register defined as an explicit result operand must not also appear in `clobbers`.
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
