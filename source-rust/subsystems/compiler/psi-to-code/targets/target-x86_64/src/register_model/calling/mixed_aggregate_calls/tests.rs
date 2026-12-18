// Unit tests verifying System V and Microsoft mixed-aggregate call constraint rows and validator rejection of clobber/operand mutations.

use super::super::{
    validate_x86_64_register_constraint_catalog, x86_64_microsoft_register_unit_call_keys,
    x86_64_register_constraint_catalog, x86_64_system_v_register_unit_call_keys,
};
use super::{
    RegisterOperandAccess, x86_64_microsoft_mixed_aggregate_call_keys,
    x86_64_system_v_mixed_aggregate_call_keys,
};

#[test]
fn mixed_aggregate_rows_preserve_banks_results_and_other_call_effects() {
    let model = crate::validated_x86_64_physical_register_model();
    let catalog = x86_64_register_constraint_catalog(model);
    validate_x86_64_register_constraint_catalog(catalog.clone(), model).unwrap();
    let mut expected_rows = Vec::new();
    for result_fragment_count in 1..=2 {
        for general_count in 0..=6 {
            for float_count in 1..=8 {
                let register_names = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
                    .into_iter()
                    .take(general_count)
                    .map(str::to_owned)
                    .chain((0..float_count).map(|operand_index| format!("xmm{operand_index}")))
                    .collect::<Vec<_>>();
                expected_rows.push((
                    register_names,
                    result_fragment_count,
                    x86_64_system_v_register_unit_call_keys()[0],
                ));
            }
        }
    }
    for parameter_count in 1..=4 {
        for float_mask in 1..(1_u16 << parameter_count) {
            let register_names = ["rcx", "rdx", "r8", "r9"]
                .into_iter()
                .take(parameter_count)
                .enumerate()
                .filter(|(operand_index, _)| float_mask & (1 << operand_index) == 0)
                .map(|(_, name)| name.to_owned())
                .chain(
                    (0..parameter_count)
                        .filter(|operand_index| float_mask & (1 << operand_index) != 0)
                        .map(|operand_index| format!("xmm{operand_index}")),
                )
                .collect::<Vec<_>>();
            expected_rows.push((
                register_names,
                1,
                x86_64_microsoft_register_unit_call_keys()[0],
            ));
        }
    }
    let keys = x86_64_system_v_mixed_aggregate_call_keys()
        .into_iter()
        .chain(x86_64_microsoft_mixed_aggregate_call_keys())
        .collect::<Vec<_>>();
    assert_eq!(keys.len(), expected_rows.len());
    for (key, (input_register_names, result_fragment_count, base_key)) in
        keys.into_iter().zip(expected_rows)
    {
        let row = catalog.constraint(key).unwrap();
        let base_constraint = catalog.constraint(base_key).unwrap();
        let register_names = input_register_names
            .iter()
            .map(String::as_str)
            .chain(["rax", "rdx"].into_iter().take(result_fragment_count))
            .collect::<Vec<_>>();
        assert_eq!(row.operands.len(), register_names.len());
        for (operand_index, (operand, name)) in row.operands.iter().zip(register_names).enumerate()
        {
            let view = model.model().view_named(name).unwrap();
            assert_eq!(operand.operand, operand_index as u16);
            assert_eq!(operand.fixed_view, Some(view.id));
            assert_eq!(operand.class, view.class);
            assert_eq!(
                operand.access,
                if operand_index < input_register_names.len() {
                    RegisterOperandAccess::Use
                } else {
                    RegisterOperandAccess::Def
                }
            );
            assert_eq!(operand.tied_to, None);
            assert!(!operand.early_clobber);
        }
        let result_units = ["rax", "rdx"]
            .into_iter()
            .take(result_fragment_count)
            .flat_map(|name| &model.model().view_named(name).unwrap().write_units)
            .collect::<Vec<_>>();
        assert_eq!(
            row.clobbers,
            base_constraint
                .clobbers
                .iter()
                .copied()
                .filter(|unit| !result_units.contains(&unit))
                .collect::<Vec<_>>()
        );
        assert_eq!(row.implicit_uses, base_constraint.implicit_uses);
        assert_eq!(row.implicit_defs, base_constraint.implicit_defs);

        if !matches!(key.variant, 1100 | 1155 | 1156 | 1211 | 1220 | 1245) {
            continue;
        }
        for mutation in 0..3 {
            let mut changed = catalog.clone();
            let row = register_model::find_register_constraint_mut(&mut changed.constraints, key)
                .unwrap();
            match mutation {
                0 => {
                    row.clobbers.push(*result_units[0]);
                    row.clobbers.sort_unstable();
                }
                1 => row.operands.last_mut().unwrap().access = RegisterOperandAccess::Use,
                _ => {
                    row.operands[input_register_names.len() - 1].fixed_view =
                        Some(model.model().view_named("r11").unwrap().id)
                }
            }
            assert!(
                validate_x86_64_register_constraint_catalog(changed, model).is_err(),
                "{key:?} mutation {mutation}"
            );
        }
    }
}
