/*
We verify that every register-call arity and floating-point scalar-call rule
selected by a target retains the exact ABI argument views, result view, implicit
uses/defs, and caller-saved clobber set of its target calling convention.
*/

use super::{
    Architecture, NativeTarget, baseline_target_register_environment, scalar_abi_cases,
    units_for_names,
};
use register_model::RegisterOperandAccess;

#[test]
fn every_register_call_arity_retains_exact_target_abi() {
    for case in scalar_abi_cases() {
        let environment = baseline_target_register_environment(case.target).unwrap();
        let selected_keys = environment.selected_keys();
        let mut integer_arguments = case.arguments.to_vec();
        let darwin = case.target.object_format != target::ObjectFormat::Elf;
        let mut mixed = selected_keys.call_unit_mixed.as_slice();
        if case.target.architecture == Architecture::Aarch64 {
            integer_arguments.extend(["x9", "x10", "x11", "x12", "x13", "x14", "x15"]);
            let vector = target_aarch64::aarch64_vector128_unit_call_keys(darwin);
            mixed = mixed
                .strip_suffix(vector.as_slice())
                .expect("vector unit rows");
        }
        let (keys, scalar_results) = selected_keys
            .call_scalar
            .split_at(integer_arguments.len() + 1);
        let expected_floating_keys = match case.target.architecture {
            Architecture::X86_64 => target_x86_64::x86_64_float_scalar_call_keys(
                case.target == NativeTarget::windows_x64(),
            ),
            Architecture::Aarch64 => target_aarch64::aarch64_float_scalar_call_keys(darwin),
            Architecture::Wasm32 | Architecture::Wasm64 => unreachable!(),
        };
        let (floating_keys, vector_keys) = scalar_results.split_at(expected_floating_keys.len());
        assert_eq!(floating_keys, expected_floating_keys);
        if case.target.architecture == Architecture::Aarch64 {
            assert_eq!(
                vector_keys,
                target_aarch64::aarch64_vector128_scalar_call_keys(darwin)
            );
        } else {
            assert!(vector_keys.is_empty());
        }
        let generic = environment.constraint(case.call).unwrap();
        for (arity, key) in keys.iter().copied().enumerate() {
            let row = environment.constraint(key).unwrap();
            assert_eq!(row.operands.len(), arity + 1);
            let selected_uses: &[&str] = match case.target.architecture {
                Architecture::X86_64 => &["rsp", "rip"],
                Architecture::Aarch64 => &["sp", "pc"],
                Architecture::Wasm32 | Architecture::Wasm64 => unreachable!(),
            };
            assert_eq!(
                row.implicit_uses,
                units_for_names(environment.physical().model(), selected_uses)
            );
            assert_eq!(row.implicit_defs, generic.implicit_defs);
            assert_eq!(row.clobbers, generic.clobbers);
            for (ordinal, (operand, name)) in row
                .operands
                .iter()
                .zip(
                    integer_arguments[..arity]
                        .iter()
                        .copied()
                        .chain([case.result]),
                )
                .enumerate()
            {
                assert_eq!(operand.operand, ordinal as u16);
                assert_eq!(
                    operand.access,
                    if ordinal == arity {
                        RegisterOperandAccess::Def
                    } else {
                        RegisterOperandAccess::Use
                    }
                );
                assert_eq!(
                    operand.fixed_view,
                    Some(environment.physical().model().view_named(name).unwrap().id)
                );
            }
        }
        let float_name = match case.target.architecture {
            Architecture::X86_64 => "xmm0",
            Architecture::Aarch64 => "d0",
            Architecture::Wasm32 | Architecture::Wasm64 => unreachable!(),
        };
        let expected_inputs = selected_keys
            .call_unit
            .iter()
            .take(case.arguments.len() + 1)
            .chain(mixed)
            .copied()
            .map(|key| (key, float_name))
            .chain(mixed.iter().copied().map(|key| (key, case.result)))
            .collect::<Vec<_>>();
        assert_eq!(floating_keys.len(), expected_inputs.len());
        for (key, (input_key, result_name)) in floating_keys.iter().copied().zip(expected_inputs) {
            let row = environment.constraint(key).unwrap();
            let input = environment.constraint(input_key).unwrap();
            let result = environment
                .physical()
                .model()
                .view_named(result_name)
                .unwrap();
            let (output, arguments) = row.operands.split_last().unwrap();
            assert_eq!(arguments, input.operands);
            assert_eq!(output.operand as usize, arguments.len());
            assert_eq!(output.access, RegisterOperandAccess::Def);
            assert_eq!(output.class, result.class);
            assert_eq!(output.fixed_view, Some(result.id));
            assert_eq!(row.implicit_uses, input.implicit_uses);
            assert_eq!(row.implicit_defs, input.implicit_defs);
            let expected_clobbers = input
                .clobbers
                .iter()
                .copied()
                .filter(|unit| !result.write_units.contains(unit))
                .collect::<Vec<_>>();
            assert_eq!(row.clobbers, expected_clobbers);
        }
    }
}
