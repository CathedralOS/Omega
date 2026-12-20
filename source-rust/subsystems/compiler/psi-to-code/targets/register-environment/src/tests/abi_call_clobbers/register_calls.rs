// Tests verifying that every selected register-call arity and floating-point/vector
// scalar-call row matches its target calling convention's views, implicit state, and clobbers.

use super::{
    Architecture, baseline_target_register_environment, scalar_abi_cases, units_for_names,
};
use register_model::RegisterOperandAccess;
use target::ObjectFormat;

#[test]
fn every_register_call_arity_retains_exact_target_abi() {
    for case in scalar_abi_cases() {
        let environment = baseline_target_register_environment(case.target).unwrap();
        let selected_keys = environment
            .call_keys(
                calling_conventions::CallingPolicy::native_for_target(case.target),
                false,
            )
            .unwrap();
        let mut integer_arguments = case.arguments.to_vec();
        // The System V bank also contains direct-only integer calls.
        if case.target.architecture == Architecture::X86_64
            && case.target.object_format != ObjectFormat::Coff
        {
            integer_arguments.extend(["r10", "r11", "rax"]);
        }
        let darwin = case.target.object_format != ObjectFormat::Elf;
        let (vector_units, expected_vector_keys) =
            if case.target.architecture == Architecture::Aarch64 {
                integer_arguments.extend(["x9", "x10", "x11", "x12", "x13", "x14", "x15"]);
                (
                    target_aarch64::aarch64_vector128_unit_call_keys(darwin),
                    target_aarch64::aarch64_vector128_scalar_call_keys(darwin),
                )
            } else {
                (Vec::new(), Vec::new())
            };
        let mixed = selected_keys
            .call_unit_mixed
            .strip_suffix(vector_units.as_slice())
            .expect("vector unit rows");
        let (keys, scalar_results) = selected_keys
            .call_scalar
            .split_at(integer_arguments.len() + 1);
        let expected_floating_keys = match case.target.architecture {
            Architecture::X86_64 => target_x86_64::x86_64_float_scalar_call_keys(
                case.target.object_format == ObjectFormat::Coff,
            ),
            Architecture::Aarch64 => target_aarch64::aarch64_float_scalar_call_keys(darwin),
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64 => unreachable!(),
        };
        let (floating_keys, vector_keys) = scalar_results.split_at(expected_floating_keys.len());
        assert_eq!(floating_keys, expected_floating_keys);
        assert_eq!(vector_keys, expected_vector_keys);
        let generic = environment.constraint(case.call).unwrap();
        for (arity, key) in keys.iter().copied().enumerate() {
            let row = environment.constraint(key).unwrap();
            assert_eq!(row.operands.len(), arity + 1);
            let selected_uses: &[&str] = match case.target.architecture {
                Architecture::X86_64 => &["rsp", "rip"],
                Architecture::Aarch64 => &["sp", "pc"],
                Architecture::Wasm32
                | Architecture::Wasm64
                | Architecture::Alpha
                | Architecture::Riscv64 => unreachable!(),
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
        let float_name = case.float_result;
        let floating_inputs = selected_keys
            .call_unit
            .iter()
            .take(case.arguments.len() + 1)
            .chain(mixed)
            .copied()
            .map(|key| (key, float_name))
            .chain(mixed.iter().copied().map(|key| (key, case.result)));
        // AArch64 vector inputs support both scalar result banks for up to eight
        // integer arguments. The private arities support an integer result only.
        let ordinary_vector_count = (case.arguments.len() + 1) * 8;
        let vector_inputs = vector_units
            .iter()
            .take(ordinary_vector_count)
            .copied()
            .map(|key| (key, case.result))
            .chain(
                vector_units
                    .iter()
                    .take(ordinary_vector_count)
                    .copied()
                    .map(|key| (key, float_name)),
            )
            .chain(
                vector_units
                    .iter()
                    .skip(ordinary_vector_count)
                    .copied()
                    .map(|key| (key, case.result)),
            );
        let expected_inputs = floating_inputs.chain(vector_inputs).collect::<Vec<_>>();
        let selected_scalar_keys = floating_keys.iter().chain(vector_keys).copied();
        assert_eq!(selected_scalar_keys.clone().count(), expected_inputs.len());
        for (key, (input_key, result_name)) in selected_scalar_keys.zip(expected_inputs) {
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
