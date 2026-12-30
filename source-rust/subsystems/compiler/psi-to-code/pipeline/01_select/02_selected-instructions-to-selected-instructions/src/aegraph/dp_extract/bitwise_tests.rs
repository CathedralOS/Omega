use super::*;
use crate::aegraph::{
    dp_extract::TargetCostModel, optimize_function_aegraph_with_model, tests::build_single_block_fn,
};
use selected_instruction_analyses::{FunctionMachineContext, rewriting::instruction};
use selected_instructions::SelectedInstructionId;
use target::{NativeTarget, TargetCpuFeaturePolicies};

fn build(
    environment: &ValidatedTargetRegisterEnvironment,
    index: u32,
    kind: Kind,
    registers: &[u32],
) -> Row {
    let key = environment
        .selected_keys()
        .for_semantic(machine_semantic_kind(kind))
        .unwrap();
    instruction(
        SelectedInstructionId(index),
        kind,
        environment.constraint(key).unwrap(),
        &registers.iter().copied().map(Register).collect::<Vec<_>>(),
    )
}

fn optimize(rows: Vec<Row>, parameters: u32, feature: Feature) -> Vec<Row> {
    let target = NativeTarget::linux_x64();
    let count = rows.len() as u32;
    let (mut function, environment, keys, general) = build_single_block_fn(
        target,
        parameters,
        count,
        rows,
        Register(parameters + count - 1),
    );
    for row in &function.blocks[0].instructions {
        for operand in &row.operands {
            std::sync::Arc::make_mut(&mut function.contracts).virtual_registers
                [operand.virtual_register.0 as usize]
                .class = operand.class;
        }
    }
    let machine = FunctionMachineContext::from_policies(
        &function,
        &environment,
        calling_conventions::CallingPolicy::SystemVAMD64,
        TargetCpuFeaturePolicies::X86_64 {
            guaranteed: X86FeatureSet::from_feature(feature),
            disabled: X86FeatureSet::EMPTY,
        },
        X86FeatureSet::EMPTY,
    );
    optimize_function_aegraph_with_model(
        &mut function,
        &environment,
        &keys,
        general,
        None,
        &TargetCostModel::for_target(target),
        &machine,
    );
    function.blocks[0].instructions.clone()
}

fn operation(index: usize, left: bool, right: bool) -> bool {
    [left && right, left || right, left != right, !left && right][index]
}

#[test]
fn all_bitwise_trees_agree_on_every_triple() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let wide = |operation| Kind::PackedIntegerBinary512 { operation };
    for kinds in [
        [
            Kind::PackedBitAndU32x4Reg,
            Kind::PackedBitOrU32x4Reg,
            Kind::PackedBitXorU32x4Reg,
            Kind::PackedBitAndNotU32x4Reg,
        ],
        [
            Kind::PackedAndU8x32Reg,
            Kind::PackedOrU8x32Reg,
            Kind::PackedXorU8x32Reg,
            Kind::PackedAndNotU8x32Reg,
        ],
        [
            wide(Binary::And),
            wide(Binary::Or),
            wide(Binary::Xor),
            wide(Binary::AndNot),
        ],
    ] {
        let zmm = matches!(kinds[0], Kind::PackedIntegerBinary512 { .. });
        let feature = if zmm {
            Feature::Avx512f
        } else {
            Feature::Avx512vl
        };
        let row = |index, code, inputs: &[u32]| build(&environment, index, kinds[code], inputs);
        // Enumerate three-node covers up to renaming the external leaves.
        // Each operand can name an earlier result or any of the three leaves.
        for codes in 0..64 {
            let operations = [codes & 3, (codes >> 2) & 3, codes >> 4];
            for wiring in 0..800 {
                let inputs = [
                    0,
                    wiring % 2,
                    (wiring / 2) % 4,
                    (wiring / 8) % 4,
                    (wiring / 32) % 5,
                    wiring / 160,
                ];
                if !(0..5).all(|register| inputs.contains(&register)) {
                    continue;
                }
                let rows = [
                    row(0, operations[0], &[inputs[0], inputs[1], 3]),
                    row(1, operations[1], &[inputs[2], inputs[3], 4]),
                    row(2, operations[2], &[inputs[4], inputs[5], 5]),
                ];
                let tile =
                    vector(&rows, X86FeatureSet::from_feature(feature).with_implied()).unwrap();
                let (Kind::Vpternlogd128 { imm8 }
                | Kind::Vpternlogd256 { imm8 }
                | Kind::Vpternlogd512 { imm8 }) = tile.kind
                else {
                    panic!("missing table")
                };
                for triple in 0..8 {
                    let mut values = [false; 6];
                    for (operand, mask) in [(2, 4), (0, 2), (1, 1)] {
                        values[tile.registers[operand].0 as usize] = triple & mask != 0;
                    }
                    for (position, pair) in inputs.as_chunks::<2>().0.iter().enumerate() {
                        values[3 + position] = operation(
                            operations[position],
                            values[pair[0] as usize],
                            values[pair[1] as usize],
                        );
                    }
                    assert_eq!((imm8 >> triple) & 1, u8::from(values[5]));
                }
            }
        }
        let select = vec![
            row(0, 0, &[0, 1, 3]),
            row(1, 3, &[0, 2, 4]),
            row(2, 1, &[3, 4, 5]),
        ];
        let negative = optimize(
            select.clone(),
            3,
            if zmm { Feature::Avx2 } else { Feature::Avx512f },
        );
        assert!(!negative.iter().any(|row| matches!(
            row.kind,
            Kind::Vpternlogd128 { .. } | Kind::Vpternlogd256 { .. } | Kind::Vpternlogd512 { .. }
        )));
        let selected = optimize(select, 3, feature);
        assert_eq!(selected.len(), 1, "{selected:?}");
        assert!(matches!(
            selected[0].kind,
            Kind::Vpternlogd128 { imm8: 0xca }
                | Kind::Vpternlogd256 { imm8: 0xca }
                | Kind::Vpternlogd512 { imm8: 0xca }
        ));
        for inner in 0..4 {
            for outer in 0..4 {
                for reverse in [false, true] {
                    let inputs = if reverse { [2, 3, 4] } else { [3, 2, 4] };
                    let rows = vec![row(0, inner, &[0, 1, 3]), row(1, outer, &inputs)];
                    let result = optimize(rows, 3, feature);
                    assert_eq!(result.len(), 1, "{result:?}");
                    let (Kind::Vpternlogd128 { imm8 }
                    | Kind::Vpternlogd256 { imm8 }
                    | Kind::Vpternlogd512 { imm8 }) = result[0].kind
                    else {
                        panic!("missing fusion")
                    };
                    assert_eq!(
                        result[0]
                            .operands
                            .iter()
                            .map(|operand| operand.virtual_register.0)
                            .collect::<Vec<_>>(),
                        [1, 2, 0, 4]
                    );
                    for triple in 0..8 {
                        let first = operation(inner, triple & 4 != 0, triple & 2 != 0);
                        let last = triple & 1 != 0;
                        let expected = if reverse {
                            operation(outer, last, first)
                        } else {
                            operation(outer, first, last)
                        };
                        assert_eq!((imm8 >> triple) & 1, u8::from(expected));
                    }
                }
            }
        }
    }
}

#[test]
fn scalar_masks_require_their_own_feature_and_shift_bound() {
    use semantic_vocabulary::IntegerValue::Unsigned;
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let row = |index, kind, inputs: &[u32]| build(&environment, index, kind, inputs);
    for feature in [Feature::Bmi1, Feature::Bmi2] {
        let rows = vec![
            row(0, Kind::BitwiseNotI64, &[0, 2]),
            row(1, Kind::BitwiseAndI64, &[1, 2, 3]),
        ];
        let result = optimize(rows, 2, feature);
        assert_eq!(
            result.iter().any(|row| row.kind == Kind::Bmi1AndnI64),
            feature == Feature::Bmi1
        );
        for count in [0, 1, 32, 63, 64, 65, 255, 256] {
            let rows = vec![
                row(
                    0,
                    Kind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                            Unsigned(1),
                        )
                        .expect("selected immediate fits 64 bits"),
                    },
                    &[1],
                ),
                row(
                    1,
                    Kind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                            Unsigned(count),
                        )
                        .expect("selected immediate fits 64 bits"),
                    },
                    &[2],
                ),
                row(2, Kind::WrappingShiftLeftI64, &[1, 2, 3]),
                row(
                    3,
                    Kind::WrappingSubtractI64Immediate {
                        immediate:
                            selected_instructions::SelectedInt64Immediate::from_integer_value(
                                Unsigned(1),
                            )
                            .expect("selected immediate fits 64 bits"),
                    },
                    &[3, 4],
                ),
                row(4, Kind::BitwiseAndI64, &[4, 0, 5]),
            ];
            let result = optimize(rows, 1, feature);
            if feature == Feature::Bmi2 && count == 0 {
                // The selected BZHI has a zero index, so its result folds to zero.
                assert_eq!(
                    result.last().unwrap().kind,
                    Kind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                            Unsigned(0)
                        )
                        .expect("selected immediate fits 64 bits")
                    }
                );
            }
            assert_eq!(
                result.iter().any(|row| row.kind == Kind::Bmi2BzhiU64),
                feature == Feature::Bmi2 && (1..64).contains(&count),
                "{result:?}"
            );
        }
    }
}
