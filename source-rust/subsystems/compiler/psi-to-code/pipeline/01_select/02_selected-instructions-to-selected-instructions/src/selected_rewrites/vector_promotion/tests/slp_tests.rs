use super::*;
use selected_instructions::{SelectedInstructionKind as Kind, instructions::SseIntegerOp};
use target::{X86FeatureSet, X86TargetFeature as Feature};

fn scalar_map(
    environment: &ValidatedTargetRegisterEnvironment,
    lane: u8,
    bytes: u8,
    splat: bool,
) -> SelectedFunction {
    let keys = environment.selected_keys();
    let class = environment.constraint(keys.add_i64).unwrap().operands[0].class;
    let mut registers = vec![];
    for index in 0..2 {
        let mut register = make_vreg(VirtualRegisterId(index), class, SelectedInstructionId(0), 0);
        register.origin = VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(u64::from(index) + 1).unwrap(),
            parameter_index: index as usize,
        };
        registers.push(register);
    }
    let mut rows = vec![];
    let mut append = |kind: Kind, key, inputs: &[VirtualRegisterId]| {
        let id = SelectedInstructionId(rows.len() as u32);
        let row = environment.constraint(key).unwrap();
        let mut operands = inputs.to_vec();
        let result = VirtualRegisterId(registers.len() as u32);
        if !matches!(kind, Kind::Store { .. }) {
            registers.push(make_vreg(result, class, id, inputs.len() as u16));
            operands.push(result);
        }
        rows.push(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: (cleanup::make_operands(row, &operands)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: Default::default(),
        });
        result
    };
    let base = VirtualRegisterId(0);
    for index in 0..bytes / lane {
        let offset = u32::from(index * lane);
        let mut load = |byte_offset| {
            let (kind, key) = match lane {
                1 => (Kind::Load8 { byte_offset }, keys.load8),
                2 => (Kind::Load16 { byte_offset }, keys.load16),
                4 => (Kind::Load32 { byte_offset }, keys.load32),
                _ => unreachable!(),
            };
            append(kind, key.unwrap(), &[base])
        };
        let left = load(offset);
        let right = if splat {
            VirtualRegisterId(1)
        } else {
            load(64 + offset)
        };
        let result = append(Kind::WrappingAddI64, keys.add_i64, &[left, right]);
        append(
            Kind::Store {
                byte_offset: 128 + offset,
                byte_size: lane,
            },
            keys.store.unwrap(),
            &[base, result],
        );
    }
    let end = SelectedInstructionId(rows.len() as u32);
    base_function(vec![], registers, rows, end, keys.return_unit)
}

fn run(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    features: X86FeatureSet,
) {
    let contracts = native_contracts(environment.target(), function.machine)
        .with_auto_vectorization(true)
        .with_x86_deployment_features(features);
    let machine = FunctionMachineContext::new(function, &contracts, environment).unwrap();
    let constraints = environment.selected_keys();
    slp::pack(
        function,
        environment,
        &constraints,
        &machine,
        contracts.profile(),
        &mut None,
    );
    selected_instructions::verify_selected_function_invariants(function).unwrap();
}

#[test]
fn slp_add_maps_and_broadcasts() {
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        for (lane, neon, operation) in [
            (1, Kind::PackedAddU8x16Reg, SseIntegerOp::AddBytes),
            (2, Kind::PackedAddI16x8Reg, SseIntegerOp::AddWords),
            (4, Kind::PackedAddU32x4Reg, SseIntegerOp::AddDoublewords),
        ] {
            for splat in [true, false] {
                let mut function = scalar_map(&environment, lane, 16, splat);
                run(&mut function, &environment, X86FeatureSet::EMPTY);
                let binary = if target == NativeTarget::linux_arm64() {
                    neon
                } else {
                    Kind::PackedSseBinary128Reg { operation }
                };
                assert_eq!(
                    function
                        .instructions()
                        .map(|row| row.kind)
                        .collect::<Vec<_>>(),
                    [
                        Kind::PackedLoad128 { byte_offset: 0 },
                        if splat {
                            Kind::PackedBroadcastGpr {
                                lane_bytes: lane,
                                half_width: false,
                            }
                        } else {
                            Kind::PackedLoad128 { byte_offset: 64 }
                        },
                        binary,
                        Kind::PackedStore128 { byte_offset: 128 }
                    ],
                    "{target:?} lane {lane} splat {splat}"
                );
            }
        }
    }
}

#[test]
fn slp_width_requires_proof() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    for (lane, feature, expected) in [
        (4, Feature::Sse2, 16),
        (4, Feature::Avx2, 32),
        (4, Feature::Avx512f, 64),
        (2, Feature::Avx512bw, 64),
        (1, Feature::Avx512bw, 64),
    ] {
        let mut function = scalar_map(&environment, lane, 64, false);
        run(
            &mut function,
            &environment,
            X86FeatureSet::from_feature(feature),
        );
        assert_eq!(
            function.instructions().count(),
            4 * 64 / expected,
            "{feature:?} {lane}"
        );
        assert_eq!(
            function.blocks[0].instructions[0].kind,
            match expected {
                16 => Kind::PackedLoad128 { byte_offset: 0 },
                32 => Kind::PackedLoad256 { byte_offset: 0 },
                64 => Kind::PackedLoad512 { byte_offset: 0 },
                _ => unreachable!(),
            }
        );
    }
    let mut function = scalar_map(&environment, 2, 64, false);
    run(
        &mut function,
        &environment,
        X86FeatureSet::from_feature(Feature::Avx512f),
    );
    assert!(
        !function
            .instructions()
            .any(|row| matches!(row.kind, Kind::PackedLoad512 { .. }))
    );
}

#[test]
fn slp_rejects_alias_stride_mismatch_and_shared_results() {
    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        for case in 0..6 {
            let mut function = scalar_map(&environment, 4, 16, false);
            let rows = &mut function.blocks[0].instructions;
            match case {
                0 => {
                    for (index, row) in rows.iter_mut().skip(3).step_by(4).enumerate() {
                        row.kind = Kind::Store {
                            byte_offset: 4 + index as u32 * 4,
                            byte_size: 4,
                        };
                    }
                }
                1 => rows[4].kind = Kind::Load32 { byte_offset: 8 },
                2 => rows[6].kind = Kind::WrappingSubtractI64,
                3 => rows[7].kind = rows[3].kind,
                4 => {
                    for row in rows.iter_mut().step_by(4) {
                        row.operands[0].virtual_register = VirtualRegisterId(1);
                    }
                }
                5 => rows[6].operands[0].virtual_register = rows[0].operands[1].virtual_register,
                _ => unreachable!(),
            }
            let before = rows.clone();
            run(&mut function, &environment, X86FeatureSet::EMPTY);
            assert_eq!(function.blocks[0].instructions, before);
        }
    }
}

#[test]
fn slp_promotion_honors_selection_and_preserves_grouped_loads() {
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        for enabled in [false, true] {
            let mut function = scalar_map(&environment, 4, 16, false);
            function.blocks[0]
                .instructions
                .sort_by_key(|row| matches!(row.kind, Kind::Store { .. }));
            renumber_function(&mut function);
            let contracts =
                native_contracts(target, function.machine).with_auto_vectorization(enabled);
            promote_and_simplify_functions(
                std::slice::from_mut(&mut function),
                &environment,
                PromoteAndSimplifyOptions {
                    contracts: Some(&contracts),
                    ..Default::default()
                },
            )
            .unwrap();
            selected_instructions::verify_selected_function_invariants(&function).unwrap();
            assert_eq!(
                function
                    .instructions()
                    .any(|row| matches!(row.kind, Kind::PackedStore128 { byte_offset: 128 })),
                enabled
            );
        }
    }
}

#[test]
fn slp_nearest_float_keeps_lane_order() {
    use selected_instructions::IeeeFloatArithmeticOperation as Float;
    for (target, bytes, operation, features, expected) in [
        (
            NativeTarget::linux_x64(),
            16,
            Float::Subtract,
            X86FeatureSet::EMPTY,
            Kind::PackedSseBinary128Reg {
                operation: SseIntegerOp::SubFloat32,
            },
        ),
        (
            NativeTarget::linux_arm64(),
            16,
            Float::Subtract,
            X86FeatureSet::EMPTY,
            Kind::PackedSubF32x4Reg,
        ),
        (
            NativeTarget::linux_x64(),
            32,
            Float::Multiply,
            X86FeatureSet::from_feature(Feature::Avx2),
            Kind::PackedMulF32x8Reg,
        ),
        (
            NativeTarget::linux_x64(),
            64,
            Float::Add,
            X86FeatureSet::from_feature(Feature::Avx512f),
            Kind::PackedAddF32x16,
        ),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let mut function = scalar_map(&environment, 4, bytes, false);
        let constraint = environment.selected_keys().ieee_float_arithmetic.unwrap();
        let row = environment.constraint(constraint).unwrap();
        for binary in function.blocks[0]
            .instructions
            .iter_mut()
            .skip(2)
            .step_by(4)
        {
            binary.kind = Kind::NearestIeeeFloatArithmetic {
                form: selected_instructions::IeeeFloatArithmeticForm {
                    operation,
                    format: semantic_vocabulary::IeeeFloatFormat::Binary32,
                },
            };
            binary.constraint = constraint;
            binary.operands = cleanup::make_operands(
                row,
                &binary
                    .operands
                    .iter()
                    .map(|operand| operand.virtual_register)
                    .collect::<Vec<_>>(),
            )
            .into();
            binary.clobbers = (row.clobbers.clone()).into();
            binary.implicit_defs = (row.implicit_defs.clone()).into();
            binary.implicit_uses = (row.implicit_uses.clone()).into();
        }
        run(&mut function, &environment, features);
        let rows = &function.blocks[0].instructions;
        assert_eq!(rows.len(), 4);
        assert_eq!(rows[2].kind, expected);
        for index in 0..2 {
            assert_eq!(
                rows[index].operands[1].virtual_register,
                rows[2].operands[index].virtual_register
            );
        }
    }
}

#[test]
fn slp_call_inside_pack_is_a_barrier() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let mut function = scalar_map(&environment, 4, 16, false);
    let constraint = environment.selected_keys().call_unit[0];
    let row = environment.constraint(constraint).unwrap();
    function.blocks[0].instructions.insert(
        4,
        SelectedInstruction {
            id: SelectedInstructionId(17),
            kind: Kind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(99).unwrap(),
                ),
            },
            constraint,
            operands: Default::default(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: Default::default(),
        },
    );
    renumber_function(&mut function);
    let before = function.blocks[0].instructions.clone();
    run(&mut function, &environment, X86FeatureSet::EMPTY);
    assert_eq!(function.blocks[0].instructions, before);
}

#[test]
fn slp_nested_tree_retains_every_scalar_operation() {
    use semantic_vocabulary::OperationId;
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let mut function = scalar_map(&environment, 4, 16, false);
    let mut rows = vec![];
    for lane in function.blocks[0].instructions.clone().as_chunks::<4>().0 {
        rows.extend_from_slice(&lane[..3]);
        let mut extra = lane[2].clone();
        extra.id = SelectedInstructionId(17 + rows.len() as u32);
        let result = VirtualRegisterId(function.virtual_registers.len() as u32);
        function
            .virtual_registers
            .push(make_vreg(result, extra.operands[2].class, extra.id, 2));
        extra.operands[0].virtual_register = lane[2].operands[2].virtual_register;
        extra.operands[1].virtual_register = VirtualRegisterId(1);
        extra.operands[2].virtual_register = result;
        rows.push(extra);
        let mut store = lane[3].clone();
        store.operands[1].virtual_register = result;
        rows.push(store);
    }
    let mut provenance_ops = function.provenance.operations.to_vec();
    for (index, row) in rows.iter_mut().enumerate() {
        let operation = OperationId::new(index as u64 + 1).unwrap();
        provenance_ops.push(operation);
        row.provenance.operations.push(operation);
    }
    function.provenance.operations = provenance_ops.into();
    function.blocks[0].instructions = rows;
    renumber_function(&mut function);
    run(&mut function, &environment, X86FeatureSet::EMPTY);
    assert_eq!(
        function
            .instructions()
            .filter(|row| row.kind == Kind::PackedAddU32x4Reg)
            .count(),
        2
    );
    let mut operations = function
        .instructions()
        .flat_map(|row| row.provenance.operations.iter().copied())
        .collect::<Vec<_>>();
    operations.sort_unstable();
    assert_eq!(
        operations.as_slice(),
        function.provenance.operations.as_ref()
    );
}

#[test]
fn slp_rehomes_scalar_memory_evidence() {
    use selected_instructions::{SelectedMemoryAccess, SelectedMemoryAccessOrigin};
    use semantic_vocabulary::{OperationId, PlaceId};
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let mut function = scalar_map(&environment, 4, 16, false);
    let mut provenance_ops = function.provenance.operations.to_vec();
    for lane in 0..4u32 {
        let operation = OperationId::new(u64::from(lane) + 1).unwrap();
        let load = &mut function.blocks[0].instructions[lane as usize * 4];
        load.provenance.operations.push(operation);
        load.provenance
            .values
            .push(ValueId::new(10 + u64::from(lane)).unwrap());
        let instruction = load.id;
        provenance_ops.push(operation);
        function.memory_accesses.push(SelectedMemoryAccess {
            instruction,
            origin: SelectedMemoryAccessOrigin::Operation(operation),
            place: PlaceId::new(1).unwrap(),
            byte_offset: lane * 4,
            byte_count: 4,
            role: SelectedMemoryAccessRole::ReadMeasuredSpan {
                length: ValueId::new(1).unwrap(),
            },
        });
    }
    function.provenance.operations = provenance_ops.into();
    run(&mut function, &environment, X86FeatureSet::EMPTY);
    let first = &function.blocks[0].instructions[0];
    assert_eq!(first.kind, Kind::PackedLoad128 { byte_offset: 0 });
    assert_eq!(first.provenance.values.len(), 4);
    assert_eq!(function.memory_accesses.len(), 4);
    for (index, access) in function.memory_accesses.iter().enumerate() {
        assert_eq!(access.instruction, first.id);
        assert_eq!(access.byte_offset, index as u32 * 4);
        assert_eq!(access.byte_count, 4);
    }
}
