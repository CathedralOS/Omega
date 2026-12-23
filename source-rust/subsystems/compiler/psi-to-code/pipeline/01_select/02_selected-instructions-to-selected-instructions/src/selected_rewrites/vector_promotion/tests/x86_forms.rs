use super::*;
use selected_instruction_analyses::rewriting::instruction;
use selected_instructions::instructions::SseIntegerOp;
use selected_instructions::{
    RegisterOperation, SelectedInstructionKind as Kind, SelectedSuccessor,
};
use target::{CpuFeature, X86FeatureSet, X86TargetFeature as Feature};

#[test]
fn shifted_gpr_pair_stays_in_registers_on_sse2_and_avx() {
    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let general = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let vector = environment
        .constraint(keys.packed_load_128.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let mut registers = (0..3)
        .map(|index| VirtualRegister {
            id: VirtualRegisterId(index),
            scalar_type: i64_ty(),
            class: general,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: index as usize,
                source_value: ValueId::new(u64::from(index) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        })
        .collect::<Vec<_>>();
    registers.push(make_vreg(
        VirtualRegisterId(3),
        general,
        SelectedInstructionId(0),
        1,
    ));
    registers.push(make_vreg(
        VirtualRegisterId(4),
        general,
        SelectedInstructionId(1),
        1,
    ));
    registers.push(make_vreg(
        VirtualRegisterId(5),
        general,
        SelectedInstructionId(2),
        0,
    ));
    registers.push(make_vreg(
        VirtualRegisterId(6),
        vector,
        SelectedInstructionId(5),
        1,
    ));
    let row = |id, kind, key, operands: &[u32]| {
        instruction(
            SelectedInstructionId(id),
            kind,
            environment.constraint(key).unwrap(),
            &operands
                .iter()
                .copied()
                .map(VirtualRegisterId)
                .collect::<Vec<_>>(),
        )
    };
    let function = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 16,
        }],
        registers,
        vec![
            row(
                0,
                Kind::ShiftRightU64Immediate { shift: 8 },
                keys.extend_integer_word,
                &[0, 3],
            ),
            row(
                1,
                Kind::ShiftLeftI64Immediate { shift: 8 },
                keys.extend_integer_word,
                &[1, 4],
            ),
            row(
                2,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                keys.frame_address.unwrap(),
                &[5],
            ),
            row(
                3,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[5, 3],
            ),
            row(
                4,
                Kind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[5, 4],
            ),
            row(
                5,
                Kind::PackedLoad128 { byte_offset: 0 },
                keys.packed_load_128.unwrap(),
                &[5, 6],
            ),
            row(
                6,
                Kind::PackedStore128 { byte_offset: 0 },
                keys.packed_store_128.unwrap(),
                &[2, 6],
            ),
        ],
        SelectedInstructionId(7),
        keys.return_unit,
    );
    let promoted = validate_selected_program(&environment, target, function);
    for avx in [false, true] {
        let mut plan = selected_instructions::test_support::placeholder_plan(1);
        let input = Arc::make_mut(&mut plan);
        input.target = target;
        input.contracts = Arc::new(native_contracts(target, input.entry));
        input.functions = vec![promoted.clone()].into();
        if avx {
            input.contracts = Arc::new(
                (*input.contracts)
                    .clone()
                    .with_x86_deployment_features(X86FeatureSet::from_feature(Feature::Avx)),
            );
        }
        select_x86_forms(&mut plan, &environment).unwrap();
        let rows = &plan.functions[0].blocks[0].instructions;
        let kinds: Vec<_> = rows.iter().map(|row| row.kind).collect();
        assert!(
            !kinds.iter().any(|kind| matches!(
                kind,
                Kind::Store { .. } | Kind::PackedLoad128 { .. } | Kind::FrameAddress { .. }
            )),
            "{kinds:?}"
        );
        if avx {
            assert!(kinds.contains(&Kind::PackedFromGpr64Pair), "{kinds:?}");
        } else {
            assert!(
                kinds.windows(3).any(|window| window
                    == [
                        Kind::PackedFromGpr64ZeroExtend,
                        Kind::PackedFromGpr64ZeroExtend,
                        Kind::PackedSseBinary128Reg {
                            operation: SseIntegerOp::UnpackLowQuadwords
                        }
                    ]),
                "{kinds:?}"
            );
        }
    }
}

#[test]
fn bmi2_releases_cl_and_allows_either_input_to_be_the_result_without_writing_flags() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let baseline = environment.constraint(keys.shift_i64).unwrap();
    let registers = [
        VirtualRegisterId(0),
        VirtualRegisterId(1),
        VirtualRegisterId(2),
    ];
    let mut function = base_function(
        vec![],
        vec![],
        vec![instruction(
            SelectedInstructionId(0),
            Kind::WrappingShiftLeftI64,
            baseline,
            &registers,
        )],
        SelectedInstructionId(1),
        keys.return_unit,
    );
    let contracts = native_contracts(environment.target(), MachineId::new(1).unwrap());
    for feature in [Feature::Bmi1, Feature::Bmi2] {
        let contracts = contracts
            .clone()
            .with_x86_deployment_features(X86FeatureSet::from_feature(feature));
        promote_bmi2_shifts(
            std::slice::from_mut(&mut function),
            Some(&contracts),
            &environment,
            &keys,
        );
        let shift = &function.blocks[0].instructions[0];
        if feature == Feature::Bmi1 {
            assert_eq!(shift.kind, Kind::WrappingShiftLeftI64);
            assert!(shift.operands[1].fixed_view.is_some());
            assert!(shift.operands[2].early_clobber);
            continue;
        }
        assert!(matches!(shift.kind, Kind::Bmi2WrappingShiftI64 { .. }));
        assert!(!shift.kind.effect().touches_flags);
        assert!(
            shift.clobbers.is_empty()
                && shift.implicit_defs.is_empty()
                && shift.implicit_uses.is_empty()
        );
        let constraint = environment.constraint(shift.constraint).unwrap();
        assert!(
            constraint.clobbers.is_empty()
                && constraint.implicit_defs.is_empty()
                && constraint.implicit_uses.is_empty()
        );
        assert_eq!(constraint.operands.len(), 3);
        for (index, register) in registers.into_iter().enumerate() {
            let operand = &shift.operands[index];
            assert_eq!(*operand, op_from(constraint, index, register));
            assert!(
                operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
            );
            assert_eq!(
                operand.access,
                if index == 2 {
                    RegisterOperandAccess::Def
                } else {
                    RegisterOperandAccess::Use
                }
            );
        }
    }
}

fn guarded_diamond(feature: Feature) -> SelectedFunction {
    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let general = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let probe = VirtualRegisterId(0);
    let row = |id, kind, key, operands: &[VirtualRegisterId]| {
        instruction(
            SelectedInstructionId(id),
            kind,
            environment.constraint(key).unwrap(),
            operands,
        )
    };
    let successor = |index| SelectedSuccessor {
        block: SelectedBlockId(index),
        source_target: BlockId::new(u64::from(index) + 1).unwrap(),
        psi_edge: Some(EdgeId::new(1).unwrap()),
        role: SelectedSuccessorRole::Semantic,
        bindings: vec![],
        structural_bindings: vec![],
        structural_case: None,
        work: vec![],
    };
    let mut function = base_function(
        vec![],
        vec![make_vreg(probe, general, SelectedInstructionId(0), 0)],
        vec![
            row(
                0,
                Kind::RegisterAccess {
                    operation: RegisterOperation::CpuFeatureProbe(CpuFeature::X86_64(feature)),
                },
                keys.cpu_feature_probe.unwrap(),
                &[probe],
            ),
            row(1, Kind::CompareI64Zero, keys.compare_i64_zero, &[probe]),
        ],
        SelectedInstructionId(8),
        keys.return_unit,
    );
    let exit = std::mem::replace(
        &mut function.blocks[0].terminator,
        SelectedTerminator::ConditionalBranch {
            instruction: row(
                2,
                Kind::ConditionalBranchNonZero,
                keys.conditional_branch,
                &[],
            ),
            when_nonzero: successor(1),
            when_zero: successor(2),
        },
    );
    // The true edge executes both counts. The false edge jumps straight to the join.
    for (index, terminator) in [
        (
            1,
            SelectedTerminator::Jump {
                instruction: row(5, Kind::Jump, keys.jump, &[]),
                successor: successor(2),
            },
        ),
        (2, exit),
    ] {
        let mut instructions = Vec::new();
        for kind in [Kind::TrailingZerosU32, Kind::TrailingZerosU64] {
            let register = VirtualRegisterId(function.virtual_registers.len() as u32);
            let id = index * 3 + instructions.len() as u32;
            function.virtual_registers.push(make_vreg(
                register,
                general,
                SelectedInstructionId(id),
                1,
            ));
            instructions.push(row(id, kind, keys.extend_integer_word, &[probe, register]));
        }
        function.blocks.push(SelectedBlock {
            id: SelectedBlockId(index),
            origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(index) + 1).unwrap()),
            instructions,
            terminator,
        });
    }
    function
}

#[test]
fn shifts_and_byte_loops_require_their_own_probe_and_stop_at_the_join() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let contracts = native_contracts(environment.target(), MachineId::new(1).unwrap());
    for feature in [
        Feature::Bmi2,
        Feature::Avx2,
        Feature::Avx512bw,
        Feature::Avx,
    ] {
        let mut function = guarded_diamond(feature);
        for block in function.blocks.iter_mut().skip(1) {
            let registers = [
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                VirtualRegisterId(2),
                VirtualRegisterId(3),
                VirtualRegisterId(4),
            ];
            block.instructions = [
                (Kind::WrappingShiftRightU64, keys.shift_i64),
                (Kind::CopyBytes, keys.copy_bytes.unwrap()),
                (Kind::ZeroBytes, keys.zero_bytes.unwrap()),
            ]
            .into_iter()
            .enumerate()
            .map(|(index, (kind, key))| {
                instruction(
                    SelectedInstructionId(10 * block.id.0 + index as u32),
                    kind,
                    environment.constraint(key).unwrap(),
                    &registers,
                )
            })
            .collect();
        }
        let functions = std::slice::from_mut(&mut function);
        promote_avx_byte_loops(functions, Some(&contracts), &environment, &keys);
        promote_bmi2_shifts(functions, Some(&contracts), &environment, &keys);
        for block in function.blocks.iter().skip(1) {
            let guarded = block.id == SelectedBlockId(1);
            let vector = guarded && matches!(feature, Feature::Avx2 | Feature::Avx512bw);
            let rows = &block.instructions;
            assert_eq!(
                matches!(rows[0].kind, Kind::Bmi2WrappingShiftI64 { .. }),
                guarded && feature == Feature::Bmi2
            );
            assert_eq!(
                rows[1].kind,
                if vector {
                    Kind::VectorCopyBytes
                } else {
                    Kind::CopyBytes
                }
            );
            assert_eq!(
                rows[2].kind,
                if vector {
                    Kind::VectorZeroBytes
                } else {
                    Kind::ZeroBytes
                }
            );
        }
    }
}

#[test]
fn zero_requires_avx_on_every_path_to_the_block() {
    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let key = environment.selected_keys().packed_materialize_zero.unwrap();
    let zero = environment.constraint(key).unwrap();
    let mut function = guarded_diamond(Feature::Avx);
    let registers = &mut Arc::make_mut(&mut function.contracts).virtual_registers;
    for block in function.blocks.iter_mut().skip(1) {
        for row in &mut block.instructions {
            let destination = row.operands[1].virtual_register;
            let vector = &mut registers[destination.0 as usize];
            *vector = make_vreg(destination, zero.operands[0].class, row.id, 0);
            vector.scalar_type = packed_vector_scalar_type();
            *row = instruction(row.id, Kind::PackedMaterializeZero, zero, &[destination]);
        }
    }
    let mut plan = selected_instructions::test_support::placeholder_plan(1);
    let input = Arc::make_mut(&mut plan);
    input.target = target;
    input.contracts = Arc::new(native_contracts(target, input.entry));
    input.functions = vec![function].into();
    assert!(select_x86_forms(&mut plan, &environment).unwrap());
    let blocks = &plan.functions[0].blocks;
    assert!(
        blocks[1]
            .instructions
            .iter()
            .all(|row| row.kind == Kind::PackedMaterializeZero)
    );
    assert!(
        blocks[2]
            .instructions
            .iter()
            .all(|row| row.kind == Kind::PackedSseMaterializeZero)
    );
    assert!(!select_x86_forms(&mut plan, &environment).unwrap());
}

#[test]
fn bmi1_requires_a_guarantee_or_a_dominating_probe() {
    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let function = guarded_diamond(Feature::Bmi1);
    for feature in [Feature::Sse2, Feature::Bmi2, Feature::Bmi1] {
        let mut plan = selected_instructions::test_support::placeholder_plan(1);
        let input = Arc::make_mut(&mut plan);
        input.target = target;
        input.contracts = Arc::new(native_contracts(target, input.entry));
        input.functions = vec![function.clone()].into();
        input.contracts = Arc::new(
            (*input.contracts)
                .clone()
                .with_x86_deployment_features(X86FeatureSet::from_feature(feature)),
        );
        select_x86_forms(&mut plan, &environment).unwrap();
        let kinds = |index: usize| {
            plan.functions[0].blocks[index]
                .instructions
                .iter()
                .map(|row| row.kind)
                .collect::<Vec<_>>()
        };
        let fast = [Kind::Bmi1TrailingZerosU32, Kind::Bmi1TrailingZerosU64];
        assert_eq!(kinds(1), fast);
        assert_eq!(
            kinds(2),
            if feature == Feature::Bmi1 {
                fast
            } else {
                [Kind::TrailingZerosU32, Kind::TrailingZerosU64]
            }
        );
    }
}

#[test]
fn vec256_classifies_sad_absolute_and_unsigned_extrema() {
    for kind in [
        Kind::PackedSadU8x32Reg,
        Kind::PackedAbsI16x16Reg,
        Kind::PackedAbsI32x8Reg,
        Kind::PackedMinU16x16Reg,
        Kind::PackedMaxU16x16Reg,
        Kind::PackedMinU32x8Reg,
        Kind::PackedMaxU32x8Reg,
        Kind::PackedMovemaskU8x32Reg,
        Kind::PackedSrlI16x16Reg { count: 4 },
    ] {
        assert!(vec256_promotion::is_vec256_instruction(&kind), "{kind:?}");
    }
}

#[test]
fn selected_passes_share_block_proofs_and_abi_register_budgets() {
    use crate::aegraph::dp_extract::TargetCostModel;
    use calling_conventions::CallingPolicy::{Aapcs64, MicrosoftX64, SystemVAMD64};
    use selected_instruction_analyses::loop_optimization::{
        LoopLegalityTarget, legality::LoopVectorBank,
    };

    for (target, policy, feature, expected, volatile, zmm) in [
        (
            NativeTarget::windows_x64(),
            MicrosoftX64,
            Feature::Avx2,
            16,
            6,
            false,
        ),
        (
            NativeTarget::windows_x64(),
            SystemVAMD64,
            Feature::Avx2,
            16,
            16,
            false,
        ),
        (
            NativeTarget::windows_x64(),
            MicrosoftX64,
            Feature::Avx512vl,
            32,
            22,
            false,
        ),
        (
            NativeTarget::windows_x64(),
            SystemVAMD64,
            Feature::Avx512vl,
            32,
            32,
            false,
        ),
        (
            NativeTarget::windows_x64(),
            SystemVAMD64,
            Feature::Avx512bw,
            16,
            16,
            true,
        ),
        (
            NativeTarget::linux_arm64(),
            Aapcs64,
            Feature::Sse2,
            32,
            24,
            false,
        ),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let function = base_function(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            SelectedInstructionId(0),
            environment.selected_keys().return_unit,
        );
        let mut contracts = machine_contracts(target, function.machine, policy);
        if target.architecture == target::Architecture::X86_64 {
            contracts =
                contracts.with_x86_deployment_features(X86FeatureSet::from_feature(feature));
        }
        let machine = FunctionMachineContext::new(&function, &contracts, &environment).unwrap();
        let block = function.entry_block;
        let bank = LoopVectorBank::ShortEvex;
        let legality = LoopLegalityTarget::for_block(&machine, block, bank, true);
        let model = TargetCostModel::for_target(target).at_block(&machine, block);
        assert_eq!(model.target_reg_budget, legality.allocatable_gpr_units);
        assert_eq!(model.target_reg_budget, machine.gpr_capacity());
        assert_eq!(model.target_vec_reg_budget, expected);
        assert_eq!(legality.allocatable_vector_units, expected);
        assert_eq!(legality.volatile_vector_units, volatile);
        assert_eq!(legality.supports_zmm_widening(), zmm);
        assert_eq!(machine.vector_bank_capacity(block, bank), expected);
        let mut parameters = VectorParameterBudget::new(&machine, 1);
        for _ in 0..machine.baseline_vector_capacity() / 2 {
            assert!(parameters.reserve(0));
        }
        assert!(!parameters.reserve(0));
        assert_eq!(machine.is_external_win64(), policy == MicrosoftX64);
        assert_eq!(
            machine.x86_features_at_block(block).contains(Feature::Avx2),
            target.architecture == target::Architecture::X86_64
        );
    }
}

#[test]
fn guarded_evex_budget_stops_at_the_join() {
    use selected_instruction_analyses::loop_optimization::{
        LoopLegalityTarget, legality::LoopVectorBank,
    };
    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let function = guarded_diamond(Feature::Avx512vl);
    let contracts = native_contracts(target, function.machine);
    let machine = FunctionMachineContext::new(&function, &contracts, &environment).unwrap();
    let model = crate::aegraph::dp_extract::TargetCostModel::for_target(target);
    for (index, expected) in [(0, 16), (1, 32), (2, 16), (3, 16)] {
        let block = SelectedBlockId(index);
        let bank = LoopVectorBank::ShortEvex;
        let legality = LoopLegalityTarget::for_block(&machine, block, bank, true);
        assert_eq!(
            model.at_block(&machine, block).target_vec_reg_budget,
            expected
        );
        assert_eq!(legality.allocatable_vector_units, expected);
        assert_eq!(machine.vector_bank_capacity(block, bank), expected);
        assert_eq!(
            machine.vector_bank_capacity(block, LoopVectorBank::Baseline),
            16
        );
    }
}

#[test]
fn sse42_promotes_count_ones_u64_and_u32_under_sse42_or_avx2_and_dominating_probe() {
    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let general = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let probe = VirtualRegisterId(0);
    let row = |id, kind, key, operands: &[VirtualRegisterId]| {
        instruction(
            SelectedInstructionId(id),
            kind,
            environment.constraint(key).unwrap(),
            operands,
        )
    };
    let successor = |index| SelectedSuccessor {
        block: SelectedBlockId(index),
        source_target: BlockId::new(u64::from(index) + 1).unwrap(),
        psi_edge: Some(EdgeId::new(1).unwrap()),
        role: SelectedSuccessorRole::Semantic,
        bindings: vec![],
        structural_bindings: vec![],
        structural_case: None,
        work: vec![],
    };
    let mut function = base_function(
        vec![],
        vec![make_vreg(probe, general, SelectedInstructionId(0), 0)],
        vec![
            row(
                0,
                Kind::RegisterAccess {
                    operation: RegisterOperation::CpuFeatureProbe(CpuFeature::X86_64(
                        Feature::Sse4_2,
                    )),
                },
                keys.cpu_feature_probe.unwrap(),
                &[probe],
            ),
            row(1, Kind::CompareI64Zero, keys.compare_i64_zero, &[probe]),
        ],
        SelectedInstructionId(8),
        keys.return_unit,
    );
    let exit = std::mem::replace(
        &mut function.blocks[0].terminator,
        SelectedTerminator::ConditionalBranch {
            instruction: row(
                2,
                Kind::ConditionalBranchNonZero,
                keys.conditional_branch,
                &[],
            ),
            when_nonzero: successor(1),
            when_zero: successor(2),
        },
    );
    for (index, terminator) in [
        (
            1,
            SelectedTerminator::Jump {
                instruction: row(5, Kind::Jump, keys.jump, &[]),
                successor: successor(2),
            },
        ),
        (2, exit),
    ] {
        let mut instructions = Vec::new();
        for (kind, key) in [
            (Kind::CountOnesU32, keys.count_ones_u32.unwrap()),
            (Kind::CountOnesU64, keys.count_ones_u64.unwrap()),
        ] {
            let register = VirtualRegisterId(function.virtual_registers.len() as u32);
            let id = index * 3 + instructions.len() as u32;
            function.virtual_registers.push(make_vreg(
                register,
                general,
                SelectedInstructionId(id),
                1,
            ));
            instructions.push(row(id, kind, key, &[probe, register]));
        }
        function.blocks.push(SelectedBlock {
            id: SelectedBlockId(index),
            origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(index) + 1).unwrap()),
            instructions,
            terminator,
        });
    }
    for feature in [Feature::Sse2, Feature::Sse4_2, Feature::Avx2] {
        let mut plan = selected_instructions::test_support::placeholder_plan(1);
        let input = Arc::make_mut(&mut plan);
        input.target = target;
        input.contracts = Arc::new(native_contracts(target, input.entry));
        input.functions = vec![function.clone()].into();
        input.contracts = Arc::new(
            (*input.contracts)
                .clone()
                .with_x86_deployment_features(X86FeatureSet::from_feature(feature)),
        );
        select_x86_forms(&mut plan, &environment).unwrap();
        let kinds = |index: usize| {
            plan.functions[0].blocks[index]
                .instructions
                .iter()
                .map(|row| row.kind)
                .collect::<Vec<_>>()
        };
        let fast = [Kind::Sse42CountOnesU32, Kind::Sse42CountOnesU64];
        assert_eq!(kinds(1), fast);
        assert_eq!(
            kinds(2),
            if matches!(feature, Feature::Sse4_2 | Feature::Avx2) {
                fast
            } else {
                [Kind::CountOnesU32, Kind::CountOnesU64]
            }
        );
    }
}
