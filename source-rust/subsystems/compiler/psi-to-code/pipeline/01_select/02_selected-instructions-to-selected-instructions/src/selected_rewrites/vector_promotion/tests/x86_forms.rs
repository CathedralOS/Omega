use super::*;
use selected_instruction_analyses::rewriting::instruction;
use selected_instructions::{
    RegisterOperation, SelectedInstructionKind as Kind, SelectedSuccessor,
};
use target::{CpuFeature, X86FeatureSet, X86TargetFeature as Feature};

#[test]
fn streamed_address_fold_keeps_shift_proof_through_if_conversion_graph_search_and_bmi1() {
    check_streamed_shift(false);
}

#[test]
fn second_diamond_round_still_has_the_remapped_header_count() {
    check_streamed_shift(true);
}

fn check_streamed_shift(nested_return: bool) {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use super::super::fixtures::{
        block_from_raw_ids, entry_origin, plain_virtual_register, result_origin, return_terminator,
        scratch_origin, successor_from_raw_ids,
    };
    use crate::streaming::PreparedSelectedOptimization;
    use operation_evidence::value_ranges::ValueRange;
    use optimization_core::{Optimization, OptimizationSelections, OptimizationWorkBudget};
    use selected_instructions::{
        SelectedValueRanges, StagedOptimizedCustodyCore, verify_selected_function_value_ranges,
    };

    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let unsigned = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let row = |id, kind, key, operands: &[VirtualRegisterId]| {
        instruction(
            SelectedInstructionId(id),
            kind,
            environment.constraint(key).unwrap(),
            operands,
        )
    };
    let input = VirtualRegisterId(0);
    let address = VirtualRegisterId(1);
    let count = VirtualRegisterId(2);
    let shifted = VirtualRegisterId(3);
    let zero = VirtualRegisterId(4);
    let redundant = VirtualRegisterId(5);
    let slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let mut shift = row(
        7,
        Kind::ExactShiftRightU64 {
            obligation,
            accepted_fact: facts
                .exact_facts
                .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32])),
        },
        keys.shift_i64,
        &[input, count, shifted],
    );
    shift.provenance.push_obligation(obligation);
    // Folding the frame address deletes v1 and moves the count from v2
    // to v1. Only its header refinement proves the shift safe on both paths.
    let mut function = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        }],
        vec![
            plain_virtual_register(input, class, unsigned, entry_origin(0, 1)),
            plain_virtual_register(address, class, unsigned, scratch_origin(0, 0)),
            plain_virtual_register(count, class, unsigned, result_origin(4, 2)),
            plain_virtual_register(shifted, class, unsigned, result_origin(7, 3)),
            plain_virtual_register(zero, class, unsigned, scratch_origin(1, 0)),
            plain_virtual_register(redundant, class, unsigned, scratch_origin(2, 2)),
        ],
        vec![
            row(
                0,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot).into(),
                    byte_offset: 0,
                },
                keys.frame_address.unwrap(),
                &[address],
            ),
            row(
                1,
                Kind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                },
                keys.materialize_i64,
                &[zero],
            ),
            row(
                2,
                Kind::WrappingAddI64,
                keys.add_i64,
                &[input, zero, redundant],
            ),
            row(
                3,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                keys.store.unwrap(),
                &[address, redundant],
            ),
            row(
                4,
                Kind::TrailingZerosU64,
                keys.extend_integer_word,
                &[input, count],
            ),
            row(5, Kind::CompareI64Zero, keys.compare_i64_zero, &[count]),
        ],
        SelectedInstructionId(6),
        keys.return_unit,
    );
    function.blocks[0].terminator = SelectedTerminator::ConditionalBranch {
        instruction: row(
            6,
            Kind::ConditionalBranchNonZero,
            keys.conditional_branch,
            &[],
        ),
        when_nonzero: successor_from_raw_ids(1, 2, 1),
        when_zero: successor_from_raw_ids(2, 3, 2),
    };
    function.blocks.push(block_from_raw_ids(
        1,
        2,
        vec![shift],
        return_terminator(row(8, Kind::ReturnScalar, keys.return_i64, &[shifted]), 3),
    ));
    function.blocks.push(block_from_raw_ids(
        2,
        3,
        vec![],
        return_terminator(row(9, Kind::ReturnScalar, keys.return_i64, &[input]), 4),
    ));
    if nested_return {
        // Only the inner branch has two return arms on the first pass.
        // Once it collapses the outer shift must use the surviving header
        // refinement, even after removal of both nested return blocks.
        function.blocks[2].instructions.push(row(
            9,
            Kind::CompareI64Zero,
            keys.compare_i64_zero,
            &[input],
        ));
        function.blocks[2].terminator = SelectedTerminator::ConditionalBranch {
            instruction: row(
                10,
                Kind::ConditionalBranchNonZero,
                keys.conditional_branch,
                &[],
            ),
            when_nonzero: successor_from_raw_ids(3, 4, 4),
            when_zero: successor_from_raw_ids(4, 5, 5),
        };
        for block in [3, 4] {
            function.blocks.push(block_from_raw_ids(
                block,
                u64::from(block + 1),
                vec![],
                return_terminator(
                    row(block + 8, Kind::ReturnScalar, keys.return_i64, &[input]),
                    u64::from(block + 3),
                ),
            ));
        }
    }
    let base = ValueRange::new(0, 64).unwrap();
    let refined = ValueRange::new(0, 63).unwrap();
    let ranges = Arc::new(SelectedValueRanges {
        register_ranges: [
            (input, ValueRange::new(1, u64::MAX.into()).unwrap()),
            (count, base),
        ]
        .into(),
        block_offsets: std::iter::once(0)
            .chain(std::iter::repeat_n(1, function.blocks.len()))
            .collect(),
        block_entries: [(count, refined)].into(),
    });
    let plan = selected_instructions::test_support::placeholder_plan(1);
    let selections = OptimizationSelections::new([
        Optimization::SelectedScalarCleanup,
        Optimization::SelectedBoundedExactExtraction,
    ])
    .unwrap();
    let custody = StagedOptimizedCustodyCore {
        psi: plan.psi,
        target,
        entry: function.machine,
        selection: selections.identity(),
        budget_per_pass: OptimizationWorkBudget::new(65536, 8, 65536, 4, 1).unwrap(),
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
        work_schedule: plan.work_schedule,
        register_environment: environment.identity(),
    };
    let contracts = native_contracts(target, function.machine).with_x86_deployment_features(
        X86FeatureSet::from_feature(Feature::Bmi1).with(Feature::Bmi2),
    );
    let session = PreparedSelectedOptimization::prepare(
        target,
        plan.psi,
        function.machine,
        plan.work_schedule,
        custody.optimization_unit,
        custody,
        environment,
        selections,
        custody.budget_per_pass,
        Arc::new(contracts),
        vec![function.machine],
        false,
    )
    .unwrap();
    let output = session
        .optimize_function(
            0,
            function,
            Some(ranges),
            true,
            &mut session.new_worker_scratch(),
            &mut selected_instructions::SelSlab::default(),
        )
        .unwrap();
    let snapshots = output.snapshots.unwrap();
    assert_eq!(snapshots.after_addressing.blocks.len(), 1);
    assert!(
        snapshots
            .after_addressing
            .instructions()
            .any(|row| matches!(row.kind, Kind::Store32Frame { .. }))
    );
    assert!(
        snapshots
            .after_addressing
            .instructions()
            .any(|row| matches!(row.kind, Kind::SelectI64 { .. }))
    );
    assert!(snapshots.after_addressing.instructions().any(|row| {
        matches!(row.kind, Kind::Bmi2ExactShiftI64 { .. })
            && row.provenance.obligations_slice() == [obligation]
    }));
    // Graph extraction reduces the stored input + 0 to input.
    let has_add = |function: &SelectedFunction| {
        function
            .instructions()
            .any(|row| row.kind == Kind::WrappingAddI64)
    };
    assert!(has_add(&snapshots.after_addressing));
    assert!(!has_add(&snapshots.after_structural));
    assert!(
        output
            .function
            .instructions()
            .any(|row| row.kind == Kind::Bmi1TrailingZerosU64)
    );
    let mut allocated = (*plan).clone();
    allocated.entry = output.function.machine;
    allocated.functions = vec![output.function.clone()].into();
    let retained = session.assemble_retained_selection(vec![snapshots], Arc::new(allocated));
    assert!(Arc::ptr_eq(&retained.optimized, &retained.after_structural));
    for (function, ranges) in [
        (
            &retained.after_addressing.functions[0],
            retained
                .after_addressing
                .contracts
                .shared_selected_value_ranges(output.function.machine),
        ),
        (
            &retained.optimized.functions[0],
            retained
                .optimized
                .contracts
                .shared_selected_value_ranges(output.function.machine),
        ),
        (&output.function, output.final_value_ranges),
    ] {
        let ranges = ranges.unwrap();
        verify_selected_function_value_ranges(function, &ranges).unwrap();
        let count_after = function
            .instructions()
            .find(|row| {
                matches!(
                    row.kind,
                    Kind::TrailingZerosU64 | Kind::Bmi1TrailingZerosU64
                )
            })
            .unwrap()
            .operands[1]
            .virtual_register;
        assert_ne!(count_after, count);
        assert_eq!(ranges.register_range(count_after), Some(base));
        assert_eq!(
            ranges.range_at_block(count_after, function.entry_block),
            Some(refined)
        );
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
                let row = environment.constraint(key).unwrap();
                instruction(
                    SelectedInstructionId(10 * block.id.0 + index as u32),
                    kind,
                    row,
                    &registers[..row.operands.len()],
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
fn scans_use_block_features_before_nonzero_proofs_and_keep_the_guard_at_joins() {
    use operation_evidence::value_ranges::ValueRange;
    use selected_instructions::{MachineAlternativeFamily as Family, SelectedValueRanges};
    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    for (feature, independent, guarded, hardware, nonzero, baseline_families, scan) in [
        (
            Feature::Lzcnt,
            Feature::Bmi1,
            [Kind::LeadingZerosU32, Kind::LeadingZerosU64],
            [Kind::LzcntU32, Kind::LzcntU64],
            [Kind::LeadingZerosNonZeroU32, Kind::LeadingZerosNonZeroU64],
            [
                [Family::LeadingZerosU32, Family::LeadingZerosU64],
                [
                    Family::LeadingZerosNonZeroU32,
                    Family::LeadingZerosNonZeroU64,
                ],
            ],
            iced_x86::Mnemonic::Bsr,
        ),
        (
            Feature::Bmi1,
            Feature::Lzcnt,
            [Kind::TrailingZerosU32, Kind::TrailingZerosU64],
            [Kind::Bmi1TrailingZerosU32, Kind::Bmi1TrailingZerosU64],
            [Kind::TrailingZerosNonZeroU32, Kind::TrailingZerosNonZeroU64],
            [
                [Family::TrailingZerosU32, Family::TrailingZerosU64],
                [
                    Family::TrailingZerosNonZeroU32,
                    Family::TrailingZerosNonZeroU64,
                ],
            ],
            iced_x86::Mnemonic::Bsf,
        ),
    ] {
        let source = VirtualRegisterId(0);
        let ranges = |min, max, refine| {
            Some(Arc::new(SelectedValueRanges {
                register_ranges: [(source, ValueRange::new(min, max).unwrap())].into(),
                block_offsets: if refine {
                    [0, 0, 1, 1].into()
                } else {
                    Arc::default()
                },
                block_entries: if refine {
                    [(source, ValueRange::new(1, 1).unwrap())].into()
                } else {
                    Arc::default()
                },
            }))
        };
        let baseline = Feature::Sse2;
        let bitwise_or = |low, high, mask| {
            let carrier = ValueRange::new(low, high).unwrap();
            let result = carrier.bitwise_or(ValueRange::new(mask, mask).unwrap(), carrier);
            ranges(result.min, result.max, false)
        };
        for (probe, deployment, facts, expected_true, expected_join) in [
            (
                independent,
                baseline,
                bitwise_or(0, u32::MAX.into(), 1),
                nonzero,
                nonzero,
            ),
            (
                independent,
                baseline,
                bitwise_or(0, u64::MAX.into(), 1),
                [guarded[0], nonzero[1]],
                [guarded[0], nonzero[1]],
            ),
            (
                independent,
                baseline,
                bitwise_or(0, u64::MAX.into(), 0),
                guarded,
                guarded,
            ),
            (
                independent,
                baseline,
                bitwise_or(i64::MIN.into(), i64::MAX.into(), 1),
                guarded,
                guarded,
            ),
            (feature, baseline, None, hardware, guarded),
            (
                independent,
                feature,
                ranges(1, 1, false),
                hardware,
                hardware,
            ),
            (independent, Feature::Avx2, None, guarded, guarded),
            (independent, baseline, ranges(0, 1, true), nonzero, guarded),
            (independent, baseline, ranges(1, 1, false), nonzero, nonzero),
            (independent, baseline, ranges(0, 1, false), guarded, guarded),
            (
                feature,
                baseline,
                ranges(1, 1_i128 << 32, false),
                hardware,
                [guarded[0], nonzero[1]],
            ),
            (feature, baseline, ranges(-12, -1, false), hardware, nonzero),
        ] {
            let mut function = guarded_diamond(probe);
            for block in function.blocks.iter_mut().skip(1) {
                for (instruction, kind) in block.instructions.iter_mut().zip(guarded) {
                    instruction.kind = kind;
                }
            }
            let mut plan = selected_instructions::test_support::placeholder_plan(1);
            let input = Arc::make_mut(&mut plan);
            input.target = target;
            let mut contracts = native_contracts(target, input.entry)
                .with_x86_deployment_features(X86FeatureSet::from_feature(deployment));
            if let Some(facts) = facts {
                contracts = contracts.with_selected_value_ranges(vec![(function.machine, facts)]);
            }
            input.functions = vec![function].into();
            input.contracts = Arc::new(contracts);
            assert_eq!(
                select_x86_forms(&mut plan, &environment).unwrap(),
                expected_true != guarded
            );
            for (index, expected) in [(1, expected_true), (2, expected_join)] {
                let instructions = &plan.functions[0].blocks[index].instructions;
                assert_eq!(
                    instructions.iter().map(|row| row.kind).collect::<Vec<_>>(),
                    expected
                );
                for (width_index, row) in instructions.iter().enumerate() {
                    if row.kind != hardware[width_index] {
                        let needs_guard = row.kind == guarded[width_index];
                        let family = baseline_families[usize::from(!needs_guard)][width_index];
                        check_scan_guard(row.kind, family, scan, needs_guard);
                    }
                }
            }
            assert!(!select_x86_forms(&mut plan, &environment).unwrap());
        }
    }
}

fn check_scan_guard(
    kind: Kind,
    family: selected_instructions::MachineAlternativeFamily,
    scan: iced_x86::Mnemonic,
    guarded: bool,
) {
    use iced_x86::{Decoder, DecoderOptions, Mnemonic};
    use selected_instructions::MachineAlternativeKey;
    let model = isa_x86_64::validated_x86_64_physical_register_model();
    let operands = ["rsi", "rax"].map(|name| model.model().view_named(name).unwrap().id);
    let encoding = isa_x86_64::encode_x86_64_selected_form(
        model,
        kind,
        MachineAlternativeKey { family, variant: 0 },
        &operands,
    )
    .unwrap();
    let mut decoder = Decoder::new(64, encoding.bytes(), DecoderOptions::NONE);
    assert_eq!(decoder.decode().mnemonic(), scan);
    let guards = decoder
        .iter()
        .filter(|row| row.mnemonic() == Mnemonic::Jne)
        .count();
    assert_eq!(guards, usize::from(guarded), "{kind:?}");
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
fn popcnt_promotes_both_widths_under_direct_implied_or_dominating_features() {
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
    for feature in [
        Feature::Sse2,
        Feature::Popcnt,
        Feature::Sse4_2,
        Feature::Avx2,
    ] {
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
            if matches!(feature, Feature::Popcnt | Feature::Sse4_2 | Feature::Avx2) {
                fast
            } else {
                [Kind::CountOnesU32, Kind::CountOnesU64]
            }
        );
    }
}

#[test]
fn x86_streaming_store_hoists_sfence_out_of_loops_and_ignores_prefetch() {
    use selected_instructions::{MemoryFenceKind, RegisterOperation};

    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let general = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let vector = environment
        .constraint(keys.packed_load_128.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let row = |id, kind, constraint, regs: &[VirtualRegisterId]| {
        instruction(
            SelectedInstructionId(id),
            kind,
            environment.constraint(constraint).unwrap(),
            regs,
        )
    };
    let successor = |block| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(1).unwrap()),
        block: SelectedBlockId(block),
        source_target: BlockId::new(u64::from(block) + 1).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    let pointer = VirtualRegisterId(0);
    let vector_value = VirtualRegisterId(1);
    let counter = VirtualRegisterId(2);
    let mut function = base_function(
        vec![],
        vec![
            make_vreg(pointer, general, SelectedInstructionId(0), 0),
            make_vreg(vector_value, vector, SelectedInstructionId(1), 0),
            make_vreg(counter, general, SelectedInstructionId(2), 0),
        ],
        vec![
            row(
                0,
                Kind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                },
                keys.materialize_i64,
                &[pointer],
            ),
            row(
                1,
                Kind::PackedMaterializeZero,
                keys.packed_materialize_zero.unwrap(),
                &[vector_value],
            ),
            row(
                2,
                Kind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(4),
                },
                keys.materialize_i64,
                &[counter],
            ),
        ],
        SelectedInstructionId(10),
        keys.return_unit,
    );
    let exit_term = std::mem::replace(
        &mut function.blocks[0].terminator,
        SelectedTerminator::Jump {
            instruction: row(3, Kind::Jump, keys.jump, &[]),
            successor: successor(1),
        },
    );
    // Block 1: streaming loop body with PrefetchRead + PackedStore128Streaming, branching back to 1 or exiting to 2.
    function.blocks.push(SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: vec![
            row(
                4,
                Kind::RegisterAccess {
                    operation: RegisterOperation::PrefetchRead { streaming: false },
                },
                keys.prefetch_read.unwrap(),
                &[pointer],
            ),
            row(
                5,
                Kind::PackedStore128Streaming { byte_offset: 0 },
                keys.packed_store_128_streaming.unwrap(),
                &[pointer, vector_value],
            ),
            row(6, Kind::CompareI64Zero, keys.compare_i64_zero, &[counter]),
        ],
        terminator: SelectedTerminator::ConditionalBranch {
            instruction: row(
                7,
                Kind::ConditionalBranchNonZero,
                keys.conditional_branch,
                &[],
            ),
            when_nonzero: successor(1),
            when_zero: successor(2),
        },
    });
    // Block 2: loop exit returning immediately.
    function.blocks.push(SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: Vec::new(),
        terminator: exit_term,
    });

    let mut plan = selected_instructions::test_support::placeholder_plan(1);
    let input = Arc::make_mut(&mut plan);
    input.target = target;
    input.contracts = Arc::new(native_contracts(target, input.entry));
    input.functions = vec![function].into();

    assert!(select_x86_forms(&mut plan, &environment).unwrap());
    let sfence = Kind::RegisterAccess {
        operation: RegisterOperation::MemoryFence(MemoryFenceKind::Store),
    };
    let count_sfence = |block_index: usize| {
        plan.functions[0].blocks[block_index]
            .instructions
            .iter()
            .filter(|instruction| instruction.kind == sfence)
            .count()
    };
    assert_eq!(count_sfence(0), 0, "entry block needs no sfence");
    assert_eq!(
        count_sfence(1),
        0,
        "streaming loop body must stay sfence-free"
    );
    assert_eq!(
        count_sfence(2),
        1,
        "loop exit must emit one sfence before Return"
    );
}

#[test]
fn sse2_fallback_lowers_packed_extracts_and_interleave_without_avx_and_keeps_them_with_avx() {
    use selected_instructions::instructions::{SseIntegerOp, SseUnaryOp};

    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let general = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let vector = environment
        .constraint(keys.packed_copy_128_reg.unwrap())
        .unwrap()
        .operands[0]
        .class;
    let row = |id, kind, constraint, regs: &[VirtualRegisterId]| {
        instruction(
            SelectedInstructionId(id),
            kind,
            environment.constraint(constraint).unwrap(),
            regs,
        )
    };
    let interleave_lanes = [0, 1, 8, 9, 2, 3, 10, 11];
    let left_vec = VirtualRegisterId(0);
    let right_vec = VirtualRegisterId(1);
    let interleaved = VirtualRegisterId(2);
    let low_gpr = VirtualRegisterId(3);
    let high_gpr = VirtualRegisterId(4);
    let sum_gpr = VirtualRegisterId(5);
    let build_function = || {
        base_function(
            vec![],
            vec![
                make_vreg(left_vec, vector, SelectedInstructionId(0), 0),
                make_vreg(right_vec, vector, SelectedInstructionId(1), 0),
                make_vreg(interleaved, vector, SelectedInstructionId(2), 0),
                make_vreg(low_gpr, general, SelectedInstructionId(3), 0),
                make_vreg(high_gpr, general, SelectedInstructionId(4), 0),
                make_vreg(sum_gpr, general, SelectedInstructionId(5), 0),
            ],
            vec![
                row(
                    0,
                    Kind::PackedMaterializeZero,
                    keys.packed_materialize_zero.unwrap(),
                    &[left_vec],
                ),
                row(
                    1,
                    Kind::PackedMaterializeZero,
                    keys.packed_materialize_zero.unwrap(),
                    &[right_vec],
                ),
                row(
                    2,
                    Kind::PackedShuffleI16x8Reg {
                        lanes: interleave_lanes,
                    },
                    keys.packed_shuffle_i16x8_reg.unwrap(),
                    &[left_vec, right_vec, interleaved],
                ),
                row(
                    3,
                    Kind::PackedToGpr64,
                    keys.packed_to_gpr64.unwrap(),
                    &[interleaved, low_gpr],
                ),
                row(
                    4,
                    Kind::PackedHighToGpr64,
                    keys.packed_to_gpr64.unwrap(),
                    &[interleaved, high_gpr],
                ),
                row(
                    5,
                    Kind::WrappingAddI64,
                    keys.add_i64,
                    &[low_gpr, high_gpr, sum_gpr],
                ),
            ],
            SelectedInstructionId(6),
            keys.return_unit,
        )
    };

    // Baseline SSE2 (no AVX): all VEX-only forms must lower to baseline SSE2 ops.
    let mut sse2_plan = selected_instructions::test_support::placeholder_plan(1);
    let sse2_input = Arc::make_mut(&mut sse2_plan);
    sse2_input.target = target;
    sse2_input.contracts = Arc::new(
        native_contracts(target, sse2_input.entry)
            .with_x86_disabled_features(X86FeatureSet::from_feature(Feature::Avx)),
    );
    sse2_input.functions = vec![build_function()].into();

    assert!(select_x86_forms(&mut sse2_plan, &environment).unwrap());
    let sse2_kinds: Vec<Kind> = sse2_plan.functions[0].blocks[0]
        .instructions
        .iter()
        .map(|entry| entry.kind)
        .collect();
    assert!(
        !sse2_kinds.iter().any(|kind| matches!(
            kind,
            Kind::PackedToGpr64 | Kind::PackedHighToGpr64 | Kind::PackedShuffleI16x8Reg { .. }
        )),
        "no VEX-only packed form may survive without AVX: {sse2_kinds:?}"
    );
    assert!(
        sse2_kinds.contains(&Kind::PackedSseBinary128Reg {
            operation: SseIntegerOp::UnpackLowDoublewords,
        }),
        "expected SSE2 punpckldq lowering: {sse2_kinds:?}"
    );
    assert!(
        sse2_kinds.contains(&Kind::PackedSseUnary128Reg {
            operation: SseUnaryOp::SwapQuadwords,
        }),
        "expected SSE2 pshufd $0x4e lowering for PackedHighToGpr64: {sse2_kinds:?}"
    );
    assert_eq!(
        sse2_kinds
            .iter()
            .filter(|kind| matches!(kind, Kind::Float64ToBits))
            .count(),
        2,
        "expected both PackedToGpr64 and PackedHighToGpr64 to finish with Float64ToBits: {sse2_kinds:?}"
    );

    // Positive twin (AVX guaranteed): VEX-native forms stay intact.
    let mut avx_plan = selected_instructions::test_support::placeholder_plan(1);
    let avx_input = Arc::make_mut(&mut avx_plan);
    avx_input.target = target;
    avx_input.contracts = Arc::new(
        native_contracts(target, avx_input.entry)
            .with_x86_deployment_features(X86FeatureSet::from_feature(Feature::Avx)),
    );
    avx_input.functions = vec![build_function()].into();

    assert!(!select_x86_forms(&mut avx_plan, &environment).unwrap());
    let avx_kinds: Vec<Kind> = avx_plan.functions[0].blocks[0]
        .instructions
        .iter()
        .map(|entry| entry.kind)
        .collect();
    assert!(avx_kinds.contains(&Kind::PackedToGpr64), "{avx_kinds:?}");
    assert!(
        avx_kinds.contains(&Kind::PackedHighToGpr64),
        "{avx_kinds:?}"
    );
    assert!(
        avx_kinds.contains(&Kind::PackedShuffleI16x8Reg {
            lanes: interleave_lanes,
        }),
        "{avx_kinds:?}"
    );
}
