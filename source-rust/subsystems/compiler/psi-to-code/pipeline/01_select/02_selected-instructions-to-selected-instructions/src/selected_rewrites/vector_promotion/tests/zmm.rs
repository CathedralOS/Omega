use super::*;
use selected_instruction_analyses::rewriting::instruction;
use selected_instructions::instructions::IntegerBinary512 as Binary;
use selected_instructions::{
    RegisterOperation, SelectedInstructionKind as Kind, SelectedSuccessor,
};
use target::{CpuFeature, X86FeatureSet, X86TargetFeature as Feature};

fn promote(function: &mut SelectedFunction, feature: Feature) {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let contracts = native_contracts(environment.target(), function.machine)
        .with_x86_deployment_features(X86FeatureSet::from_feature(feature));
    super::super::zmm::promote(
        std::slice::from_mut(function),
        &contracts,
        &environment,
        &environment.selected_keys(),
    )
    .unwrap();
}

fn halves(bytes: u32, projection: Option<bool>) -> SelectedFunction {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let slot = |slot_index| LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index,
    };
    let sizes = if projection.is_some() {
        [64, 64, 32]
    } else {
        [32, 32, 64]
    };
    let slots = sizes
        .into_iter()
        .enumerate()
        .map(|(index, byte_size)| SelectedLocalStorageSlot {
            id: slot(index as u32),
            byte_size,
            alignment: bytes as u16,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot(index as u32)),
        })
        .collect();
    let count = sizes[2] / bytes;
    let mut registers = Vec::new();
    let mut rows = Vec::new();
    for index in 0..count {
        let offset = index * bytes;
        let source =
            FrameStorageSlotId::Local(slot(if projection.is_some() { 0 } else { offset / 32 }));
        let byte_offset = offset % 32 + if projection == Some(true) { 32 } else { 0 };
        let (kind, key) = if bytes == 1 {
            (
                Kind::Load8Frame {
                    slot: source.into(),
                    byte_offset,
                },
                keys.load8_frame,
            )
        } else {
            (
                Kind::Load16Frame {
                    slot: source.into(),
                    byte_offset,
                },
                keys.load16_frame,
            )
        };
        let constraint = environment.constraint(key.unwrap()).unwrap();
        let register = VirtualRegisterId(index);
        registers.push(make_vreg(
            register,
            constraint.operands[0].class,
            SelectedInstructionId(index),
            0,
        ));
        rows.push(instruction(
            SelectedInstructionId(index),
            kind,
            constraint,
            &[register],
        ));
    }
    for index in 0..count {
        let destination = FrameStorageSlotId::Local(slot(2));
        let byte_offset = index * bytes;
        let (kind, key) = if bytes == 1 {
            (
                Kind::Store8Frame {
                    slot: destination.into(),
                    byte_offset,
                },
                keys.store8_frame,
            )
        } else {
            (
                Kind::Store16Frame {
                    slot: destination.into(),
                    byte_offset,
                },
                keys.store16_frame,
            )
        };
        let constraint = environment.constraint(key.unwrap()).unwrap();
        let scratch = VirtualRegisterId(index + count);
        let id = SelectedInstructionId(index + count);
        registers.push(make_vreg(scratch, constraint.operands[1].class, id, 1));
        rows.push(instruction(
            id,
            kind,
            constraint,
            &[VirtualRegisterId(index), scratch],
        ));
    }
    base_function(
        slots,
        registers,
        rows,
        SelectedInstructionId(count * 2),
        keys.return_unit,
    )
}

#[test]
fn byte_and_word_halves_require_a_complete_ordered_copy_and_avx512f() {
    for bytes in [1, 2] {
        for projection in [None, Some(false), Some(true)] {
            let original = halves(bytes, projection);
            let mut baseline = original.clone();
            promote(&mut baseline, Feature::Avx2);
            assert_eq!(baseline, original);
            let mut swapped = original.clone();
            let rows = &mut swapped.blocks[0].instructions;
            let last = rows.len() - 1;
            rows.swap(last, last - 1);
            let unchanged = swapped.clone();
            promote(&mut swapped, Feature::Avx512bw);
            assert_eq!(swapped, unchanged);
            let mut function = original;
            promote(&mut function, Feature::Avx512f);
            let kinds: Vec<_> = function.instructions().map(|row| row.kind).collect();
            assert!(
                !kinds.iter().any(|kind| direct_frame_access(kind).is_some()),
                "{kinds:?}"
            );
            let expected = match projection {
                None => Kind::PackedInsertHigh256Of512Reg,
                Some(true) => Kind::PackedExtract256Of512Reg {
                    high: true,
                    linear_pack: false,
                },
                Some(false) => Kind::PackedLoad256 { byte_offset: 0 },
            };
            assert_eq!(
                kinds.iter().filter(|&&kind| kind == expected).count(),
                1,
                "{kinds:?}"
            );
        }
    }
}

fn binary_pair(kind: Kind, wide: bool) -> SelectedFunction {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let mut rows = Vec::new();
    let mut registers = Vec::new();
    let mut emit =
        |kind, key: Option<RegisterConstraintKey>, inputs: &[VirtualRegisterId], bits| {
            let constraint = environment.constraint(key.unwrap()).unwrap();
            let id = SelectedInstructionId(rows.len() as u32);
            let mut operands = inputs.to_vec();
            let result = VirtualRegisterId(registers.len() as u32);
            if bits != 0 {
                let mut register = make_vreg(
                    result,
                    constraint.operands[inputs.len()].class,
                    id,
                    inputs.len() as u16,
                );
                register.scalar_type =
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
                registers.push(register);
                operands.push(result);
            }
            rows.push(instruction(id, kind, constraint, &operands));
            result
        };
    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let pointer = emit(
        Kind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot).into(),
            byte_offset: 0,
        },
        keys.frame_address,
        &[],
        64,
    );
    if wide {
        let source = emit(
            Kind::PackedLoad512 { byte_offset: 0 },
            keys.packed_load_512,
            &[pointer],
            512,
        );
        emit(
            Kind::PackedStore512 { byte_offset: 0 },
            keys.packed_store_512,
            &[pointer, source],
            0,
        );
    }
    let inputs = [0, 32].map(|byte_offset| {
        emit(
            Kind::PackedLoad256 { byte_offset },
            keys.packed_load_256,
            &[pointer],
            256,
        )
    });
    for byte_offset in [0, 32] {
        let value = if kind == Kind::PackedAvgU8x16Reg {
            let low = inputs.map(|source| {
                emit(
                    Kind::PackedExtractLow128Of256Reg,
                    keys.packed_extract_128_of_256_reg,
                    &[source],
                    128,
                )
            });
            let high = inputs.map(|source| {
                emit(
                    Kind::PackedExtractHigh128Of256Reg,
                    keys.packed_extract_128_of_256_reg,
                    &[source],
                    128,
                )
            });
            let results = [low, high].map(|pair| emit(kind, keys.packed_avg_u8x16_reg, &pair, 128));
            emit(
                Kind::PackedInsertHigh128Of256Reg,
                keys.packed_insert_high_128_of_256_reg,
                &results,
                256,
            )
        } else {
            emit(kind, keys.packed_add_f32x8_reg, &inputs, 256)
        };
        emit(
            Kind::PackedStore256 { byte_offset },
            keys.packed_store_256,
            &[pointer, value],
            0,
        );
    }
    let end = SelectedInstructionId(rows.len() as u32);
    base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 64,
            alignment: 1,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        }],
        registers,
        rows,
        end,
        keys.return_unit,
    )
}

#[test]
fn byte_word_pairs_require_bw_even_without_prior_zmm() {
    for (kind, operation) in [
        (Kind::PackedMinU8x32Reg, Binary::MinUnsignedByte),
        (Kind::PackedMaxU8x32Reg, Binary::MaxUnsignedByte),
        (Kind::PackedMinI16x16Reg, Binary::MinSignedWord),
        (Kind::PackedMaxI16x16Reg, Binary::MaxSignedWord),
        (Kind::PackedAddI16x16Reg, Binary::AddWord),
        (Kind::PackedSubI16x16Reg, Binary::SubWord),
        (Kind::PackedAddU8x32Reg, Binary::AddByte),
        (Kind::PackedSubU8x32Reg, Binary::SubByte),
        (
            Kind::PackedSaturatingAddU8x32Reg,
            Binary::AddUnsignedByteSaturating,
        ),
        (
            Kind::PackedSaturatingSubU8x32Reg,
            Binary::SubUnsignedByteSaturating,
        ),
        (Kind::PackedAvgU8x16Reg, Binary::AverageUnsignedByte),
    ] {
        for (feature, wide) in [
            (Feature::Avx2, false),
            (Feature::Avx512f, false),
            (Feature::Avx512f, true),
            (Feature::Avx512bw, false),
            (Feature::Avx512bw, true),
        ] {
            let mut function = binary_pair(kind, wide);
            let original = function.clone();
            promote(&mut function, feature);
            if feature != Feature::Avx512bw {
                assert_eq!(function, original);
                continue;
            }
            let kinds: Vec<_> = function.instructions().map(|row| row.kind).collect();
            assert!(!kinds.contains(&kind), "{kinds:?}");
            assert_eq!(
                kinds
                    .iter()
                    .filter(|&&row| row == Kind::PackedIntegerBinary512 { operation })
                    .count(),
                1,
                "{kinds:?}"
            );
        }
    }
}

#[test]
fn average_cleanup_retires_unused_frame_address_accesses() {
    use selected_instructions::{SelectedMemoryAccess, SelectedMemoryAccessOrigin};
    let mut function = binary_pair(Kind::PackedAvgU8x16Reg, true);
    let mut address = function.blocks[0].instructions[0].clone();
    address.id = SelectedInstructionId(100);
    let pointer = VirtualRegisterId(function.virtual_registers.len() as u32);
    address.operands[0].virtual_register = pointer;
    function
        .virtual_registers
        .push(make_vreg(pointer, address.operands[0].class, address.id, 0));
    let slot = function.local_storage_slots[0].id;
    function.memory_accesses.push(SelectedMemoryAccess {
        instruction: address.id,
        origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        byte_offset: 0,
        byte_count: 64,
        role: SelectedMemoryAccessRole::AddressLocal { slot },
    });
    function.blocks[0].instructions.push(address);
    promote(&mut function, Feature::Avx512bw);
    assert!(function.memory_accesses.is_empty());
    assert!(function.ids_are_positions());
}

#[test]
fn runtime_bw_probe_only_widens_the_true_edge() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let mut function = binary_pair(Kind::PackedMinU8x32Reg, false);
    let probe = VirtualRegisterId(function.virtual_registers.len() as u32);
    let row = |index, kind, key, operands: &[VirtualRegisterId]| {
        instruction(
            SelectedInstructionId(index),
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
    let general = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    function
        .virtual_registers
        .push(make_vreg(probe, general, SelectedInstructionId(50), 0));
    let mut guarded = function.blocks[0].clone();
    guarded.id = SelectedBlockId(1);
    guarded.origin = SelectedBlockOrigin::Source(BlockId::new(2).unwrap());
    function.blocks[0].instructions = vec![
        row(
            50,
            Kind::RegisterAccess {
                operation: RegisterOperation::CpuFeatureProbe(CpuFeature::X86_64(
                    Feature::Avx512bw,
                )),
            },
            keys.cpu_feature_probe.unwrap(),
            &[probe],
        ),
        row(51, Kind::CompareI64Zero, keys.compare_i64_zero, &[probe]),
    ];
    function.blocks[0].terminator = SelectedTerminator::ConditionalBranch {
        instruction: row(
            52,
            Kind::ConditionalBranchNonZero,
            keys.conditional_branch,
            &[],
        ),
        when_nonzero: successor(1),
        when_zero: successor(2),
    };
    let mut fallback = guarded.clone();
    fallback.id = SelectedBlockId(2);
    fallback.origin = SelectedBlockOrigin::Source(BlockId::new(3).unwrap());
    for instruction in &mut fallback.instructions {
        instruction.id.0 += 100;
    }
    fallback.terminator = SelectedTerminator::Return {
        instruction: row(150, Kind::ReturnUnit, keys.return_unit, &[]),
        psi_return_edge: EdgeId::new(3).unwrap(),
    };
    function.blocks.push(guarded);
    function.blocks.push(fallback);

    // A cold worker with no deployment or caller guarantees must still
    // discover the probe and limit its implied foundation to the true edge.
    let contracts = native_contracts(environment.target(), function.machine);
    let mut contexts = MachineContexts::new(&contracts, &environment);
    let machine = contexts
        .for_feature(&function, X86FeatureSet::EMPTY, Feature::Avx512f)
        .unwrap();
    assert!(
        machine
            .x86_features_at_block(SelectedBlockId(1))
            .contains(Feature::Avx512f)
    );
    assert!(
        !machine
            .x86_features_at_block(SelectedBlockId(2))
            .contains(Feature::Avx512f)
    );
    promote(&mut function, Feature::Avx512f);
    let has_min = |index: usize, kind| {
        function.blocks[index]
            .instructions
            .iter()
            .any(|row| row.kind == kind)
    };
    let wide = Kind::PackedIntegerBinary512 {
        operation: Binary::MinUnsignedByte,
    };
    assert!(has_min(1, wide));
    assert!(!has_min(2, wide));
    assert!(has_min(2, Kind::PackedMinU8x32Reg));
}

#[test]
fn foundation_pairs_need_no_byte_word_or_existing_zmm() {
    for (kind, operation) in [
        (Kind::PackedAddI32x8Reg, Binary::AddDword),
        (Kind::PackedSubI32x8Reg, Binary::SubDword),
        (Kind::PackedAndNotU8x32Reg, Binary::AndNot),
        (Kind::PackedAndU8x32Reg, Binary::And),
        (Kind::PackedOrU8x32Reg, Binary::Or),
        (Kind::PackedXorU8x32Reg, Binary::Xor),
    ] {
        let original = binary_pair(kind, false);
        let mut function = original.clone();
        promote(&mut function, Feature::Avx2);
        assert_eq!(function, original);
        promote(&mut function, Feature::Avx512f);
        assert_eq!(
            function
                .instructions()
                .filter(|row| row.kind == Kind::PackedIntegerBinary512 { operation })
                .count(),
            1,
            "{kind:?}"
        );
    }
}

#[test]
fn independent_average_quarters_preserve_all_four_results() {
    let mut function = binary_pair(Kind::PackedAvgU8x16Reg, false);
    // Schedule all input extractions before the arithmetic. There is no
    // contiguous extract/average/join pattern left to fold as a YMM pair.
    let rows = &mut function.blocks[0].instructions;
    rows.sort_by_key(|row| {
        matches!(
            row.kind,
            Kind::PackedAvgU8x16Reg
                | Kind::PackedInsertHigh128Of256Reg
                | Kind::PackedStore256 { .. }
        )
    });
    renumber_function(&mut function);
    let results: Vec<_> = function
        .instructions()
        .filter(|row| row.kind == Kind::PackedAvgU8x16Reg)
        .flat_map(|row| row.vreg_defs())
        .collect();
    assert_eq!(results.len(), 4);
    promote(&mut function, Feature::Avx512bw);
    assert_eq!(
        function
            .instructions()
            .filter(|row| row.kind
                == Kind::PackedIntegerBinary512 {
                    operation: Binary::AverageUnsignedByte
                })
            .count(),
        1
    );
    for result in results {
        assert!(function.instructions().any(|row| matches!(
            row.kind,
            Kind::PackedExtractLow128Of256Reg | Kind::PackedExtractHigh128Of256Reg
        ) && row.vreg_defs().next() == Some(result)));
    }
}

#[path = "verify_simd_lowering.rs"]
mod verify;

#[test]
fn late_feature_checks_respect_entry_proofs_after_an_unproved_body() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let function = binary_pair(Kind::PackedMinU8x32Reg, false);
    let contracts = native_contracts(environment.target(), function.machine);
    let mut contexts = MachineContexts::new(&contracts, &environment);
    assert!(
        contexts
            .for_feature(&function, X86FeatureSet::EMPTY, Feature::Avx512f)
            .is_none()
    );
    assert!(
        contexts
            .for_feature(&function, X86FeatureSet::EMPTY, Feature::Sse2)
            .is_some_and(|machine| {
                machine
                    .x86_features_at_block(function.entry_block)
                    .contains(Feature::Sse2)
            })
    );
    let entry = X86FeatureSet::from_feature(Feature::Avx512f);
    let implied = X86FeatureSet::from_feature(Feature::Avx512bw);
    for (features, expected) in [
        (entry, true),
        (X86FeatureSet::EMPTY, false),
        (entry, true),
        (implied, true),
    ] {
        let enabled = contexts
            .for_feature(&function, features, Feature::Avx512f)
            .is_some_and(|machine| {
                machine
                    .x86_features_at_block(function.entry_block)
                    .contains(Feature::Avx512f)
            });
        assert_eq!(enabled, expected);
    }
}

#[test]
fn interleaved_loads_hoist_into_zmm_combine_unless_blocked_by_aliasing_store() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let build = |insert_aliasing_store: bool| {
        let mut rows = Vec::new();
        let mut registers = Vec::new();
        let ptr_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
        let left_in = VirtualRegisterId(0);
        let right_in = VirtualRegisterId(1);
        let out_in = VirtualRegisterId(2);
        for vreg in [left_in, right_in, out_in] {
            registers.push(VirtualRegister {
                id: vreg,
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
                class: ptr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(u64::from(vreg.0) + 1).unwrap(),
                    parameter_index: vreg.0 as usize,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }
        let mut emit =
            |kind, key: Option<RegisterConstraintKey>, inputs: &[VirtualRegisterId], bits| {
                let constraint = environment.constraint(key.unwrap()).unwrap();
                let id = SelectedInstructionId(rows.len() as u32);
                let mut operands = inputs.to_vec();
                let result = VirtualRegisterId(registers.len() as u32);
                if bits != 0 {
                    let mut register = make_vreg(
                        result,
                        constraint.operands[inputs.len()].class,
                        id,
                        inputs.len() as u16,
                    );
                    register.scalar_type =
                        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
                    registers.push(register);
                    operands.push(result);
                }
                rows.push(instruction(id, kind, constraint, &operands));
                result
            };
        let left = emit(Kind::CopyI64, Some(keys.copy_i64), &[left_in], 64);
        let right = emit(Kind::CopyI64, Some(keys.copy_i64), &[right_in], 64);
        let out = emit(Kind::CopyI64, Some(keys.copy_i64), &[out_in], 64);
        let l0 = emit(
            Kind::PackedLoad256 { byte_offset: 0 },
            keys.packed_load_256,
            &[left],
            256,
        );
        let r0 = emit(
            Kind::PackedLoad256 { byte_offset: 0 },
            keys.packed_load_256,
            &[right],
            256,
        );
        let sum0 = emit(
            Kind::PackedAddU8x32Reg,
            keys.packed_add_f32x8_reg,
            &[l0, r0],
            256,
        );
        if insert_aliasing_store {
            emit(
                Kind::PackedStore256 { byte_offset: 0 },
                keys.packed_store_256,
                &[out, sum0],
                0,
            );
        }
        let l1 = emit(
            Kind::PackedLoad256 { byte_offset: 32 },
            keys.packed_load_256,
            &[left],
            256,
        );
        let r1 = emit(
            Kind::PackedLoad256 { byte_offset: 32 },
            keys.packed_load_256,
            &[right],
            256,
        );
        let sum1 = emit(
            Kind::PackedAddU8x32Reg,
            keys.packed_add_f32x8_reg,
            &[l1, r1],
            256,
        );
        let wide = emit(
            Kind::PackedInsertHigh256Of512Reg,
            keys.packed_insert_high_256_of_512_reg,
            &[sum0, sum1],
            512,
        );
        emit(
            Kind::PackedStore512 { byte_offset: 0 },
            keys.packed_store_512,
            &[out, wide],
            0,
        );
        let end = SelectedInstructionId(rows.len() as u32);
        base_function(Vec::new(), registers, rows, end, keys.return_unit)
    };

    let mut clean = build(false);
    promote(&mut clean, Feature::Avx512bw);
    assert_eq!(
        clean
            .instructions()
            .filter(|row| row.kind
                == Kind::PackedIntegerBinary512 {
                    operation: Binary::AddByte,
                })
            .count(),
        1
    );
    assert!(
        !clean
            .instructions()
            .any(|row| row.kind == Kind::PackedAddU8x32Reg)
    );

    let mut aliasing = build(true);
    let before = aliasing.clone();
    promote(&mut aliasing, Feature::Avx512bw);
    assert_eq!(aliasing, before);
}

#[test]
fn interleaved_average_trees_fold_into_zmm_and_retire_extracts() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let mut rows = Vec::new();
    let mut registers = Vec::new();
    let ptr_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    for idx in 0..3u32 {
        registers.push(VirtualRegister {
            id: VirtualRegisterId(idx),
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
            class: ptr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(u64::from(idx) + 1).unwrap(),
                parameter_index: idx as usize,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }
    let mut emit =
        |kind, key: Option<RegisterConstraintKey>, inputs: &[VirtualRegisterId], bits| {
            let constraint = environment.constraint(key.unwrap()).unwrap();
            let id = SelectedInstructionId(rows.len() as u32);
            let mut operands = inputs.to_vec();
            let result = VirtualRegisterId(registers.len() as u32);
            if bits != 0 {
                let mut register = make_vreg(
                    result,
                    constraint.operands[inputs.len()].class,
                    id,
                    inputs.len() as u16,
                );
                register.scalar_type =
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
                registers.push(register);
                operands.push(result);
            }
            rows.push(instruction(id, kind, constraint, &operands));
            result
        };
    let left = emit(
        Kind::CopyI64,
        Some(keys.copy_i64),
        &[VirtualRegisterId(0)],
        64,
    );
    let right = emit(
        Kind::CopyI64,
        Some(keys.copy_i64),
        &[VirtualRegisterId(1)],
        64,
    );
    let out = emit(
        Kind::CopyI64,
        Some(keys.copy_i64),
        &[VirtualRegisterId(2)],
        64,
    );
    let mut halves = [VirtualRegisterId(0); 2];
    for (half_index, byte_offset) in [0u32, 32u32].into_iter().enumerate() {
        let l = emit(
            Kind::PackedLoad256 { byte_offset },
            keys.packed_load_256,
            &[left],
            256,
        );
        let r = emit(
            Kind::PackedLoad256 { byte_offset },
            keys.packed_load_256,
            &[right],
            256,
        );
        let ll = emit(
            Kind::PackedExtractLow128Of256Reg,
            keys.packed_extract_128_of_256_reg,
            &[l],
            128,
        );
        let rl = emit(
            Kind::PackedExtractLow128Of256Reg,
            keys.packed_extract_128_of_256_reg,
            &[r],
            128,
        );
        let lo = emit(
            Kind::PackedAvgU8x16Reg,
            keys.packed_avg_u8x16_reg,
            &[ll, rl],
            128,
        );
        let lh = emit(
            Kind::PackedExtractHigh128Of256Reg,
            keys.packed_extract_128_of_256_reg,
            &[l],
            128,
        );
        let rh = emit(
            Kind::PackedExtractHigh128Of256Reg,
            keys.packed_extract_128_of_256_reg,
            &[r],
            128,
        );
        let hi = emit(
            Kind::PackedAvgU8x16Reg,
            keys.packed_avg_u8x16_reg,
            &[lh, rh],
            128,
        );
        halves[half_index] = emit(
            Kind::PackedInsertHigh128Of256Reg,
            keys.packed_insert_high_128_of_256_reg,
            &[lo, hi],
            256,
        );
    }
    let wide = emit(
        Kind::PackedInsertHigh256Of512Reg,
        keys.packed_insert_high_256_of_512_reg,
        &halves,
        512,
    );
    emit(
        Kind::PackedStore512 { byte_offset: 0 },
        keys.packed_store_512,
        &[out, wide],
        0,
    );
    let end = SelectedInstructionId(rows.len() as u32);
    let mut function = base_function(Vec::new(), registers, rows, end, keys.return_unit);
    promote(&mut function, Feature::Avx512bw);
    assert_eq!(
        function
            .instructions()
            .filter(|row| row.kind
                == Kind::PackedIntegerBinary512 {
                    operation: Binary::AverageUnsignedByte,
                })
            .count(),
        1
    );
    assert!(
        !function
            .instructions()
            .any(|row| row.kind == Kind::PackedAvgU8x16Reg)
    );
    assert!(!function.instructions().any(|row| matches!(
        row.kind,
        Kind::PackedExtractLow128Of256Reg | Kind::PackedExtractHigh128Of256Reg
    )));
}
