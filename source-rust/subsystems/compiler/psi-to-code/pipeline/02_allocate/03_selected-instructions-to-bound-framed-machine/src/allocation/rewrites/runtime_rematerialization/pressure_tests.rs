// Real x86-64 GPR exhaustion with a derived value used between a comparison
// and a consumer of its flags.
use super::*;
use crate::allocation::analyses::{
    analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
    materialize_allocator_availability,
};
use crate::allocation::home_assignment::compute::compute_function;
use crate::allocation::{spill_selected_runtime_value, verify_function_register_homes};
use optimization_core::OptimizationUnitIdentity;
use register_environment::{
    ValidatedTargetRegisterEnvironment, baseline_target_register_environment,
};
use register_homes::AllocatorAvailabilityPolicy;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
    SelectedFunctionContracts, SelectedInstructionId, SelectedInstructionKind as Kind,
    SelectedProgram, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, VirtualRegister,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, ValueId,
    WorkScheduleIdentity,
};
use std::sync::Arc;
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

fn pressure_program(
    environment: &ValidatedTargetRegisterEnvironment,
    kind: Kind,
    key: register_model::RegisterConstraintKey,
    last_load: u32,
) -> SelectedProgram {
    let keys = environment.selected_keys();
    let class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let base = VirtualRegister {
        id: VirtualRegisterId(0),
        class,
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(1).unwrap(),
            parameter_index: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mut registers = vec![base.clone()];
    let mut instructions = Vec::new();
    let mut emit = |kind, key, operands: &[u32]| {
        let row = environment.constraint(key).unwrap();
        let id = SelectedInstructionId(instructions.len() as u32);
        let operands = operands
            .iter()
            .copied()
            .map(VirtualRegisterId)
            .collect::<Vec<_>>();
        instructions.push(crate::allocation::rewrites::instruction(
            id, kind, row, &operands,
        ));
        if let Some(output) = row
            .operands
            .last()
            .filter(|operand| operand.access == register_model::RegisterOperandAccess::Def)
        {
            let destination = operands[output.operand as usize];
            assert_eq!(registers.len(), destination.0 as usize);
            registers.push(VirtualRegister {
                id: destination,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: id,
                    source_value: ValueId::new(u64::from(destination.0) + 1).unwrap(),
                },
                ..base.clone()
            });
        }
    };
    // At full pressure the pointer and 14 loads occupy all 15 GPRs.
    // Only v2 can be rebuilt without a memory access. v1 is the second
    // input, when needed, and stays live through the final store.
    emit(
        Kind::Load64 { byte_offset: 8 },
        keys.load64.unwrap(),
        &[0, 1],
    );
    if environment.constraint(key).unwrap().operands.len() == 3 {
        emit(kind, key, &[0, 1, 2]);
    } else {
        emit(kind, key, &[0, 2]);
    }
    for register in 3..=last_load {
        emit(
            Kind::Load64 {
                byte_offset: register * 8,
            },
            keys.load64.unwrap(),
            &[0, register],
        );
    }
    for register in 3..=last_load {
        emit(Kind::CompareI64Zero, keys.compare_i64_zero, &[register]);
    }
    // The last read of v0 is in the derived value's own consumer.
    emit(
        Kind::Store {
            byte_offset: 0,
            byte_size: 8,
        },
        keys.store.unwrap(),
        &[0, 2],
    );
    emit(
        Kind::MaterializeBooleanEqual,
        keys.materialize_boolean,
        &[last_load + 1],
    );
    emit(
        Kind::Store {
            byte_offset: 8,
            byte_size: 8,
        },
        keys.store.unwrap(),
        &[1, last_load + 1],
    );
    let machine = MachineId::new(1).unwrap();
    let terminator = crate::allocation::rewrites::instruction(
        SelectedInstructionId(instructions.len() as u32),
        Kind::ReturnUnit,
        environment.constraint(keys.return_unit).unwrap(),
        &[],
    );
    let function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine,
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: vec![],
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                instruction: terminator,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };
    let work_schedule = WorkScheduleIdentity::new(1).unwrap();
    SelectedProgram {
        plan: Arc::new(SelectedInstructionPlan {
            contracts: Default::default(),
            psi: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes([7; 32]),
            },
            work_schedule,
            target: environment.target(),
            entry: machine,
            functions: vec![function].into(),
        }),
        optimization_unit: OptimizationUnitIdentity::from_bytes([3; 32]),
        work_schedule,
    }
}

fn budget() -> OptimizationWorkBudget {
    OptimizationWorkBudget::new(1 << 20, 1 << 20, 1 << 30, 1 << 20, 1 << 20).unwrap()
}

fn try_rebuild(
    selected: &SelectedProgram,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Option<ValidatedRuntimeRematerialization> {
    let dominance = BlockDominance::of_function(0, &selected.plan.functions[0]).unwrap();
    rematerialize_selected_runtime_value(
        selected,
        0,
        VirtualRegisterId(2),
        environment,
        budget(),
        &dominance,
    )
    .ok()
}

#[test]
fn x86_rebuilding_scalar_values_avoids_spills_and_preserves_live_flags() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let constraints = environment.allocation_constraint_keys();
    let availability = materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &constraints,
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap();
    let recover = |selected: SelectedProgram| {
        let mut pressure = Vec::new();
        let liveness = analyze_liveness(&selected).unwrap();
        let ranges = analyze_live_ranges(&selected, &liveness).unwrap();
        let legality = analyze_allocation_legality(
            &ranges,
            &availability,
            environment.identity(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &constraints,
        )
        .unwrap();
        let failure = compute_function(
            0,
            &legality.plan().functions[0],
            &ranges.plan().functions[0],
            Some(&selected.plan.functions[0]),
            environment.physical(),
            Some(&mut pressure),
        )
        .unwrap_err();
        assert!(matches!(
            failure,
            crate::allocation::RegisterHomeError::NoCompatibleHome { .. }
        ));
        pressure.reverse();
        assert_eq!(pressure.pop(), Some(failure.clone()));
        let facts = UnsealedRecoveryFacts::from_validated(&liveness, &ranges, &legality);
        recover_single_function(SingleFunctionRecoveryInput {
            function_index: 0,
            initial_program: selected,
            initial_facts: facts,
            initial_failure: failure,
            pending_pressure: pressure,
            environment: &environment,
            availability: &availability,
            budget: budget(),
        })
        .unwrap()
    };
    for (kind, key) in [
        (
            Kind::AddressOffset { byte_offset: 24 },
            keys.address_offset.unwrap(),
        ),
        (
            Kind::WrappingAddI64Immediate { offset: -8 },
            keys.add_i64_immediate,
        ),
        (
            Kind::WrappingSubtractI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::unsigned(8),
            },
            keys.subtract_i64_immediate,
        ),
        (Kind::ByteViewAddress, keys.add_i64),
        (Kind::WrappingAddI64, keys.add_i64),
        (Kind::AddShiftedLeftI64 { shift: 1 }, keys.add_i64),
        (Kind::AddShiftedLeftI64 { shift: 2 }, keys.add_i64),
        (Kind::AddShiftedLeftI64 { shift: 3 }, keys.add_i64),
        (Kind::ZeroExtendU8, keys.copy_i64),
        (Kind::ZeroExtendU16, keys.copy_i64),
        (Kind::ZeroExtendU32, keys.copy_i64),
        (Kind::SignExtendI8, keys.copy_i64),
        (Kind::SignExtendI16, keys.copy_i64),
        (Kind::SignExtendI32, keys.copy_i64),
    ] {
        let selected = pressure_program(&environment, kind, key, 15);
        let dominance = BlockDominance::of_function(0, &selected.plan.functions[0]).unwrap();
        let spill = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(2),
            &environment,
            budget(),
            &dominance,
        )
        .unwrap();
        assert_eq!(
            spill.transformed().functions[0].local_storage_slots.len(),
            1
        );
        assert_eq!(
            crate::spill_cost::candidate_bytes(&spill.transformed().functions[0]),
            Some(16)
        );
        // Give recovery the allocator's actual failed register, which
        // can be a load interfering with v2. Let it pick the victim.
        let recovered = recover(selected);
        let function = &recovered.function;
        verify_function_register_homes(function, &recovered.ranges, &recovered.homes, &environment)
            .unwrap();
        assert!(
            recovered
                .recorded
                .contains(&PostAllocationSelectedTransformation::RuntimeRematerialization),
            "{kind:?}"
        );
        assert!(function.local_storage_slots.is_empty(), "{kind:?}");
        assert_eq!(
            crate::spill_cost::candidate_bytes(function),
            Some(0),
            "{kind:?}"
        );
        let instructions = &function.blocks[0].instructions;
        let [.., compare, copy, store, flags, output] = instructions.as_slice() else {
            unreachable!()
        };
        assert_eq!(compare.kind, Kind::CompareI64Zero);
        assert!(!compare.implicit_defs.is_empty());
        assert_eq!(compare.implicit_defs, flags.implicit_uses);
        assert_eq!(copy.kind, kind);
        assert_eq!(copy.constraint, key);
        assert!(copy.clobbers.is_empty() && copy.implicit_defs.is_empty());
        assert!(store.clobbers.is_empty() && store.implicit_defs.is_empty());
        assert_eq!(store.operands[0].virtual_register, VirtualRegisterId(0));
        if key == keys.add_i64 {
            assert!(
                copy.vreg_uses()
                    .eq([VirtualRegisterId(0), VirtualRegisterId(1)])
            );
        } else {
            assert!(copy.vreg_uses().eq([VirtualRegisterId(0)]));
        }
        assert!(copy.vreg_defs().eq([store.operands[1].virtual_register]));
        assert_eq!(flags.kind, Kind::MaterializeBooleanEqual);
        assert_eq!(output.operands[0].virtual_register, VirtualRegisterId(1));
        assert_eq!(
            flags.operands[0].virtual_register,
            output.operands[1].virtual_register
        );
    }
}

#[test]
fn remat_tier_admits_cheap_register_alu_only_where_flags_are_dead() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    for (kind, key, eligible) in [
        (Kind::BitwiseOrI64, keys.subtract_i64, true),
        (
            Kind::ShiftLeftI64Immediate { shift: 1 },
            keys.extend_integer_word,
            true,
        ),
        (Kind::WrappingMultiplyI64, keys.multiply_i64, false),
    ] {
        let mut selected = pressure_program(&environment, kind, key, 3);
        assert_eq!(
            rematerializable_kind(
                &selected.plan.functions[0],
                environment.target().architecture,
                VirtualRegisterId(2),
                None,
            )
            .is_some(),
            eligible,
            "{kind:?}"
        );
        assert!(try_rebuild(&selected, &environment).is_none(), "{kind:?}");

        // Move the derived store before the compare so its copy can
        // clobber flags without destroying the comparison result.
        let block = &mut Arc::make_mut(&mut selected.plan).functions[0].blocks[0];
        block.instructions.swap(3, 4);
        let rebuilt = try_rebuild(&selected, &environment);
        assert_eq!(rebuilt.is_some(), eligible, "{kind:?}");
        if let Some(rebuilt) = rebuilt {
            let instructions = &rebuilt.transformed().functions[0].blocks[0].instructions;
            let copy = &instructions[3];
            assert_eq!(copy.kind, kind);
            assert_eq!(copy.clobbers, instructions[5].implicit_defs);
            assert!(copy.vreg_uses().eq(instructions[1].vreg_uses()));
            assert!(
                copy.vreg_defs()
                    .eq([instructions[4].operands[1].virtual_register])
            );
        }
    }
}

#[test]
fn packed_recomputation_uses_the_tier_even_when_two_kinds_share_a_constraint() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let key = keys.packed_add_f32x8_reg.unwrap();
    for (kind, eligible) in [
        (Kind::PackedAddI16x16Reg, true),
        (Kind::PackedMulI16x16Reg, false),
    ] {
        let mut selected = pressure_program(&environment, kind, key, 3);
        let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
        for register in &mut Arc::make_mut(&mut function.contracts).virtual_registers[1..=2] {
            register.class = environment.constraint(key).unwrap().operands[0].class;
            register.scalar_type =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).unwrap());
        }
        // Load v1, compute v2 from two reads of v1 and store both vectors
        // so that the input remains live through the derived store.
        let instructions = &mut function.blocks[0].instructions;
        instructions[0] = crate::allocation::rewrites::instruction(
            instructions[0].id,
            Kind::PackedLoad256 { byte_offset: 0 },
            environment
                .constraint(keys.packed_load_256.unwrap())
                .unwrap(),
            &[VirtualRegisterId(0), VirtualRegisterId(1)],
        );
        instructions[1].operands[0].virtual_register = VirtualRegisterId(1);
        for (position, value, byte_offset) in [(4, 2, 32), (6, 1, 64)] {
            instructions[position] = crate::allocation::rewrites::instruction(
                instructions[position].id,
                Kind::PackedStore256 { byte_offset },
                environment
                    .constraint(keys.packed_store_256.unwrap())
                    .unwrap(),
                &[VirtualRegisterId(0), VirtualRegisterId(value)],
            );
        }
        let rebuilt = try_rebuild(&selected, &environment);
        assert_eq!(rebuilt.is_some(), eligible, "{kind:?}");
        if let Some(rebuilt) = rebuilt {
            let copy = &rebuilt.transformed().functions[0].blocks[0].instructions[4];
            assert_eq!(copy.kind, kind);
            assert!(copy.vreg_uses().eq([VirtualRegisterId(1); 2]));
        }
    }
}

#[test]
fn x86_scaled_address_requires_both_inputs_live_through_the_store() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let key = environment.selected_keys().add_i64;
    for (base_live, index_live) in [(true, true), (false, true), (true, false)] {
        let mut selected =
            pressure_program(&environment, Kind::AddShiftedLeftI64 { shift: 2 }, key, 3);
        let body = &mut Arc::make_mut(&mut selected.plan).functions[0];
        let [.., store, flags, output] = body.blocks[0].instructions.as_mut_slice() else {
            unreachable!()
        };
        assert_eq!(flags.kind, Kind::MaterializeBooleanEqual);
        if !base_live {
            store.operands[0].virtual_register = VirtualRegisterId(1);
        }
        if !index_live {
            output.operands[0].virtual_register = VirtualRegisterId(0);
        }
        assert_eq!(
            try_rebuild(&selected, &environment).is_some(),
            base_live && index_live
        );
    }
}

#[test]
fn x86_scaled_scratch_reuses_a_single_copy_for_repeated_reads() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let kind = Kind::AddShiftedLeftI64 { shift: 3 };
    let mut selected = pressure_program(&environment, kind, environment.selected_keys().add_i64, 3);
    let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
    let [_, address, _, _, store, ..] = function.blocks[0].instructions.as_mut_slice() else {
        unreachable!()
    };
    // Both address operands name the same input. The store then reads the
    // resulting scratch register as both its address and its payload.
    address.operands[0].virtual_register = VirtualRegisterId(1);
    store.operands[0].virtual_register = VirtualRegisterId(2);
    Arc::make_mut(&mut function.contracts).virtual_registers[2].origin =
        VirtualRegisterOrigin::InstructionScratch {
            instruction: address.id,
            operand: 2,
        };
    let rebuilt = try_rebuild(&selected, &environment).unwrap();
    let function = &rebuilt.transformed().functions[0];
    let [.., compare, copy, store, _, _] = function.blocks[0].instructions.as_slice() else {
        unreachable!()
    };
    assert_eq!(compare.kind, Kind::CompareI64Zero);
    assert_eq!(copy.kind, kind);
    assert!(copy.vreg_uses().eq([VirtualRegisterId(1); 2]));
    let result = copy.operands[2].virtual_register;
    assert!(store.vreg_uses().eq([result; 2]));
    assert_eq!(
        function.virtual_register(result).unwrap().origin,
        VirtualRegisterOrigin::InstructionScratch {
            instruction: copy.id,
            operand: 2,
        }
    );
    // Retrying the adjacent copy cannot shorten the live range any further.
    let dominance = BlockDominance::of_function(0, function).unwrap();
    assert!(
        rematerialize_selected_runtime_value(
            &rebuilt,
            0,
            result,
            &environment,
            budget(),
            &dominance
        )
        .is_err()
    );
}

#[test]
fn x86_scalar_input_can_stay_live_in_the_return_register() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let mut selected = pressure_program(&environment, Kind::ZeroExtendU32, keys.copy_i64, 3);
    let block = &mut Arc::make_mut(&mut selected.plan).functions[0].blocks[0];
    let [.., store, _, _] = block.instructions.as_mut_slice() else {
        unreachable!()
    };
    store.operands[0].virtual_register = VirtualRegisterId(1);
    let SelectedTerminator::Return { instruction, .. } = &mut block.terminator else {
        unreachable!()
    };
    *instruction = crate::allocation::rewrites::instruction(
        instruction.id,
        Kind::ReturnScalar,
        environment.constraint(keys.return_i64).unwrap(),
        &[VirtualRegisterId(0)],
    );
    let rebuilt = try_rebuild(&selected, &environment).unwrap();
    let [.., copy, _, _, _] = rebuilt.transformed().functions[0].blocks[0]
        .instructions
        .as_slice()
    else {
        unreachable!()
    };
    assert_eq!(copy.kind, Kind::ZeroExtendU32);
    assert!(copy.vreg_uses().eq([VirtualRegisterId(0)]));
}

#[test]
fn x86_scalar_rebuild_rejects_bad_encodings_and_flag_clobbers() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    for (kind, key) in [
        (
            Kind::AddressOffset {
                byte_offset: 1 << 31,
            },
            keys.address_offset.unwrap(),
        ),
        (Kind::AddShiftedLeftI64 { shift: 0 }, keys.add_i64),
        (Kind::AddShiftedLeftI64 { shift: 4 }, keys.add_i64),
        (
            Kind::ShiftLeftI64Immediate { shift: 1 },
            keys.extend_integer_word,
        ),
        (
            Kind::WrappingSubtractI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::Unsigned(1 << 32),
                )
                .expect("selected immediate fits 64 bits"),
            },
            keys.subtract_i64_immediate,
        ),
    ] {
        let selected = pressure_program(&environment, kind, key, 3);
        assert!(try_rebuild(&selected, &environment).is_none(), "{kind:?}");
    }
    let mut selected = pressure_program(&environment, Kind::SignExtendI16, keys.copy_i64, 3);
    assert!(try_rebuild(&selected, &environment).is_some());
    let body = &mut Arc::make_mut(&mut selected.plan).functions[0];
    let [_, extension, _, compare, ..] = body.blocks[0].instructions.as_mut_slice() else {
        unreachable!()
    };
    extension.clobbers = compare.implicit_defs;
    assert!(try_rebuild(&selected, &environment).is_none());
}

#[test]
fn x86_offset_requires_a_single_dominating_input() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    for (defined_first, overwrite) in [(true, false), (true, true), (false, false)] {
        let mut selected = pressure_program(
            &environment,
            Kind::AddressOffset { byte_offset: 24 },
            keys.address_offset.unwrap(),
            4,
        );
        // Make the first loaded word the base. Its final read stays after
        // the derived store, even in the invalid order and overwrite cases.
        let body = &mut Arc::make_mut(&mut selected.plan).functions[0];
        let instructions = &mut body.blocks[0].instructions;
        let input = VirtualRegisterId(1);
        instructions[1].operands[0].virtual_register = input;
        if !defined_first {
            instructions.swap(0, 1);
        }
        if overwrite {
            instructions[4] = crate::allocation::rewrites::instruction(
                SelectedInstructionId(4),
                Kind::Load64 { byte_offset: 128 },
                environment.constraint(keys.load64.unwrap()).unwrap(),
                &[VirtualRegisterId(0), input],
            );
        }
        assert_eq!(
            try_rebuild(&selected, &environment).is_some(),
            defined_first && !overwrite
        );
    }
}

#[test]
fn x86_offset_requires_a_dominating_base_live_in_every_use_block() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    for (base_live, dominates) in [(true, true), (false, true), (true, false)] {
        let mut selected = pressure_program(
            &environment,
            Kind::AddressOffset { byte_offset: 24 },
            keys.address_offset.unwrap(),
            3,
        );
        let blocks = &mut Arc::make_mut(&mut selected.plan).functions[0].blocks;
        let base = VirtualRegisterId(1);
        blocks[0].instructions[1].operands[0].virtual_register = base;
        let target = BlockId::new(2).unwrap();
        let exit = std::mem::replace(
            &mut blocks[0].terminator,
            SelectedTerminator::Jump {
                instruction: crate::allocation::rewrites::instruction(
                    SelectedInstructionId(50),
                    Kind::Jump,
                    environment.constraint(keys.jump).unwrap(),
                    &[],
                ),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: target,
                    bindings: vec![],
                    structural_bindings: vec![],
                    structural_case: None,
                    work: vec![],
                },
            },
        );
        let mut instructions = Vec::new();
        if !dominates {
            // The load still precedes the successor's use, but it no longer
            // dominates the original address computation in the entry block.
            instructions.push(std::mem::replace(
                &mut blocks[0].instructions[0],
                crate::allocation::rewrites::instruction(
                    SelectedInstructionId(53),
                    Kind::CompareI64Zero,
                    environment.constraint(keys.compare_i64_zero).unwrap(),
                    &[VirtualRegisterId(0)],
                ),
            ));
        }
        instructions.push(crate::allocation::rewrites::instruction(
            SelectedInstructionId(51),
            Kind::CompareI64Zero,
            environment.constraint(keys.compare_i64_zero).unwrap(),
            &[VirtualRegisterId(2)],
        ));
        if base_live {
            instructions.push(crate::allocation::rewrites::instruction(
                SelectedInstructionId(52),
                Kind::CompareI64Zero,
                environment.constraint(keys.compare_i64_zero).unwrap(),
                &[base],
            ));
        }
        blocks.push(SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(target),
            instructions,
            terminator: exit,
        });
        let rebuilt = try_rebuild(&selected, &environment);
        assert_eq!(rebuilt.is_some(), base_live && dominates);
        if let Some(rebuilt) = rebuilt {
            let successor = &rebuilt.transformed().functions[0].blocks[1];
            let [copy, consumer, _] = successor.instructions.as_slice() else {
                panic!("expected one offset copy in the successor")
            };
            assert_eq!(copy.kind, Kind::AddressOffset { byte_offset: 24 });
            assert!(copy.vreg_uses().eq([base]));
            assert!(copy.vreg_defs().eq([consumer.operands[0].virtual_register]));
        }
    }
}
