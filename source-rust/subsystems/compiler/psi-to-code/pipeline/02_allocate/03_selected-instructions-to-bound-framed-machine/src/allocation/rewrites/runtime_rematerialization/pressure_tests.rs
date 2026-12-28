// Real x86-64 GPR exhaustion, including an offset used between a comparison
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
    BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId, WorkScheduleIdentity,
};
use std::sync::Arc;
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

fn pressure_program(
    environment: &ValidatedTargetRegisterEnvironment,
    kind: Kind,
    key: register_model::RegisterConstraintKey,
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
    // All 15 GPRs are occupied by the pointer and 14 loads. Only the
    // derived value can be rebuilt without performing a memory access.
    emit(kind, key, &[0, 1]);
    for register in 2..=15 {
        emit(
            Kind::Load64 {
                byte_offset: register * 8,
            },
            keys.load64.unwrap(),
            &[0, register],
        );
    }
    for register in 2..=15 {
        emit(Kind::CompareI64Zero, keys.compare_i64_zero, &[register]);
    }
    emit(
        Kind::Store {
            byte_offset: 0,
            byte_size: 8,
        },
        keys.store.unwrap(),
        &[0, 1],
    );
    emit(
        Kind::MaterializeBooleanEqual,
        keys.materialize_boolean,
        &[16],
    );
    emit(
        Kind::Store {
            byte_offset: 8,
            byte_size: 8,
        },
        keys.store.unwrap(),
        &[0, 16],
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
    let liveness = analyze_liveness(selected).unwrap();
    let ranges = analyze_live_ranges(selected, &liveness).unwrap();
    let body = &selected.plan.functions[0];
    let victim = VirtualRegisterId(1);
    let index = BatchFunctionIndex::with_function(&ranges.plan().functions[0], Some(body));
    let domain = FailedDomain::in_function(0, &ranges.plan().functions[0], Some(&index), victim);
    let mut roster = FunctionRoster::with_function(
        0,
        super::super::candidates(&selected.plan, 0),
        Some(body),
        environment.target().architecture,
    );
    admissible_rematerialization(
        Some(&domain),
        RewriteScope::FailedDomain,
        &mut roster,
        selected,
        environment,
        budget(),
        &mut None,
    )
    .unwrap()
    .map(|(candidate, rewrite)| {
        assert_eq!(candidate, (0, victim));
        rewrite
    })
}

#[test]
fn x86_rebuilding_an_offset_avoids_a_spill_and_preserves_live_flags() {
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
    ] {
        let selected = pressure_program(&environment, kind, key);
        let dominance = BlockDominance::of_function(0, &selected.plan.functions[0]).unwrap();
        let spill = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(1),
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
        // can be a load interfering with the offset. Let it pick the victim.
        let recovered = recover(selected);
        let function = &recovered.function;
        verify_function_register_homes(function, &recovered.ranges, &recovered.homes, &environment)
            .unwrap();
        assert!(
            recovered
                .recorded
                .contains(&PostAllocationSelectedTransformation::RuntimeRematerialization)
        );
        assert!(function.local_storage_slots.is_empty());
        assert_eq!(crate::spill_cost::candidate_bytes(function), Some(0));
        let instructions = &function.blocks[0].instructions;
        let [.., compare, copy, store, flags, output] = instructions.as_slice() else {
            unreachable!()
        };
        assert_eq!(compare.kind, Kind::CompareI64Zero);
        assert_eq!(copy.kind, kind);
        assert!(copy.clobbers.is_empty() && copy.implicit_defs.is_empty());
        assert_eq!(copy.operands[0].virtual_register, VirtualRegisterId(0));
        assert_eq!(
            copy.operands[1].virtual_register,
            store.operands[1].virtual_register
        );
        assert_eq!(flags.kind, Kind::MaterializeBooleanEqual);
        assert_eq!(
            flags.operands[0].virtual_register,
            output.operands[1].virtual_register
        );
    }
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
        );
        // Make the first loaded word the base. Its final read stays after
        // the derived store, even in the invalid order and overwrite cases.
        let body = &mut Arc::make_mut(&mut selected.plan).functions[0];
        let instructions = &mut body.blocks[0].instructions;
        let input = VirtualRegisterId(2);
        instructions[0].operands[0].virtual_register = input;
        instructions.last_mut().unwrap().operands[0].virtual_register = input;
        if defined_first {
            instructions.swap(0, 1);
        }
        if overwrite {
            instructions[15] = crate::allocation::rewrites::instruction(
                SelectedInstructionId(15),
                Kind::Load64 { byte_offset: 128 },
                environment.constraint(keys.load64.unwrap()).unwrap(),
                &[VirtualRegisterId(0), input],
            );
        }
        let liveness = analyze_liveness(&selected).unwrap();
        let ranges = analyze_live_ranges(&selected, &liveness).unwrap();
        let function = &selected.plan.functions[0];
        let dominance = BlockDominance::of_function(0, function).unwrap();
        assert_eq!(
            offset_base_is_live(
                function,
                &ranges.plan().functions[0],
                VirtualRegisterId(1),
                &dominance
            ),
            defined_first && !overwrite
        );
    }
}

#[test]
fn x86_offset_cannot_extend_a_dead_base_into_a_successor() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    for base_live in [false, true] {
        let mut selected = pressure_program(
            &environment,
            Kind::AddressOffset { byte_offset: 24 },
            keys.address_offset.unwrap(),
        );
        let blocks = &mut Arc::make_mut(&mut selected.plan).functions[0].blocks;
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
        let mut instructions = vec![crate::allocation::rewrites::instruction(
            SelectedInstructionId(51),
            Kind::CompareI64Zero,
            environment.constraint(keys.compare_i64_zero).unwrap(),
            &[VirtualRegisterId(1)],
        )];
        if base_live {
            instructions.push(crate::allocation::rewrites::instruction(
                SelectedInstructionId(52),
                Kind::CompareI64Zero,
                environment.constraint(keys.compare_i64_zero).unwrap(),
                &[VirtualRegisterId(0)],
            ));
        }
        blocks.push(SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(target),
            instructions,
            terminator: exit,
        });
        let liveness = analyze_liveness(&selected).unwrap();
        let ranges = analyze_live_ranges(&selected, &liveness).unwrap();
        let function = &selected.plan.functions[0];
        let dominance = BlockDominance::of_function(0, function).unwrap();
        assert_eq!(
            offset_base_is_live(
                function,
                &ranges.plan().functions[0],
                VirtualRegisterId(1),
                &dominance
            ),
            base_live
        );
        if !base_live {
            assert!(try_rebuild(&selected, &environment).is_none());
        }
    }
}
