// Tests work-budget scaling and strict `ProgressMeasure` descent for pre-allocation
// stored-load forwarding candidates.

use super::*;
use crate::selected_rewrites::test_support::caller_and_callee;
use register_environment::baseline_target_register_environment;
use selected_instruction_analyses::rewriting::instruction;
use selected_instructions::{
    SelectedInstructionId, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedProgram, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{MachineId, OperationId, PlaceId, ValueId};
use std::sync::Arc;

#[test]
fn forwarding_budget_follows_the_load_in_a_large_program() {
    let env = baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let fixture = caller_and_callee(&env);
    let mut function = fixture.caller;
    let keys = env.selected_keys();
    let input = VirtualRegisterId(0);
    let result = VirtualRegisterId(1);
    let store = SelectedInstructionId(0);
    let load = SelectedInstructionId(1);
    function.virtual_registers[1].origin = VirtualRegisterOrigin::InstructionResult {
        instruction: load,
        source_value: ValueId::new(2).unwrap(),
    };
    function.blocks[0].instructions = vec![
        instruction(
            store,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            env.constraint(keys.store.unwrap()).unwrap(),
            &[input, input],
        ),
        instruction(
            load,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            env.constraint(keys.load64.unwrap()).unwrap(),
            &[input, result],
        ),
    ];
    let access = |instruction, role| SelectedMemoryAccess {
        instruction,
        role,
        origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(10).unwrap()),
        place: PlaceId::new(1).unwrap(),
        byte_offset: 8,
        byte_count: 8,
    };
    function.calls.clear();
    function.memory_accesses = vec![
        access(store, SelectedMemoryAccessRole::WritePlace),
        access(load, SelectedMemoryAccessRole::ReadPlace),
    ];
    let attempt_at = |function: &SelectedFunction, others: u64, steps, block_index, position| {
        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = env.target();
        plan.entry = function.machine;
        let mut functions = vec![function.clone()];
        for other_index in 0..others {
            let mut other = fixture.callee.clone();
            other.machine = MachineId::new(other_index + 2).unwrap();
            functions.push(other);
        }
        plan.functions = functions.into();
        let program = SelectedProgram {
            work_schedule: plan.work_schedule,
            plan: Arc::new(plan),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([1; 32]),
        };
        stored_load_forwarding_candidate(
            SelectedProgramRef::new(&program),
            CandidateSite {
                function_index: 0,
                block_index,
                position: CandidatePosition::Body(position),
            },
            &mut PreAllocationAdmissionContext::new(
                &env,
                OptimizationWorkBudget::new(1, 1, steps, 1, 1).unwrap(),
            ),
        )
    };
    let attempt =
        |function: &SelectedFunction, others, steps| attempt_at(function, others, steps, 0, 1);
    let mut successor = function.clone();
    let read = successor.blocks[0].instructions.pop().unwrap();
    successor.blocks[1].instructions = vec![read];
    let CandidateAttempt::Applied { transformation, .. } =
        attempt_at(&successor, 0, 64_000_000, 1, 0).unwrap()
    else {
        panic!("expected forwarding across the jump");
    };
    let copy = &transformation.transformed().functions[0].blocks[1].instructions[0];
    assert_eq!(copy.kind, SelectedInstructionKind::CopyI64);
    assert_eq!(copy.operands[0].virtual_register, input);
    successor.memory_accesses[0].role = SelectedMemoryAccessRole::WriteBacking;
    assert!(matches!(
        attempt_at(&successor, 0, 64_000_000, 1, 0).unwrap(),
        CandidateAttempt::Clean { declined: 1, .. }
    ));
    let applied = |function: &SelectedFunction, others, steps| {
        let CandidateAttempt::Applied {
            transformation,
            validation_steps,
            ..
        } = attempt(function, others, steps).unwrap_or_else(|error| {
            panic!("{others} unrelated functions, {steps} validation steps: {error:?}")
        })
        else {
            panic!("expected store-to-load forwarding");
        };
        let transformed = &transformation.transformed().functions[0];
        let copy = &transformed.blocks[0].instructions[1];
        assert_eq!(copy.kind, SelectedInstructionKind::CopyI64);
        assert_eq!(
            (
                copy.operands[0].virtual_register,
                copy.operands[1].virtual_register
            ),
            (input, result)
        );
        assert_eq!(transformation.instruction(), load);
        let remaining: Vec<_> = function
            .memory_accesses
            .iter()
            .filter(|row| row.instruction != load)
            .cloned()
            .collect();
        assert_eq!(transformed.memory_accesses, remaining);
        validation_steps
    };
    let default_validation_steps = 64_000_000;
    let small = applied(&function, 0, default_validation_steps);
    let large = applied(&function, 100, default_validation_steps);
    assert_eq!(large - small, 100);
    assert_eq!(applied(&function, 100, large), large);
    assert!(matches!(
        attempt(&function, 100, large - 1),
        Err(OptimizedPreAllocationCustodyError::StoredLoadForwarding(
            StoredLoadForwardingError::WorkBudgetExceeded
        ))
    ));
    // Stores after the load never enter its backward walk. Each adds at most
    // one indexed row plus the instruction and access copied on commit.
    let mut suffix = function.clone();
    for suffix_index in 0..64 {
        let id = SelectedInstructionId(256 + suffix_index);
        let mut write = suffix.blocks[0].instructions[0].clone();
        write.id = id;
        suffix.blocks[0].instructions.push(write);
        suffix
            .memory_accesses
            .push(access(id, SelectedMemoryAccessRole::WritePlace));
    }
    suffix.memory_accesses.rotate_left(1);
    applied(&suffix, 0, small + 3 * 64);

    function.memory_accesses[0].role = SelectedMemoryAccessRole::WriteBacking;
    let declined = |function: &SelectedFunction, others| {
        let CandidateAttempt::Clean {
            declined: 1,
            evaluated: 1,
            validation_steps,
        } = attempt(function, others, 1000).unwrap()
        else {
            panic!("expected a declined backing alias");
        };
        validation_steps
    };
    let alias_cost = declined(&function, 0);
    assert!(alias_cost > 1 && alias_cost < small);
    assert_eq!(declined(&function, 100), alias_cost);
    function.memory_accesses[0].role = SelectedMemoryAccessRole::WritePlace;
    let repeated_write = function.memory_accesses[0].clone();
    function.memory_accesses.push(repeated_write);
    assert!(declined(&function, 100) > 1);
    function.memory_accesses.pop();
    let repeated_read = function.memory_accesses[1].clone();
    function.memory_accesses.push(repeated_read);
    assert!(declined(&function, 100) < alias_cost);
    function.memory_accesses.clear();
    assert!(declined(&function, 100) < alias_cost);
}

#[test]
fn forwarding_into_address_uses_strictly_decreases_the_scheduler_measure() {
    let env = baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    for (width, load, constraint) in [
        (
            8,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            keys.load64,
        ),
        (
            4,
            SelectedInstructionKind::Load32 { byte_offset: 8 },
            keys.load32,
        ),
        (
            2,
            SelectedInstructionKind::Load16 { byte_offset: 8 },
            keys.load16,
        ),
        (
            1,
            SelectedInstructionKind::Load8 { byte_offset: 8 },
            keys.load8,
        ),
    ] {
        let mut function = caller_and_callee(&env).caller;
        let base = VirtualRegisterId(0);
        let stored = VirtualRegisterId(1);
        let loaded = VirtualRegisterId(2);
        let mut register = function.virtual_register(stored).unwrap().clone();
        register.id = loaded;
        register.origin = VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(2),
            source_value: ValueId::new(3).unwrap(),
        };
        function.virtual_registers.push(register);
        function.virtual_registers[1].origin = VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(0),
            source_value: ValueId::new(2).unwrap(),
        };
        let store = |id, address| {
            instruction(
                SelectedInstructionId(id),
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: width,
                },
                env.constraint(keys.store.unwrap()).unwrap(),
                &[address, stored],
            )
        };
        function.blocks[0].instructions = vec![
            instruction(
                SelectedInstructionId(0),
                SelectedInstructionKind::CopyI64,
                env.constraint(keys.copy_i64).unwrap(),
                &[base, stored],
            ),
            store(1, base),
            instruction(
                SelectedInstructionId(2),
                load,
                env.constraint(constraint.unwrap()).unwrap(),
                &[base, loaded],
            ),
            store(3, loaded),
            store(4, loaded),
        ];
        function.calls.clear();
        function.memory_accesses = [1, 2, 3, 4]
            .map(|id| SelectedMemoryAccess {
                instruction: SelectedInstructionId(id),
                role: if id == 2 {
                    SelectedMemoryAccessRole::ReadPlace
                } else {
                    SelectedMemoryAccessRole::WritePlace
                },
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(10).unwrap()),
                place: PlaceId::new(1).unwrap(),
                byte_offset: 8,
                byte_count: width.into(),
            })
            .to_vec();
        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = env.target();
        plan.entry = function.machine;
        let registers = function.virtual_registers.len();
        plan.functions = vec![function].into();
        let program = SelectedProgram {
            work_schedule: plan.work_schedule,
            plan: Arc::new(plan),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([1; 32]),
        };
        let CandidateAttempt::Applied { transformation, .. } = stored_load_forwarding_candidate(
            SelectedProgramRef::new(&program),
            CandidateSite {
                function_index: 0,
                block_index: 0,
                position: CandidatePosition::Body(2),
            },
            &mut PreAllocationAdmissionContext::new(
                &env,
                OptimizationWorkBudget::new(1, 1, 64_000_000, 1, 1).unwrap(),
            ),
        )
        .unwrap() else {
            panic!("expected a proved store-to-load rewrite")
        };
        let mut measure = ProgressMeasure::default();
        let before = measure.count(program.selected_plan(), registers).unwrap();
        let after = measure
            .count(transformation.transformed(), registers)
            .unwrap();
        // Only the removed read changes the ranking. Both stores still use the
        // same definition. A narrow load keeps its extension after forwarding.
        assert_eq!(after + 1, before, "load width {width}");
    }
}

#[test]
fn packed_reads_reuse_a_predecessor_value_only_across_disjoint_stores() {
    use SelectedInstructionKind as Kind;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

    let env = baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    for (width, load, key, copy, copy_key) in [
        (
            32,
            Kind::PackedLoad256 { byte_offset: 0 },
            keys.packed_load_256,
            Kind::PackedCopy256Reg,
            keys.packed_copy_256_reg,
        ),
        (
            64,
            Kind::PackedLoad512 { byte_offset: 0 },
            keys.packed_load_512,
            Kind::PackedCopy512Reg,
            keys.packed_copy_512_reg,
        ),
    ] {
        assert!(is_load_candidate(load));
        let row = env.constraint(key.unwrap()).unwrap();
        for write_offset in [width, width - 1] {
            let mut function = caller_and_callee(&env).caller;
            function.calls.clear();
            function.memory_accesses.clear();
            let base = VirtualRegisterId(0);
            function.blocks[0].instructions = vec![instruction(
                SelectedInstructionId(0),
                Kind::CopyI64,
                env.constraint(keys.copy_i64).unwrap(),
                &[base, VirtualRegisterId(1)],
            )];
            let access = |instruction, role, byte_offset, byte_count| SelectedMemoryAccess {
                instruction,
                role,
                byte_offset,
                byte_count,
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(10).unwrap()),
                place: PlaceId::new(1).unwrap(),
            };
            for block in 0..2 {
                let id = SelectedInstructionId(3 + block * 2);
                let mut register = function.virtual_registers[1].clone();
                register.id = VirtualRegisterId(2 + block);
                register.class = row.operands[1].class;
                register.scalar_type = ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, (width * 8) as u16).unwrap(),
                );
                register.origin = VirtualRegisterOrigin::InstructionResult {
                    instruction: id,
                    source_value: ValueId::new(3 + u64::from(block)).unwrap(),
                };
                function.blocks[block as usize]
                    .instructions
                    .push(instruction(id, load, row, &[base, register.id]));
                function.virtual_registers.push(register);
                function.memory_accesses.push(access(
                    id,
                    SelectedMemoryAccessRole::ReadPlace,
                    0,
                    width,
                ));
            }
            let store = SelectedInstructionId(4);
            function.blocks[0].instructions.push(instruction(
                store,
                Kind::Store {
                    byte_offset: write_offset,
                    byte_size: 1,
                },
                env.constraint(keys.store.unwrap()).unwrap(),
                &[base, base],
            ));
            function.memory_accesses.push(access(
                store,
                SelectedMemoryAccessRole::WritePlace,
                write_offset,
                1,
            ));
            let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
            plan.target = env.target();
            plan.entry = function.machine;
            plan.functions = vec![function].into();
            let program = SelectedProgram {
                work_schedule: plan.work_schedule,
                plan: Arc::new(plan),
                optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([1; 32]),
            };
            let attempt = stored_load_forwarding_candidate(
                SelectedProgramRef::new(&program),
                CandidateSite {
                    function_index: 0,
                    block_index: 1,
                    position: CandidatePosition::Body(0),
                },
                &mut PreAllocationAdmissionContext::new(
                    &env,
                    OptimizationWorkBudget::new(1, 1, 64_000_000, 1, 1).unwrap(),
                ),
            )
            .unwrap();
            if write_offset < width {
                assert!(matches!(
                    attempt,
                    CandidateAttempt::Clean { declined: 1, .. }
                ));
            } else {
                let CandidateAttempt::Applied { transformation, .. } = attempt else {
                    panic!("expected {width}-byte reuse")
                };
                let result = &transformation.transformed().functions[0];
                let replacement = &result.blocks[1].instructions[0];
                assert_eq!(replacement.kind, copy);
                assert_eq!(replacement.constraint, copy_key.unwrap());
                assert_eq!(
                    replacement.operands[0].virtual_register,
                    VirtualRegisterId(2)
                );
                assert_eq!(
                    replacement.operands[1].virtual_register,
                    VirtualRegisterId(3)
                );
                assert_eq!(result.memory_accesses.len(), 2);
                assert!(
                    result
                        .memory_accesses
                        .iter()
                        .all(|access| access.instruction != replacement.id)
                );
            }
        }
    }
}
