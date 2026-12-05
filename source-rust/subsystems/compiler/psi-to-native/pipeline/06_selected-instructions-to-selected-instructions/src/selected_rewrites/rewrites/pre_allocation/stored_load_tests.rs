use super::*;
use crate::selected_rewrites::call_inlining::tests::caller_and_callee;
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
    let attempt = |function: &SelectedFunction, others: u64, steps| {
        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = env.target();
        plan.entry = function.machine;
        let mut functions = vec![function.clone()];
        for i in 0..others {
            let mut other = fixture.callee.clone();
            other.machine = MachineId::new(i + 2).unwrap();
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
                block_index: 0,
                position: CandidatePosition::Body(1),
            },
            &PreAllocationAdmissionContext::new(
                &env,
                OptimizationWorkBudget::new(1, 1, steps, 1, 1).unwrap(),
            ),
        )
    };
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
        assert_eq!(transformed.memory_accesses, function.memory_accesses[..1]);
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
