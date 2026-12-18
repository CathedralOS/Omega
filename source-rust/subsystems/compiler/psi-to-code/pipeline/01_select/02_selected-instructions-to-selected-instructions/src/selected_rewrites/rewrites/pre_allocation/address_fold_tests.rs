// Tests work-budget accounting and decline vs. commit validation steps for
// pre-allocation address-offset folding candidates.

use super::*;
use crate::selected_rewrites::call_inlining::tests::caller_and_callee;
use register_environment::baseline_target_register_environment;
use selected_instruction_analyses::rewriting::instruction;
use selected_instructions::{SelectedInstructionId, SelectedProgram, VirtualRegisterId};
use std::sync::Arc;

fn attempt(
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    steps: u64,
) -> Result<CandidateAttempt, OptimizedPreAllocationCustodyError> {
    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    plan.target = environment.target();
    plan.entry = function.machine;
    plan.functions = vec![function.clone()].into();
    let program = SelectedProgram {
        work_schedule: plan.work_schedule,
        plan: Arc::new(plan),
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([1; 32]),
    };
    let budget = OptimizationWorkBudget::new(1, 1, steps, 1, 1).unwrap();
    address_fold_candidate(
        SelectedProgramRef::new(&program),
        CandidateSite {
            function_index: 0,
            block_index: 0,
            position: CandidatePosition::Body(2),
        },
        &mut PreAllocationAdmissionContext::new(environment, budget),
    )
}

#[test]
fn charges_the_local_probe_for_a_decline_and_the_full_audit_for_a_fold() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let mut function = caller_and_callee(&environment).caller;
    let base = VirtualRegisterId(0);
    let pointer = VirtualRegisterId(1);
    let value = VirtualRegisterId(2);
    let mut register = function.virtual_register(base).unwrap().clone();
    register.id = value;
    function.virtual_registers.push(register);
    let offset = instruction(
        SelectedInstructionId(0),
        SelectedInstructionKind::AddressOffset { byte_offset: 8 },
        environment
            .constraint(keys.address_offset.unwrap())
            .unwrap(),
        &[base, pointer],
    );
    let copy = instruction(
        SelectedInstructionId(1),
        SelectedInstructionKind::CopyI64,
        environment.constraint(keys.copy_i64).unwrap(),
        &[pointer, value],
    );
    let load = instruction(
        SelectedInstructionId(2),
        SelectedInstructionKind::Load64 { byte_offset: 8 },
        environment.constraint(keys.load64.unwrap()).unwrap(),
        &[pointer, value],
    );
    function.blocks[0].instructions = vec![offset, copy, load];

    assert!(matches!(
        attempt(&function, &environment, 2),
        Err(OptimizedPreAllocationCustodyError::AddressFold(
            AddressFoldError::WorkBudgetExceeded
        ))
    ));
    let CandidateAttempt::Applied {
        transformation,
        validation_steps,
        ..
    } = attempt(&function, &environment, 1000).unwrap()
    else {
        panic!("the intervening read preserves the pointer definition")
    };
    assert_eq!(transformation.instruction(), SelectedInstructionId(2));
    let transformed = transformation.transformed();
    let folded = &transformed.functions[0].blocks[0].instructions[2];
    assert_eq!(
        folded.kind,
        SelectedInstructionKind::Load64 { byte_offset: 16 }
    );
    assert_eq!(folded.operands[0].virtual_register, base);
    assert_eq!(
        validation_steps,
        2 * address_fold_measured_steps(transformed, &transformed.functions[0]).unwrap()
    );

    let declined_steps = |function: &SelectedFunction| {
        if let CandidateAttempt::Clean {
            declined: 1,
            evaluated: 1,
            validation_steps,
        } = attempt(function, &environment, 1000).unwrap()
        {
            validation_steps
        } else {
            panic!("expected one declined address-fold candidate")
        }
    };
    for access in [RegisterOperandAccess::Def, RegisterOperandAccess::UseDef] {
        let operand = &mut function.blocks[0].instructions[1].operands[1];
        operand.virtual_register = pointer;
        operand.access = access;
        assert_eq!(declined_steps(&function), 2);
    }
    function.blocks[0].instructions[2].operands[0].virtual_register = VirtualRegisterId(3);
    assert_eq!(declined_steps(&function), 3);
    function.blocks[0].instructions[2].operands.clear();
    assert_eq!(declined_steps(&function), 1);
}
