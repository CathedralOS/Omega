// Unit tests for return-cursor restoration, pre-metering stale-cursor rejection, and `DispatchBlock` frame-mismatch checks.

use super::*;
use crate::TerminalEffectRejection;
use crate::engine::calls::frames::tests::{empty_program, publish_fixture};
use crate::instructions::vm::{CompiledOp, CompiledTerminator};
use semantic_vocabulary::{ContractId, OperationId};
use std::sync::Arc;
use terminal_psi::{Operation, OperationResult};
use terminal_work::WorkMeter;

struct NoEffects;

impl TerminalEffectHandler for NoEffects {
    fn handle_effect(
        &mut self,
        _: &TerminalEffect,
        _: crate::TerminalEffectMemory<'_>,
    ) -> Result<crate::TerminalEffectResult, TerminalEffectRejection> {
        panic!("unexpected effect in unit call")
    }
}

// The only operation calls an empty machine. One unit pauses on its fast return,
// two on the caller's final return after restoring the saved cursor.
fn paused_return(units: u64) -> TerminalExecution<'static> {
    let mut fixture = empty_program();
    let module = Arc::get_mut(&mut fixture).unwrap().fixture_module_mut();
    let mut callee = module.machines[0].clone();
    callee.id = MachineId::new(2).unwrap();
    callee.contract.id = ContractId::new(2).unwrap();
    module.machines[0].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: callee.id,
                arguments: vec![].into(),
                erased_arguments: vec![].into(),
                erased_proof_arguments: vec![].into(),
                structural_arguments: vec![].into(),
                claim_transfers: vec![].into(),
                requirement_obligations: vec![].into(),
                crash_continuations: vec![].into(),
            },
        ));
    module.machines.push(callee);
    let program = publish_fixture(&fixture).program;
    let first_machine = program.compiled_machine(0).unwrap();
    assert!(matches!(
        first_machine.blocks[0].ops.slice(&first_machine.pools.ops)[0],
        CompiledOp::Generic
    ));
    assert!(matches!(
        program.compiled_machine(1).unwrap().blocks[0].terminator,
        CompiledTerminator::FastReturnUnit { .. }
    ));
    let mut execution =
        TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
            .unwrap();
    let mut meter = WorkMeter::with_budget(units);
    assert!(matches!(
        execution.resume(&mut meter, &mut NoEffects).unwrap(),
        TerminalExecutionStatus::SponsorExhausted(_)
    ));
    assert_eq!(meter.usage().total_units(), units);
    execution
}

#[test]
fn return_restores_the_callers_exact_end_of_block_cursor() {
    let mut execution = paused_return(1);
    let caller = execution.call_stack.last().unwrap();
    let saved = (
        caller.current_machine,
        caller.current,
        caller.next_operation,
    );
    assert_eq!(saved.2, 1);
    assert_eq!(execution.next_operation, 0);
    let mut meter = WorkMeter::with_budget(1);
    assert!(matches!(
        execution.resume(&mut meter, &mut NoEffects).unwrap(),
        TerminalExecutionStatus::SponsorExhausted(_)
    ));
    assert!(execution.call_stack.is_empty());
    assert_eq!(
        (
            execution.current_machine,
            execution.current,
            execution.next_operation
        ),
        saved
    );
    meter.replenish(1).unwrap();
    assert_eq!(
        execution.resume(&mut meter, &mut NoEffects).unwrap(),
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit)
    );
    assert_eq!(meter.usage().total_units(), 2);
}

#[test]
fn cursor_beyond_either_return_fails_before_charging_and_stays_failed() {
    for (units, stale) in [(1, 1), (1, usize::MAX), (2, 2), (2, usize::MAX)] {
        let mut execution = paused_return(units);
        let original = execution.next_operation;
        execution.next_operation = stale;
        let mut meter = WorkMeter::with_budget(2);
        let failure = execution.resume(&mut meter, &mut NoEffects).unwrap_err();
        assert!(matches!(
            &failure,
            TerminalInterpretError::ExecutionSite { operation: None, cause, .. }
                if matches!(**cause, TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        execution.next_operation = original;
        assert_eq!(execution.resume(&mut meter, &mut NoEffects), Err(failure));
        assert_eq!(meter.usage().total_units(), 0);
    }
}

#[test]
fn cached_block_cannot_follow_a_different_frame() {
    let mut execution = paused_return(1);
    let program = Arc::clone(&execution.program);
    let machine = execution.current_machine;
    let block = dispatch::DispatchBlock::resolve(&program, machine, execution.current).unwrap();
    assert!(block.operation(&execution).unwrap().is_none());
    // The caller and callee share block 1. Offset zero is valid in both,
    // but in one it calls and in the other it returns.
    execution.current_machine = execution.call_stack.last().unwrap().current_machine;
    assert!(block.operation(&execution).is_err());
    execution.current_machine = machine;
    execution.current = BlockId::new(2).unwrap();
    assert!(block.operation(&execution).is_err());
    assert!(dispatch::DispatchBlock::resolve(&program, machine, execution.current).is_err());
}
