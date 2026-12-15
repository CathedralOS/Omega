//! A closed direct-call entry can reuse a bound on its actual machine word.
//! The checked contract stays unchanged. Every input comes from the original
//! selection, so cycles cannot bootstrap a proof with the result of this join.

use super::scalar_graph::fact_transport::SelectedFunctionBundle;
use legalized_operations::LegalizedScalarArgument;
use operation_evidence::value_ranges::ValueRange;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedCallContract, SelectedInstruction, SelectedProgramContracts, VirtualRegister,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{CallableInvocationSite, InvocationSite, MachineId, OperationId};
use std::sync::Arc;
use target_vocabulary::{CallSiteOwner, NativeCallOrigin, NativeCallTarget};
use terminal_psi::execution::callable_reach::{
    CallableInvocationTarget, ReachableCallableInvocations, ReachedCallableTarget,
};

struct DirectCall<'a> {
    caller: &'a SelectedFunctionBundle,
    instruction: &'a SelectedInstruction,
    arguments: &'a [LegalizedScalarArgument],
    operation: OperationId,
}

impl DirectCall<'_> {
    fn site(&self) -> (MachineId, OperationId) {
        (self.caller.function.machine, self.operation)
    }

    fn input(&self, formal: &VirtualRegister, slot: usize) -> Option<ValueRange> {
        let LegalizedScalarArgument::Scalar { source, .. } = self.arguments.get(slot)? else {
            return None;
        };
        let view = formal.entry_fixed_view?;
        let mut inputs = self
            .instruction
            .operands
            .iter()
            .filter(|operand| operand.access.reads() && operand.fixed_view == Some(view));
        let input = inputs.next()?;
        if inputs.next().is_some() || input.access != RegisterOperandAccess::Use {
            return None;
        }
        let register = self
            .caller
            .function
            .virtual_register(input.virtual_register)?;
        let (VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | VirtualRegisterOrigin::InstructionResult { source_value, .. }
        | VirtualRegisterOrigin::BlockParameter { source_value, .. }) = register.origin
        else {
            return None;
        };
        if source_value != source.value
            || source.scalar_type != formal.scalar_type
            || register.scalar_type != formal.scalar_type
            || register.class != formal.class
        {
            return None;
        }
        self.caller
            .transport
            .selected_value_ranges
            .as_ref()?
            .register_range(register.id)
    }
}

fn direct_call<'a>(
    caller: &'a SelectedFunctionBundle,
    instruction: &'a SelectedInstruction,
    contract: &'a SelectedCallContract,
    callee: MachineId,
    reach: &ReachableCallableInvocations,
) -> Option<DirectCall<'a>> {
    let CallSiteOwner::Operation(operation) = contract.owner else {
        return None;
    };
    let site = CallableInvocationSite::Invocation(InvocationSite::Operation(operation));
    let reached = reach.site(caller.function.machine, site)?;
    let call = &contract.call;
    if reached.target != ReachedCallableTarget::Declaration(callee)
        || reached.selected_machines != [callee]
        || reached.invocation.target != CallableInvocationTarget::Machine(callee)
        || call.target != NativeCallTarget::Machine(callee)
        || call.source != NativeCallOrigin::Authored
        || !contract.inline_path.is_empty()
        || call.arguments.len() != reached.invocation.scalar_arguments.len()
        || !call.arguments.iter().zip(&reached.invocation.scalar_arguments).all(|(arg, id)| {
            matches!(arg, LegalizedScalarArgument::Scalar {source, ..} if source.value == *id)
        })
    {
        return None;
    }
    Some(DirectCall {
        caller,
        instruction,
        operation,
        arguments: &call.arguments,
    })
}

pub(super) fn refine(
    bundles: &mut [SelectedFunctionBundle],
    contracts: &SelectedProgramContracts,
    reach: &ReachableCallableInvocations,
) {
    if reach.invocations.is_empty()
        || reach
            .invocations
            .iter()
            .any(|call| !call.targets_are_resolved())
    {
        return;
    }
    // Every selected call must match a distinct checked site. Count the sites
    // independently so a deleted call cannot strengthen a universal bound.
    let mut expected = Vec::new();
    for reached in &reach.invocations {
        if let ReachedCallableTarget::Declaration(machine) = reached.target {
            expected.push(machine);
        }
    }
    expected.sort_unstable();
    let mut incoming = Vec::new();
    let mut records = Vec::new();
    for caller in bundles.iter() {
        records.clear();
        records.extend(caller.function.calls.iter());
        records.sort_unstable_by_key(|row| row.instruction);
        for instruction in caller.function.instructions_and_terminators() {
            let Some(callee) = instruction.kind.machine_callee() else {
                continue;
            };
            if contracts.requires_entry_integer_normalization(callee) {
                continue;
            }
            let call = records
                .binary_search_by_key(&instruction.id, |row| row.instruction)
                .ok()
                .and_then(|i| direct_call(caller, instruction, records[i], callee, reach));
            incoming.push((callee, call));
        }
    }
    incoming.sort_unstable_by_key(|(id, call)| (*id, call.as_ref().map(DirectCall::site)));

    let mut updates = Vec::new();
    for calls in incoming.chunk_by(|a, b| a.0 == b.0) {
        let machine = calls[0].0;
        let start = expected.partition_point(|&id| id < machine);
        let count = expected[start..].partition_point(|&id| id == machine);
        if calls.len() != count
            || calls[0].1.is_none()
            || calls.windows(2).any(|pair| {
                pair[0].1.as_ref().map(DirectCall::site) == pair[1].1.as_ref().map(DirectCall::site)
            })
        {
            continue;
        }
        let Ok(index) = bundles.binary_search_by_key(&machine, |bundle| bundle.function.machine)
        else {
            continue;
        };
        let callee = &bundles[index];
        let Some(ranges) = callee.transport.selected_value_ranges.as_ref() else {
            continue;
        };
        for (offset, &(id, existing)) in ranges.register_ranges.iter().enumerate() {
            let Some(formal) = callee.function.virtual_register(id) else {
                continue;
            };
            let VirtualRegisterOrigin::EntryParameter {
                parameter_index, ..
            } = formal.origin
            else {
                continue;
            };
            let mut inputs = calls
                .iter()
                .map(|(_, call)| call.as_ref()?.input(formal, parameter_index));
            let joined = inputs
                .next()
                .flatten()
                .and_then(|first| inputs.try_fold(first, |range, input| Some(range.union(input?))));
            if let Some(narrower) = joined.and_then(|range| existing.intersect(range))
                && narrower != existing
            {
                updates.push((index, offset, narrower));
            }
        }
    }
    for (index, offset, narrower) in updates {
        if let Some(ranges) = &mut bundles[index].transport.selected_value_ranges {
            Arc::make_mut(&mut Arc::make_mut(ranges).register_ranges)[offset].1 = narrower;
        }
    }
}
