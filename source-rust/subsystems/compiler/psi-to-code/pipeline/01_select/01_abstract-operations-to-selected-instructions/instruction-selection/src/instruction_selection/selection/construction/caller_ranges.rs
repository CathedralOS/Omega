//! A closed direct-call entry can reuse a bound on its actual machine word.
//! The checked contract stays unchanged. Every input comes from the original
//! selection, so cycles cannot bootstrap a proof with the result of this join.

use super::scalar_graph::fact_transport::SelectedFunctionBundle;
use calling_conventions::ValueLocation;
use legalized_operations::LegalizedScalarArgument;
use operation_evidence::value_ranges::ValueRange;
use register_environment::ValidatedTargetRegisterEnvironment;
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
    fn site(&self) -> Site {
        (self.caller.function.machine, self.operation)
    }

    fn input(
        &self,
        formal: &VirtualRegister,
        slot: usize,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Option<ValueRange> {
        let LegalizedScalarArgument::Scalar { source, placement } = self.arguments.get(slot)?
        else {
            return None;
        };
        let view = formal.entry_fixed_view?;
        let [
            ValueLocation::Register {
                register,
                value_byte_offset: 0,
                byte_size,
            },
        ] = placement.locations.as_slice()
        else {
            return None;
        };
        if *byte_size != placement.shape.byte_size
            || environment.fixed_register_view(*register) != Some(view)
        {
            return None;
        }
        let mut inputs = self
            .instruction
            .operands
            .iter()
            .filter(|operand| operand.access.reads() && operand.fixed_view == Some(view));
        let input = inputs.next()?;
        if inputs.next().is_some()
            || input.access != RegisterOperandAccess::Use
            || input.class != formal.class
        {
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

type Site = (MachineId, OperationId);

// 'direct_call' has already matched each selected record to a checked
// site of this callee. Matching the count proves completeness only if
// those sites are distinct. One missing register proof vetoes the join.
fn join_inputs(
    expected: usize,
    mut inputs: impl ExactSizeIterator<Item = Option<(Site, ValueRange)>>,
) -> Option<ValueRange> {
    if expected != inputs.len() {
        return None;
    }
    let (mut previous, mut range) = inputs.next()??;
    for input in inputs {
        let (site, next) = input?;
        if site <= previous {
            return None;
        }
        previous = site;
        range = range.union(next);
    }
    Some(range)
}

pub(super) fn refine(
    bundles: &mut [SelectedFunctionBundle],
    contracts: &SelectedProgramContracts,
    reach: &ReachableCallableInvocations,
    environment: &ValidatedTargetRegisterEnvironment,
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
        if let ReachedCallableTarget::Declaration(machine) = reached.target
            && !contracts.requires_entry_integer_normalization(machine)
        {
            expected.push(machine);
        }
    }
    if expected.is_empty() {
        return;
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
            let at = records.partition_point(|row| row.instruction < instruction.id);
            let call = records
                .get(at)
                .filter(|row| {
                    row.instruction == instruction.id
                        && records
                            .get(at + 1)
                            .is_none_or(|next| next.instruction != instruction.id)
                })
                .and_then(|row| direct_call(caller, instruction, row, callee, reach));
            incoming.push((callee, call));
        }
    }
    incoming.sort_unstable_by_key(|(id, call)| (*id, call.as_ref().map(DirectCall::site)));

    let mut updates = Vec::new();
    for calls in incoming.chunk_by(|a, b| a.0 == b.0) {
        let machine = calls[0].0;
        let start = expected.partition_point(|&id| id < machine);
        let count = expected[start..].partition_point(|&id| id == machine);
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
            let joined = join_inputs(
                count,
                calls.iter().map(|(_, call)| {
                    let call = call.as_ref()?;
                    Some((
                        call.site(),
                        call.input(formal, parameter_index, environment)?,
                    ))
                }),
            );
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_ranges_require_every_distinct_site_and_argument() {
        let machine = MachineId::new(1).unwrap();
        let other = MachineId::new(2).unwrap();
        let first = OperationId::new(1).unwrap();
        let second = OperationId::new(2).unwrap();
        let byte = ValueRange { min: 0, max: 255 };
        let literal = Some(((machine, first), ValueRange { min: 7, max: 7 }));
        let returned = Some(((machine, second), byte));
        let wider = Some(((other, first), ValueRange { min: 256, max: 256 }));
        let join = |count, inputs: &[Option<(Site, ValueRange)>]| {
            join_inputs(count, inputs.iter().copied())
        };
        assert_eq!(join(2, &[literal, returned]), Some(byte));
        assert_eq!(
            join(3, &[literal, returned, wider]),
            ValueRange::new(0, 256)
        );
        assert_eq!(join(0, &[]), None);
        assert_eq!(join(3, &[literal, returned]), None);
        assert_eq!(join(2, &[literal, returned, wider]), None);
        assert_eq!(join(3, &[literal, returned, returned]), None);
        assert_eq!(join(3, &[literal, None, wider]), None);
        assert_eq!(join(2, &[None, returned]), None);
    }
}
