// Collect each function's outgoing `CallStackEdge`s from resolved internal
// machine calls and reached indirect callable invocations for stack-envelope
// projection and validation.

use super::{Error, FunctionRosters, MachineId};
use crate::object_input::ObjectEmissionInput;
use selected_instructions::SelectedCallTarget;
use target_vocabulary::{CallSiteOwner, NativeCallTarget};

#[derive(Clone, Copy)]
pub(in crate::function_fragments) struct CallStackEdge {
    pub owner: CallSiteOwner,
    pub callee: MachineId,
    pub section_offset: u64, // `.text`-relative offset of the call relocation field or emitted call span.
    pub tail_call: bool, // True for sibling tail branches (`jmp`/`b`) that tear down the caller frame first.
}

impl From<&machine_code::PlacedInternalMachineCallResolution> for CallStackEdge {
    fn from(call: &machine_code::PlacedInternalMachineCallResolution) -> Self {
        Self {
            owner: call.owner,
            callee: call.callee,
            section_offset: call.field_section_offset,
            tail_call: matches!(
                call.kind,
                machine_code::InternalMachineCallResolutionKind::X86JumpRelative32FromNextInstructionToInternalMachineV1
                    | machine_code::InternalMachineCallResolutionKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1
            ),
        }
    }
}

pub(in crate::function_fragments) struct InternalCallIndex<'input> {
    calls: &'input [machine_code::PlacedInternalMachineCallResolution],
    order: Option<Vec<(MachineId, usize)>>, // `None` when `calls` is already sorted by `caller` `MachineId`.
}

impl<'input> InternalCallIndex<'input> {
    pub(in crate::function_fragments) fn build(source: &'input ObjectEmissionInput) -> Self {
        let calls = &source.text_section().resolved_internal_machine_calls;
        let order = (!calls.is_sorted_by_key(|call| call.caller)).then(|| {
            let mut order: Vec<(MachineId, usize)> = calls
                .iter()
                .enumerate()
                .map(|(call_index, call)| (call.caller, call_index))
                .collect();
            order.sort_unstable();
            order
        });
        Self { calls, order }
    }

    fn edges_for(&self, machine: MachineId) -> Vec<CallStackEdge> {
        let Some(order) = self.order.as_deref() else {
            let first = self.calls.partition_point(|call| call.caller < machine);
            let count = self.calls[first..].partition_point(|call| call.caller == machine);
            return self.calls[first..first + count]
                .iter()
                .map(CallStackEdge::from)
                .collect();
        };
        let first = order.partition_point(|&(caller, _)| caller < machine);
        let count = order[first..].partition_point(|&(caller, _)| caller == machine);
        order[first..first + count]
            .iter()
            .map(|&(_, call_index)| CallStackEdge::from(&self.calls[call_index]))
            .collect()
    }
}

pub(in crate::function_fragments) fn stack_calls_indexed(
    source: &ObjectEmissionInput,
    rosters: &FunctionRosters<'_>,
    machine: MachineId,
    callable_invocations: &terminal_semantics::callable_values::ReachableCallableInvocations,
    internal_calls: &InternalCallIndex<'_>,
) -> Result<Vec<CallStackEdge>, Error> {
    let mut edges = internal_calls.edges_for(machine);
    let text = source.text_section();
    let selected = rosters
        .call_origins(machine)
        .ok_or(Error::Mismatch("stack caller has no selected function"))?;
    let placed = text
        .function(machine)
        .ok_or(Error::Mismatch("stack caller has no placed function"))?;
    for call in &selected.calls {
        if let NativeCallTarget::Callable { callee, contract } = call.call.target {
            use terminal_semantics::callable_values::CallableInvocationTarget;
            let site = crate::callable_calls::call_site(call.owner).map_err(|detail| {
                Error::CallableInvocation {
                    detail: detail.into(),
                }
            })?;
            let Some(invocation) = callable_invocations.site(machine, site) else {
                if callable_invocations
                    .reached_machines
                    .binary_search(&machine)
                    .is_ok()
                {
                    return Err(Error::Mismatch(
                        "callable stack demand lost its reached occurrence",
                    ));
                }
                // Retaining an uninvoked body adds no activation demand.
                continue;
            };
            if invocation.invocation.target != CallableInvocationTarget::Value(callee, contract) {
                return Err(Error::Mismatch(
                    "callable stack demand changed its evaluated code or contract",
                ));
            }
            if !invocation.targets_are_resolved() {
                return Err(Error::Unsupported(
                    "callable stack demand has unresolved code and no physical ceiling",
                ));
            }
            let instruction = call
                .occurrence
                .as_ref()
                .ok_or(Error::Mismatch("callable stack call has no instruction"))?;
            if instruction.target != Some(SelectedCallTarget::Callable { contract }) {
                return Err(Error::Mismatch("callable stack call target changed"));
            }
            let span = placed
                .instruction_span(call.instruction)
                .ok_or(Error::Mismatch("callable stack call has no emitted span"))?;
            for callee in &invocation.selected_machines {
                if text.function(*callee).is_none() {
                    return Err(Error::Mismatch(
                        "callable stack call target has no emitted function",
                    ));
                }
                edges.push(CallStackEdge {
                    owner: call.owner,
                    callee: *callee,
                    section_offset: span.section_offset,
                    tail_call: false,
                });
            }
            continue;
        }
    }
    Ok(edges)
}
