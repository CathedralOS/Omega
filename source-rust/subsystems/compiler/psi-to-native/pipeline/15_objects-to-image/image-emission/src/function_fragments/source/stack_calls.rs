use super::{Error, MachineId};
use crate::object_input::ObjectEmissionInput;
use selected_instructions::SelectedCallTarget;
use target_vocabulary::{CallSiteOwner, NativeCallTarget};

#[derive(Clone, Copy)]
pub(in crate::function_fragments) struct CallStackEdge {
    pub owner: CallSiteOwner,
    pub callee: MachineId,
    pub section_offset: u64,
}

impl From<&machine_code::PlacedInternalMachineCallResolution> for CallStackEdge {
    fn from(call: &machine_code::PlacedInternalMachineCallResolution) -> Self {
        Self {
            owner: call.owner,
            callee: call.callee,
            section_offset: call.field_section_offset,
        }
    }
}

pub(in crate::function_fragments) fn stack_calls(
    source: &ObjectEmissionInput,
    machine: MachineId,
    callable_invocations: &terminal_semantics::callable_values::ReachableCallableInvocations,
) -> Result<Vec<CallStackEdge>, Error> {
    let text = source.text_section();
    let mut edges = text
        .resolved_internal_machine_calls
        .iter()
        .filter(|call| call.caller == machine)
        .map(CallStackEdge::from)
        .collect::<Vec<_>>();
    let emissions = source;
    let selected = emissions
        .emission_facts()
        .physical
        .calls
        .function(machine)
        .ok_or(Error::Mismatch("stack caller has no selected function"))?;
    let placed = text
        .function(machine)
        .ok_or(Error::Mismatch("stack caller has no placed function"))?;
    let catalog = emissions
        .emission_facts()
        .physical
        .contracts
        .publication()
        .code_catalogs()
        .dynamic_dispatch();
    for call in &selected.calls {
        if let NativeCallTarget::Callable { callee, contract } = call.call.target {
            use terminal_semantics::callable_values::CallableInvocationTarget;
            let site = crate::callable_calls::call_site(call.owner)
                .map_err(|detail| Error::CallableInvocation { detail })?;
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
                });
            }
            continue;
        }
        let NativeCallTarget::Dynamic {
            interface, slot, ..
        } = call.call.target
        else {
            continue;
        };
        let instruction = call
            .occurrence
            .as_ref()
            .ok_or(Error::Mismatch("dynamic stack call has no instruction"))?;
        if instruction.target != Some(SelectedCallTarget::Dynamic { interface, slot }) {
            return Err(Error::Mismatch("dynamic stack call target changed"));
        }
        let span = placed
            .instruction_span(call.instruction)
            .ok_or(Error::Mismatch("dynamic stack call has no emitted span"))?;
        let position = usize::try_from(slot).map_err(|_| Error::Overflow)?;
        if catalog
            .interface(interface)
            .and_then(|interface| interface.slots.get(position))
            .is_none()
        {
            return Err(Error::Mismatch("dynamic stack call has no declared slot"));
        }
        let mut targets = Vec::new();
        for table in catalog
            .tables
            .iter()
            .filter(|table| table.interface == interface)
        {
            let target = table.rows.get(position).ok_or(Error::Mismatch(
                "dynamic stack call table is missing its slot",
            ))?;
            if let Some(target) = target {
                if text.function(*target).is_none() {
                    return Err(Error::Mismatch(
                        "dynamic stack call target has no emitted function",
                    ));
                }
                targets.push(*target);
            }
        }
        targets.sort();
        targets.dedup();
        edges.extend(targets.into_iter().map(|callee| CallStackEdge {
            owner: call.owner,
            callee,
            section_offset: span.section_offset,
        }));
    }
    Ok(edges)
}
