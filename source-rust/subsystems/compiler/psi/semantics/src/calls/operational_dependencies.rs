//! Separate an applied machine's own waits from those of the workers it invokes.
use semantic_vocabulary::{InvocationSite, MachineId};
use terminal_psi::{
    CallSite, ClosedForwardedCall, ClosedReachApplication, ClosedReachParameter,
    ContractDependency, TerminalMachine, TerminalModule,
};

/// A static callback's declared permissions bound the generic body. Only a
/// fixed contribution remains an equal promise for every selected worker.
pub fn fixed_ceilings(
    contract: &terminal_psi::MachineContract,
    application: Option<&ClosedReachApplication>,
) -> [Option<bool>; 2] {
    let mut bounds = [contract.declared_suspension, contract.declared_blocking];
    if let Some(application) = application {
        for (bound, dependency) in bounds.iter_mut().zip([
            &application.suspension_dependency,
            &application.blocking_dependency,
        ]) {
            if *bound == Some(true) && !dependency.parameters.is_empty() {
                *bound = None;
            }
        }
    }
    bounds
}

fn call_site(site: InvocationSite) -> CallSite {
    match site {
        InvocationSite::Operation(id) => CallSite::Operation(id),
        InvocationSite::ExternalCompletion(id)
        | InvocationSite::InvokeNoNormal(id)
        | InvocationSite::Cleanup { edge: id, .. } => CallSite::Edge(id),
    }
}

fn forwarded_at(
    forwarded_calls: &[ClosedForwardedCall],
    site: CallSite,
    callee: MachineId,
) -> Option<&ClosedForwardedCall> {
    forwarded_calls
        .binary_search_by_key(&site, |call| call.site)
        .ok()
        .map(|position| &forwarded_calls[position])
        .filter(|call| call.callee == callee)
}

fn substitute_forwarded(
    callee_app: &ClosedReachApplication,
    bindings: &[(u32, u32)],
    axis: usize,
    binder_bounds: &impl Fn(u32) -> Option<[bool; 2]>,
) -> Result<ContractDependency<bool, Vec<u32>>, &'static str> {
    let callee_term = if axis == 0 {
        &callee_app.suspension_dependency
    } else {
        &callee_app.blocking_dependency
    };
    callee_term.substitute(|callee_binder| {
        if let Ok(position) = bindings.binary_search_by_key(&callee_binder, |(c, _)| *c) {
            let caller_binder = bindings[position].1;
            let bound = binder_bounds(caller_binder)
                .ok_or("forwarded callback lost its caller machine binder")?;
            Ok(ContractDependency::parameter(caller_binder, bound[axis]))
        } else {
            let Some(ClosedReachParameter::Machine(binding)) = callee_app.parameter(callee_binder)
            else {
                return Err("forwarded callee dependency is outside its machine telescope");
            };
            let selected = if axis == 0 {
                binding.selected_may_suspend
            } else {
                binding.selected_may_block
            };
            Ok(selected.into())
        }
    })
}

pub fn direct(
    module: &TerminalModule,
    machine: &TerminalMachine,
    binder_bounds: impl Fn(u32) -> Option<[bool; 2]>,
) -> Result<[ContractDependency<bool, Vec<u32>>; 2], &'static str> {
    direct_with_forwarded(module, machine, &[], binder_bounds)
}

pub fn direct_with_forwarded(
    module: &TerminalModule,
    machine: &TerminalMachine,
    forwarded_calls: &[ClosedForwardedCall],
    binder_bounds: impl Fn(u32) -> Option<[bool; 2]>,
) -> Result<[ContractDependency<bool, Vec<u32>>; 2], &'static str> {
    let mut terms: [ContractDependency<bool, Vec<u32>>; 2] = Default::default();
    let mut fixed = [false; 2];
    let mut include = |suspend, block| {
        fixed[0] |= suspend;
        fixed[1] |= block;
    };
    for call in machine.module_invocations() {
        if let Some(binder) = call.static_reach_binding {
            let bound =
                binder_bounds(binder).ok_or("worker call lost its declared callable binder")?;
            for (term, may) in terms.iter_mut().zip(bound) {
                if may {
                    term.insert_parameter(binder);
                }
            }
        } else if call.inputs.required_contract.is_none()
            && let Some(forwarded) =
                forwarded_at(forwarded_calls, call_site(call.site), call.inputs.callee)
        {
            let callee = module
                .machine(call.inputs.callee)
                .ok_or("forwarded call names an absent specialized machine")?;
            let callee_app = callee
                .closed_reach_application
                .as_ref()
                .ok_or("forwarded call target has no closed callback application")?;
            for (axis, term) in terms.iter_mut().enumerate() {
                let substituted =
                    substitute_forwarded(callee_app, &forwarded.bindings, axis, &binder_bounds)?;
                term.join(&substituted);
            }
        } else {
            let header = module
                .invocation_machine_contract(call.inputs.callee, call.inputs.required_contract)
                .ok_or("fixed call has no public operational contract")?;
            include(header.published_may_suspend, header.published_may_block);
        }
    }
    for formation in &machine.call_formations {
        let Some(callee) = formation.tail_callee else {
            continue;
        };
        if let Some(forwarded) = forwarded_at(forwarded_calls, formation.site, callee) {
            let callee_machine = module
                .machine(callee)
                .ok_or("forwarded tail call names an absent specialized machine")?;
            let callee_app = callee_machine
                .closed_reach_application
                .as_ref()
                .ok_or("forwarded tail call target has no closed callback application")?;
            for (axis, term) in terms.iter_mut().enumerate() {
                let substituted =
                    substitute_forwarded(callee_app, &forwarded.bindings, axis, &binder_bounds)?;
                term.join(&substituted);
            }
        } else {
            let header = module
                .machine(callee)
                .ok_or("tail call has no public operational contract")?;
            include(header.published_may_suspend, header.published_may_block);
        }
    }
    for call in machine.boundary_invocations() {
        let header = module
            .execution
            .callables
            .boundary_envelope(call.boundary)
            .ok_or("boundary call has no public operational contract")?;
        include(header.suspends, header.blocks);
    }
    for call in machine.callable_invocations() {
        let contract = module
            .execution
            .callables
            .contract(call.inputs.contract)
            .ok_or("runtime call has no public operational contract")?;
        include(contract.envelope.suspends, contract.envelope.blocks);
    }
    for ((term, fixed), published) in terms
        .iter_mut()
        .zip(fixed)
        .zip([machine.published_may_suspend, machine.published_may_block])
    {
        if fixed || (!term.possible() && published) {
            *term = true.into();
        } else {
            term.normalize();
        }
    }
    Ok(terms)
}

/// Reconstruct a closed body's direct and forwarded worker bounds even if the
/// received summary attempts to erase every projection of a synchronous selection.
pub(super) fn validate_body(
    module: &TerminalModule,
    machine: &TerminalMachine,
    application: &ClosedReachApplication,
) -> Result<(), &'static str> {
    let required =
        direct_with_forwarded(module, machine, &application.forwarded_calls, |position| {
            let ClosedReachParameter::Machine(binding) = application.parameter(position)? else {
                return None;
            };
            Some([
                binding.upper_bound_may_suspend,
                binding.upper_bound_may_block,
            ])
        })?;
    for (published, required) in [
        &application.suspension_dependency,
        &application.blocking_dependency,
    ]
    .into_iter()
    .zip(required)
    {
        if !published.concrete
            && (required.concrete
                || required
                    .parameters
                    .iter()
                    .any(|parameter| published.parameters.binary_search(parameter).is_err()))
        {
            return Err("closed callback dependency omits an operational effect of its body");
        }
    }
    Ok(())
}
