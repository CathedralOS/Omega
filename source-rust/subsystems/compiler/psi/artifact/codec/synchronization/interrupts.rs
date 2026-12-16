//! Static interrupt scopes select local machines for both the scope helpers
//! and the installed hardware entries. Check those selections against the
//! bodies covered by the synchronization scan. Native admission still owns
//! Calling, installation, arrival and completion correspondence.

use terminal_psi::{
    CheckedBoundaryCallable, CheckedBoundaryExecution, ClosedReachArgument, OperationKind,
    TerminalCallbackApplication, TerminalModule,
};

fn selections(call: &CheckedBoundaryCallable) -> impl Iterator<Item = &ClosedReachArgument> {
    call.method_arguments
        .iter()
        .filter(|arg| matches!(arg, ClosedReachArgument::Machine { .. }))
}

fn selected(arg: &ClosedReachArgument, cb: &TerminalCallbackApplication) -> bool {
    matches!(arg, ClosedReachArgument::Machine { identity, contract_commitment }
        if cb.body.matches_selection(*identity, contract_commitment))
}

fn helpers_match(module: &TerminalModule) -> bool {
    // Only nominal helper binders produce rows. Installation ordinal zero
    // is a logical table predicate. The remaining binders select validation,
    // work and completion. Beginning completion selects just the controller.
    let mut helpers: Vec<_> = module.interfaces.callback_applications.iter().collect();
    let key = |cb: &&TerminalCallbackApplication| {
        (
            cb.registrar_machine,
            cb.registrar,
            cb.static_machine_ordinal,
        )
    };
    helpers.sort_unstable_by_key(key);
    let mut matched = 0;
    for machine in &module.machines {
        for op in machine.operations() {
            let OperationKind::BoundaryCall { boundary, .. } = op.kind else {
                continue;
            };
            let Some(callable) = module
                .boundary_machine(boundary)
                .and_then(|decl| decl.declaration.as_ref())
            else {
                continue;
            };
            let ordinals = match callable.execution {
                CheckedBoundaryExecution::StaticInterruptInstall => 1..=3,
                CheckedBoundaryExecution::StaticInterruptBeginCompletion => 0..=0,
                _ => continue,
            };
            for ordinal in ordinals {
                let Ok(i) = helpers.binary_search_by_key(&(machine.id, op.id, ordinal), key) else {
                    return false;
                };
                let helper = helpers[i];
                if helper.entry_admitted
                    || helper.boundary.is_some()
                    || helper.published_contract != helper.body.contract
                    || !selections(callable)
                        .nth(ordinal as usize)
                        .is_some_and(|arg| selected(arg, helper))
                {
                    return false;
                }
                matched += 1;
            }
        }
    }
    matched == helpers.len()
}

pub(super) fn reviewed(module: &TerminalModule) -> bool {
    let registrations = &module.interfaces.installed_interrupt_registrations;
    if registrations.is_empty()
        || terminal_wire::sealing::validate_installed_interrupts(module).is_err()
        || !helpers_match(module)
    {
        return false;
    }
    let mut bodies: Vec<_> = module
        .machines
        .iter()
        .filter_map(|m| m.declaration.as_ref())
        .collect();
    bodies.sort_unstable();
    let local = |cb: &TerminalCallbackApplication| {
        let i = bodies.partition_point(|decl| *decl < &cb.body);
        bodies.get(i).copied() == Some(&cb.body) && bodies.get(i + 1).copied() != Some(&cb.body)
    };
    if !module.interfaces.callback_applications.iter().all(local) {
        return false;
    }
    for registration in registrations {
        let Some(registrar) = module
            .boundary_machine(registration.registrar_boundary)
            .and_then(|decl| decl.declaration.as_ref())
        else {
            return false;
        };
        let mut entries = selections(registrar);
        for (ordinal, cb) in registration.callbacks.iter().enumerate() {
            let Some(inbound) = cb.boundary.and_then(|id| module.boundary_machine(id)) else {
                return false;
            };
            if !local(cb)
                || cb.static_machine_ordinal as usize != ordinal
                || !entries.next().is_some_and(|arg| selected(arg, cb))
                || module.identities.text(inbound.identity) != Some(cb.requirement.as_str())
                || inbound
                    .declaration
                    .as_ref()
                    .is_none_or(|decl| decl.source.contract != cb.published_contract)
            {
                return false;
            }
        }
        if entries.next().is_some() {
            return false;
        }
    }
    true
}
