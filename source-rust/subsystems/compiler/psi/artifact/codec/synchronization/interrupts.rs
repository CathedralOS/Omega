//! Static interrupt scopes select local machines for both the scope helpers
//! and the installed hardware entries. Check those selections against the
//! bodies covered by the synchronization scan. Native admission still owns
//! Calling, installation, arrival and completion correspondence.

use terminal_psi::{
    CheckedBoundaryExecution, OperationKind, TerminalCallbackApplication, TerminalModule,
};

pub(super) fn reviewed(module: &TerminalModule) -> bool {
    let registrations = &module.interfaces.installed_interrupt_registrations;
    if registrations.is_empty()
        || terminal_wire::sealing::validate_installed_interrupts(module).is_err()
    {
        return false;
    }

    // Each install selects the validator, work and completion machines.
    // Ordinal zero is the logical table predicate. Beginning completion
    // selects just the completion machine at ordinal zero.
    let mut expected = Vec::new();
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
            expected.extend(ordinals.map(|ordinal| (machine.id, op.id, ordinal)));
        }
    }
    let helpers = &module.interfaces.callback_applications;
    if expected.len() != helpers.len() {
        return false;
    }
    let mut selected = Vec::with_capacity(helpers.len());
    for helper in helpers {
        if helper.entry_admitted
            || helper.boundary.is_some()
            || helper.published_contract != helper.body.contract
        {
            return false;
        }
        selected.push((
            helper.registrar_machine,
            helper.registrar,
            helper.static_machine_ordinal,
        ));
    }
    expected.sort_unstable();
    selected.sort_unstable();
    if selected != expected {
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
        bodies.get(i) == Some(&&cb.body) && bodies.get(i + 1) != Some(&&cb.body)
    };
    helpers.iter().all(local)
        && registrations.iter().all(|registration| {
            registration.callbacks.iter().all(|cb| {
                local(cb)
                    && cb
                        .boundary
                        .and_then(|id| module.boundary_machine(id))
                        .is_some_and(|inbound| {
                            module.identities.text(inbound.identity)
                                == Some(cb.requirement.as_str())
                                && inbound.declaration.as_ref().is_some_and(|decl| {
                                    decl.source.contract == cb.published_contract
                                })
                        })
            })
        })
}
