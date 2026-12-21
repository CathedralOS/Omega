// Validates static interrupt scopes and their helper/hardware callback
// selections against the bodies covered by the synchronization scan.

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
            // A missing application at an unrelated registrar must remain
            // visible even in a module with a complete interrupt scope.
            if module
                .boundary_calling_abi(boundary)
                .is_ok_and(super::has_callbacks)
                && !module
                    .interfaces
                    .installed_interrupt_registrations
                    .iter()
                    .any(|r| r.registrar_boundary == boundary || r.installer == boundary)
            {
                return false;
            }
            let Some(callable) = module
                .boundary_machine(boundary)
                .and_then(|decl| decl.declaration.as_ref())
            else {
                continue;
            };
            // Install ordinal 0 is a logical table predicate, so nominal helper
            // binders occupy 1..=3 (validation, work, completion); begin-completion
            // binds only the controller at ordinal 0.
            let ordinals = match callable.execution {
                CheckedBoundaryExecution::StaticInterruptInstall => 1..=3,
                CheckedBoundaryExecution::StaticInterruptBeginCompletion => 0..=0,
                CheckedBoundaryExecution::Provider
                | CheckedBoundaryExecution::NumericPrimitive
                | CheckedBoundaryExecution::LayoutTargetFacts
                | CheckedBoundaryExecution::OwnedActivation(_)
                | CheckedBoundaryExecution::HostedPrimitive { .. }
                | CheckedBoundaryExecution::AccessInitialize
                | CheckedBoundaryExecution::AccessMoveOut
                | CheckedBoundaryExecution::AccessRelocate
                | CheckedBoundaryExecution::AccessView
                | CheckedBoundaryExecution::EmptyRunRelease
                | CheckedBoundaryExecution::RunPartition(_)
                | CheckedBoundaryExecution::RunSlice(_)
                | CheckedBoundaryExecution::ByteRun(_)
                | CheckedBoundaryExecution::ZeroedRun { .. }
                | CheckedBoundaryExecution::CoreResident(_)
                | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                | CheckedBoundaryExecution::CoreEach(_)
                | CheckedBoundaryExecution::StaticInterruptContext
                | CheckedBoundaryExecution::StaticInterruptFinishCompletion
                | CheckedBoundaryExecution::StaticInterruptArrivalFrame
                | CheckedBoundaryExecution::AlphaConsoleReadByte
                | CheckedBoundaryExecution::AlphaConsoleWriteByte => continue,
            };
            for ordinal in ordinals {
                let Ok(i) = helpers.binary_search_by_key(&(machine.id, op.id, ordinal), key) else {
                    return false;
                };
                let helper = helpers[i];
                if helper.entry_admitted
                    || helper.boundary.is_some()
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
        .filter_map(|m| m.declaration.as_ref().map(|decl| (decl, m)))
        .collect();
    bodies.sort_unstable_by_key(|&(decl, _)| decl);
    let local = |cb: &TerminalCallbackApplication| {
        let i = bodies.partition_point(|&(decl, _)| decl < &cb.body);
        let &(decl, body) = bodies.get(i)?;
        (decl == &cb.body && bodies.get(i + 1).is_none_or(|&(next, _)| next != decl))
            .then_some(body)
    };
    for helper in &module.interfaces.callback_applications {
        let Some(body) = local(helper) else {
            return false;
        };
        // A helper carries the original contract. Lowering commits its
        // inferred writes into the selected body and closed machine argument.
        let Ok(frame) =
            terminal_semantics::borrowed_storage::portable_write_frame(module, &body.contract)
        else {
            return false;
        };
        if terminal_psi::commit_published_write_frame(helper.published_contract, frame.as_deref())
            != helper.body.contract
        {
            return false;
        }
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
            if local(cb).is_none()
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
