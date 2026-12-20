// Verifies every suspension crossing and call plan in a closed call graph for
// caller-owned transfers, portable provider calls, and local Build waits.
use super::{SynchronizationRow, first_unreviewed_with, operation, reviewed};
use crate::BuildTransfer;
use semantic_vocabulary::source_selections::BuildCallSite;
use terminal_psi::{
    BoundaryMachineResult, CheckedBoundaryExecution, TargetMachineCallable, TerminalModule,
    Terminator,
};

/// A Build can wait for the coordinator at the exact dependency requests
/// issued by the source compiler. Keep the ordinary projection unchanged.
/// Only the local Build invocation may settle its suspension rows this way.
pub(crate) fn review_build_waits(
    module: &TerminalModule,
    waits: &[BuildTransfer],
) -> Result<(), String> {
    let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
        return Err("a Build wait requires an entry machine".into());
    };
    if waits.is_empty()
        || module.identities.invocation_scope().is_none()
        || !module
            .machine(entry)
            .is_some_and(|machine| machine.published_may_suspend)
        || !direct(module, waits)
    {
        return Err("Build dependency waits do not match the checked suspension graph".into());
    }
    // The graph above accounts for the suspension table, the crossings and
    // the may-suspend declarations. Review every other obligation as usual.
    if let Some((machine, tag)) = first_unreviewed_with(
        module,
        module.entry,
        |row| reviewed(row) || matches!(row, SynchronizationRow::Other(121)),
        |_| false,
        false,
        false,
        false,
    ) {
        return Err(format!(
            "Psi synchronization admission refused machine {machine}, tag {tag}"
        ));
    }
    Ok(())
}

/// A suspension annotation permits a park but does not cause one. A closed
/// graph of local calls with only local operations and non-waiting atomics
/// stays on the caller. A local Build may additionally carry host requests.
/// Check every call, site and plan even when the table is empty.
pub(super) fn direct(module: &TerminalModule, waits: &[BuildTransfer]) -> bool {
    review_crossings(module, waits, false)
}

/// Publication can retain an open provider requirement. Execution still
/// needs its own installation and transfer review. Recompute every plan
/// here, including the caller's live loans, before sealing the module.
pub(super) fn portable_provider_calls(module: &TerminalModule) -> bool {
    review_crossings(module, &[], true)
}

/// Admits an image whose suspending provider crossings are strictly
/// unreachable from `root`, while still recomputing and verifying every
/// crossing, plan, and site in the module via [`portable_provider_calls`].
pub fn dormant_portable_provider_calls(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> bool {
    use terminal_semantics::suspension_frontier::call_may_suspend;
    let Some(TargetMachineCallable::Machine(entry_id)) = root else {
        return false;
    };
    if !module.machines.iter().any(|body| body.id == entry_id) {
        return false;
    }
    let mut ids: Vec<_> = module
        .machines
        .iter()
        .enumerate()
        .map(|(slot, body)| (body.id, slot))
        .collect();
    ids.sort_unstable();
    let lookup = |id| {
        ids.binary_search_by_key(&id, |(key, _)| *key)
            .ok()
            .map(|index| ids[index].1)
    };
    let Some(entry_slot) = lookup(entry_id) else {
        return false;
    };
    let mut live = vec![false; module.machines.len()];
    let mut pending = vec![entry_slot];
    let mut catalog_expanded = false;
    while let Some(slot) = pending.pop() {
        if std::mem::replace(&mut live[slot], true) {
            continue;
        }
        let body = &module.machines[slot];
        if body.declared_must_suspend || body.declared_must_block || body.published_may_suspend {
            return false;
        }
        for instruction in body.operations() {
            if instruction.suspension_crossing.is_some() {
                return false;
            }
            match operation(&instruction.kind) {
                SynchronizationRow::BoundaryCall(boundary) => {
                    if call_may_suspend(module, instruction) != Some(false) {
                        return false;
                    }
                    for candidate in &module.interfaces.provider_candidates {
                        if candidate.boundary == boundary {
                            let Some(target_slot) = lookup(candidate.candidate) else {
                                return false;
                            };
                            pending.push(target_slot);
                        }
                    }
                }
                SynchronizationRow::CatalogCall if !catalog_expanded => {
                    catalog_expanded = true;
                    for descriptor in &module.execution.callables.descriptors {
                        let Some(target_slot) = lookup(descriptor.machine) else {
                            return false;
                        };
                        pending.push(target_slot);
                    }
                }
                SynchronizationRow::CatalogCall
                | SynchronizationRow::Other(_)
                | SynchronizationRow::AddressBorrow
                | SynchronizationRow::MutabilityUpgrade
                | SynchronizationRow::MayBlock
                | SynchronizationRow::CallerTransfer
                | SynchronizationRow::Atomic(_)
                | SynchronizationRow::Fence(_)
                | SynchronizationRow::ProcessExit(_) => {}
            }
            if let Some(callee) = instruction.kind.direct_callee() {
                let Some(target_slot) = lookup(callee) else {
                    return false;
                };
                pending.push(target_slot);
            }
        }
    }
    portable_provider_calls(module)
}

// Recomputes `MachineFrontiers` plans when providers or callable descriptors
// are present, and requires a 1:1 bijection between `suspension_crossing`
// operations and entries in `suspension_call_plans` / `suspension_call_sites`.
fn review_crossings(module: &TerminalModule, waits: &[BuildTransfer], portable: bool) -> bool {
    use terminal_psi::TerminalSuspensionCallTarget as Target;
    use terminal_semantics::callable_values::terminal_callable_values;
    use terminal_semantics::suspension_frontier::{MachineFrontiers, call_may_suspend, call_site};
    let origins = std::cell::LazyCell::new(|| terminal_callable_values(module));
    let mut has_provider_crossing = false;
    let execution = &module.execution;
    let plans = &execution.suspension_call_plans;
    let sites = &execution.suspension_call_sites;
    if plans.len() != execution.suspension_call_plan_count as usize
        || plans.len() != sites.len()
        || (!execution.task_activation_demands.is_empty()
            && (!portable || !fixed_applications(module)))
        || execution
            .callables
            .descriptors
            .iter()
            .any(|descriptor| module.machine(descriptor.machine).is_none())
        || module
            .interfaces
            .provider_candidates
            .iter()
            .any(|candidate| {
                !waits.is_empty()
                    || module.machine(candidate.candidate).is_none()
                    || module.boundary_machine(candidate.boundary).is_none()
            })
        || !module.interfaces.callback_applications.is_empty()
        || !module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
    {
        return false;
    }
    let mut covered = vec![false; plans.len()];
    let mut pending = waits.iter().copied().peekable();
    for machine in &module.machines {
        if machine.declared_must_suspend
            || machine.declared_must_block
            || machine.blocks.iter().any(|block| match block.terminator {
                Terminator::ExternalCompletion {
                    boundary,
                    kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                    ..
                } => {
                    !waits.is_empty()
                        || SynchronizationRow::ProcessExit(boundary)
                            .exit_requirement(module)
                            .is_none()
                }
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => false,
            })
        {
            return false;
        }
        let frontiers = std::cell::LazyCell::new(|| MachineFrontiers::new(module, machine));
        for instruction in machine.operations() {
            let target = match operation(&instruction.kind) {
                SynchronizationRow::BoundaryCall(boundary) if waits.is_empty() => {
                    let Some(requirement) = module.boundary_machine(boundary) else {
                        return false;
                    };
                    if !portable
                        && terminal_semantics::descriptor_results::selected_checked_provider_body(
                            module,
                            requirement,
                        )
                        .is_none()
                    {
                        return false;
                    }
                    let Some(declaration) = requirement.declaration.as_ref() else {
                        return false;
                    };
                    if portable
                        && !execution.task_activation_demands.is_empty()
                        && module.activation_operation(boundary).is_some()
                    {
                        if instruction.suspension_crossing.is_some() {
                            return false;
                        }
                        continue;
                    }
                    if !matches!(declaration.execution, CheckedBoundaryExecution::Provider) {
                        return false;
                    }
                    match call_may_suspend(module, instruction) {
                        Some(true) => {
                            has_provider_crossing = true;
                            Some(Target::Boundary(boundary))
                        }
                        Some(false) => None,
                        None => return false,
                    }
                }
                SynchronizationRow::BoundaryCall(boundary) if !waits.is_empty() => {
                    let site = BuildCallSite {
                        machine: machine.id,
                        operation: instruction.id,
                        boundary,
                    };
                    if let Some(transfer) = pending.next_if(|transfer| transfer.site() == site) {
                        let Some(decl) = module.boundary_machine(boundary) else {
                            return false;
                        };
                        if (matches!(transfer, BuildTransfer::Wait(_))
                            && decl.result != BoundaryMachineResult::Unit)
                            || !matches!(
                                decl.declaration.as_ref().map(|c| c.execution),
                                Some(CheckedBoundaryExecution::Provider)
                            )
                        {
                            return false;
                        }
                        match transfer {
                            BuildTransfer::Wait(_) => Some(Target::Boundary(boundary)),
                            BuildTransfer::Request(_) => None,
                        }
                    } else {
                        None
                    }
                }
                SynchronizationRow::CatalogCall if waits.is_empty() => {
                    let Some(call) = instruction.kind.callable_invocation() else {
                        return false;
                    };
                    let Ok(values) = &*origins else {
                        return false;
                    };
                    let entry_closed_callables = matches!(
                        module.entry,
                        Some(TargetMachineCallable::Machine(entry_id))
                            if module.machine(entry_id).is_some_and(|entry_machine| {
                                entry_machine.parameters.iter().all(|param| {
                                    !matches!(
                                        param.scalar_type,
                                        semantic_vocabulary::ScalarType::Callable(_)
                                    )
                                }) && entry_machine.structural_parameters.is_empty()
                            })
                    );
                    let mut suspends = false;
                    if let Some(descriptors) =
                        values.closed_descriptors(machine.id, call.callee, call.contract)
                    {
                        for id in &descriptors {
                            let Some(body) = execution
                                .callables
                                .descriptor(*id)
                                .and_then(|descriptor| module.machine(descriptor.machine))
                            else {
                                return false;
                            };
                            suspends |= body.published_may_suspend;
                        }
                    } else if entry_closed_callables
                        && let Ok(selected) =
                            terminal_semantics::callable_values::resolve_callable_value(
                                values,
                                terminal_semantics::callable_values::CallableValueQuery::Scalar {
                                    machine: machine.id,
                                    value: call.callee,
                                    contract: call.contract,
                                },
                            )
                        && selected.unresolved_ceilings.is_empty()
                        && (!selected.descriptors.is_empty() || !selected.inputs.is_empty())
                    {
                        for id in &selected.descriptors {
                            let Some(body) = execution
                                .callables
                                .descriptor(*id)
                                .and_then(|descriptor| module.machine(descriptor.machine))
                            else {
                                return false;
                            };
                            suspends |= body.published_may_suspend;
                        }
                        for input in &selected.inputs {
                            let Some(contract) = execution.callables.contract(input.contract)
                            else {
                                return false;
                            };
                            suspends |= contract.envelope.suspends;
                        }
                    } else {
                        return false;
                    }
                    if !suspends && instruction.suspension_crossing.is_some() {
                        suspends = terminal_semantics::suspension_frontier::call_may_suspend_in(
                            module,
                            machine.id,
                            instruction,
                            Some(values),
                        ) == Some(true);
                    }
                    suspends.then_some(Target::Callable {
                        callee: call.callee,
                        contract: call.contract,
                    })
                }
                // Activation-local storage has independent custody, backing
                // and release checks. Direct calls use the published local contract.
                SynchronizationRow::Other(0 | 125 | 126) | SynchronizationRow::Atomic(_) => {
                    if let Some(callee) = instruction.kind.direct_callee() {
                        let Some(target) = module.machine(callee) else {
                            return false;
                        };
                        target
                            .published_may_suspend
                            .then_some(Target::Machine(callee))
                    } else {
                        None
                    }
                }
                SynchronizationRow::Other(_)
                | SynchronizationRow::AddressBorrow
                | SynchronizationRow::MutabilityUpgrade
                | SynchronizationRow::MayBlock
                | SynchronizationRow::CallerTransfer
                | SynchronizationRow::Fence(_)
                | SynchronizationRow::CatalogCall
                | SynchronizationRow::BoundaryCall(_)
                | SynchronizationRow::ProcessExit(_) => return false,
            };
            let (target, crossing) = match (target, instruction.suspension_crossing) {
                (Some(target), Some(crossing)) => (target, crossing),
                (None, None) => continue,
                (Some(_), None) | (None, Some(_)) => return false,
            };
            let key = (instruction.id, crossing);
            let Ok(index) =
                plans.binary_search_by_key(&key, |plan| (plan.operation, plan.crossing))
            else {
                return false;
            };
            let site = &sites[index];
            if !machine.published_may_suspend
                || covered[index]
                || (site.operation, site.crossing) != key
                || site.target != target
                || plans[index].target != site.target
            {
                return false;
            }
            if portable
                || !module.interfaces.provider_candidates.is_empty()
                || !execution.callables.descriptors.is_empty()
            {
                let Ok(expected) = frontiers.call_plan(instruction.id, crossing) else {
                    return false;
                };
                if plans[index] != expected || *site != call_site(module, &expected) {
                    return false;
                }
            }
            covered[index] = true;
        }
    }
    (!portable || has_provider_crossing)
        && pending.next().is_none()
        && covered.into_iter().all(|present| present)
}

/// A fixed worker that cannot park has no suspension frontier of its own.
/// Verify its complete demand separately from the provider crossings. This
/// evidence is only for publication, never for installing a provider.
fn fixed_applications(module: &TerminalModule) -> bool {
    use terminal_psi::{TerminalActivationOrigin, TerminalActivationStorage};
    use terminal_semantics::calls::owned_activation::{
        caller_demand, preparation_for, prepare_shape, step_shape,
    };
    let demands = &module.execution.task_activation_demands;
    let mut covered = vec![false; demands.len()];
    for boundary in &module.interfaces.boundary_machines {
        if !matches!(
            boundary
                .declaration
                .as_ref()
                .map(|checked| checked.execution),
            Some(CheckedBoundaryExecution::OwnedActivation(_))
        ) {
            continue;
        }
        if module.activation_operation(boundary.id).is_none() {
            return false;
        }
        if let Ok(prepared) = prepare_shape(module, boundary) {
            let selected = prepared.selected;
            let Some(index) = demands
                .iter()
                .position(|demand| demand.origin == TerminalActivationOrigin::Caller(selected))
            else {
                return false;
            };
            let demand = &demands[index];
            if covered[index]
                || selected.storage != TerminalActivationStorage::Fixed
                || demand.may_block
                || demand.may_suspend
                || demand.cancellation_required
                || !demand.crossings.is_empty()
                || demand
                    .frames
                    .iter()
                    .any(|frame| frame.may_suspend || !frame.unresolved_calls.is_empty())
                || caller_demand(module, selected).as_ref() != Ok(demand)
            {
                return false;
            }
            covered[index] = true;
        } else {
            let Ok(step) = preparation_for(module, boundary)
                .and_then(|preparation| step_shape(module, boundary, preparation))
            else {
                return false;
            };
            if step.selected.storage != TerminalActivationStorage::Fixed {
                return false;
            }
        }
    }
    covered.into_iter().all(|matched| matched)
}
