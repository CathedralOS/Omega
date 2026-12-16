//! Review every crossing in a direct call graph before allowing a caller
//! to retain control, or a Build to wait for an issued dependency.
use super::{SynchronizationRow, first_unreviewed_with, operation, reviewed};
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
    waits: &[BuildCallSite],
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
    ) {
        return Err(format!(
            "Psi synchronization admission refused machine {machine}, tag {tag}"
        ));
    }
    Ok(())
}

/// A suspension annotation permits a park but does not cause one. A closed
/// graph of direct calls with only local operations and non-waiting atomics
/// stays on the caller. A local Build may additionally carry host requests.
/// Check every call, site and plan even when the table is empty.
pub(super) fn direct(module: &TerminalModule, waits: &[BuildCallSite]) -> bool {
    use terminal_psi::TerminalSuspensionCallTarget as Target;
    let execution = &module.execution;
    let plans = &execution.suspension_call_plans;
    let sites = &execution.suspension_call_sites;
    if plans.len() != execution.suspension_call_plan_count as usize
        || plans.len() != sites.len()
        || !execution.task_activation_demands.is_empty()
        || !execution.callables.descriptors.is_empty()
        || !module.interfaces.provider_candidates.is_empty()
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
            || machine
                .blocks
                .iter()
                .any(|block| matches!(block.terminator, Terminator::ExternalCompletion { .. }))
        {
            return false;
        }
        for instruction in machine.operations() {
            let target = match operation(&instruction.kind) {
                SynchronizationRow::BoundaryCall(boundary) if !waits.is_empty() => {
                    let site = BuildCallSite {
                        machine: machine.id,
                        operation: instruction.id,
                        boundary,
                    };
                    if pending.next_if_eq(&site).is_some() {
                        let Some(decl) = module.boundary_machine(boundary) else {
                            return false;
                        };
                        if decl.result != BoundaryMachineResult::Unit
                            || !matches!(
                                decl.declaration.as_ref().map(|c| c.execution),
                                Some(CheckedBoundaryExecution::Provider)
                            )
                        {
                            return false;
                        }
                        Some(Target::Boundary(boundary))
                    } else {
                        None
                    }
                }
                // Activation-local storage has independent custody, backing
                // and release checks. Only direct calls can transfer control.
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
                _ => return false,
            };
            let (target, crossing) = match (target, instruction.suspension_crossing) {
                (Some(target), Some(crossing)) => (target, crossing),
                (None, None) => continue,
                _ => return false,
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
            covered[index] = true;
        }
    }
    pending.next().is_none() && covered.into_iter().all(|present| present)
}
