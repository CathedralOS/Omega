//! Suspension crossings of the lowered module.
//!
//! A call whose callee may suspend can park its caller. calls_and_outcomes.md,
//! "Suspension": "A suspension site binds the exact call, checked crossing,
//! callee, and commitment to the complete ordered live frontier." So every
//! such call operation is given a crossing, and the module states one site
//! and one plan for it. The frontier is read back from the finished module
//! (`terminal_semantics::suspension_frontier`), after every operation has
//! been emitted, so a plan describes the operations that exist and nothing
//! this lowering only intended.
//!
//! A terminator that calls is given none: the checker refuses a possibly
//! suspending call there by name, since a crossing is a property of an
//! operation.

use semantic_vocabulary::SuspensionCrossingId;
use terminal_psi::TerminalModule;
use terminal_semantics::suspension_frontier::{MachineFrontiers, call_may_suspend_in, call_site};

/// Marks every possibly suspending call operation of `module` with a
/// crossing, in machine, block and operation order, and publishes its site
/// and plan.
pub(crate) fn publish_crossings(module: &mut TerminalModule) -> Result<(), &'static str> {
    let mut callable_values: Option<
        Option<terminal_semantics::callable_values::CallableValueProgram<'_>>,
    > = None;
    let mut crossings = Vec::new();
    for (machine_position, machine) in module.machines.iter().enumerate() {
        for (block_position, block) in machine.blocks.iter().enumerate() {
            for (position, operation) in block.operations.iter().enumerate() {
                let resolved_callables = if operation.kind.callable_invocation().is_some() {
                    callable_values
                        .get_or_insert_with(|| {
                            terminal_semantics::callable_values::terminal_callable_values(module)
                                .ok()
                        })
                        .as_ref()
                } else {
                    None
                };
                if call_may_suspend_in(module, machine.id, operation, resolved_callables)
                    == Some(true)
                {
                    crossings.push((machine_position, block_position, position));
                }
            }
        }
    }
    if crossings.is_empty() {
        if module.execution.suspension_call_plan_count != 0
            || !module.execution.suspension_call_sites.is_empty()
            || !module.execution.suspension_call_plans.is_empty()
        {
            for machine in &mut module.machines {
                for block in &mut machine.blocks {
                    for operation in &mut block.operations {
                        operation.suspension_crossing = None;
                    }
                }
            }
            module.execution.suspension_call_plan_count = 0;
            module.execution.suspension_call_sites.clear();
            module.execution.suspension_call_plans.clear();
        }
        return Ok(());
    }
    if module.execution.suspension_call_plan_count != 0 {
        for machine in &mut module.machines {
            for block in &mut machine.blocks {
                for operation in &mut block.operations {
                    operation.suspension_crossing = None;
                }
            }
        }
    }
    for (ordinal, (machine, block, position)) in crossings.iter().enumerate() {
        let crossing = u64::try_from(ordinal)
            .ok()
            .and_then(|ordinal| ordinal.checked_add(1))
            .and_then(SuspensionCrossingId::new)
            .ok_or("a module has more suspension crossings than identities")?;
        module.machines[*machine].blocks[*block].operations[*position].suspension_crossing =
            Some(crossing);
    }
    let mut plans = Vec::with_capacity(crossings.len());
    for group in crossings.chunk_by(|left, right| left.0 == right.0) {
        let machine = &module.machines[group[0].0];
        let frontiers = MachineFrontiers::new(module, machine);
        for &(_, block, position) in group {
            let operation = &machine.blocks[block].operations[position];
            let crossing = operation
                .suspension_crossing
                .ok_or("a suspension crossing was not recorded on its operation")?;
            plans.push(frontiers.call_plan(operation.id, crossing)?);
        }
    }
    if plans.len() > 1 && !plans.is_sorted_by_key(|plan| (plan.operation, plan.crossing)) {
        plans.sort_by_key(|plan| (plan.operation, plan.crossing));
    }
    let sites = plans.iter().map(|plan| call_site(module, plan)).collect();
    module.execution.suspension_call_plan_count = u32::try_from(plans.len())
        .map_err(|_| "a module has more suspension plans than it can count")?;
    module.execution.suspension_call_sites = sites;
    module.execution.suspension_call_plans = plans;
    Ok(())
}
