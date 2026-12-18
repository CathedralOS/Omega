// Compute `NormalEffects` for an exported entry and its local callees in
// callee-first postorder, skipping guard constructors whose cleanup must stay
// attached at the call site.

use super::NormalEffects;
use crate::synchronization::{facts::Facts, selected::SelectedCall};
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_psi::{TargetMachineCallable, TerminalModule};

/// Compute each locally called body after its callees. Recursive calls have
/// no completed summary and therefore cannot establish a normal return.
pub(in crate::storage::synchronization) fn normal_effects(
    module: &TerminalModule,
    entry: MachineId,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Option<NormalEffects> {
    let entry_body = module.machine(entry)?;
    if let Some(result) = entry_body.result.structural()
        && module
            .structural_type(result.structural_type)?
            .nominal_cleanup
            .is_some()
    {
        return NormalEffects::returned_guard(module, entry_body);
    }

    let mut entry_ops = 0usize;
    let mut entry_callees = Vec::new();
    for op in entry_body.operations() {
        entry_ops += 1;
        if let Some(call) = op.declared_invocation()
            && let TargetMachineCallable::Machine(callee) = call.callee
        {
            // A local guard has to keep its cleanup attached until it is dropped.
            // The path interpreter handles those constructors at the call site.
            if let Some(result) = op.result.structural()
                && module
                    .structural_type(result.structural_type)?
                    .nominal_cleanup
                    .is_some()
            {
                continue;
            }
            entry_callees.push(callee);
        }
    }
    if entry_callees.is_empty() {
        if let Some(wait) = crate::synchronization::spin_wait(module, entry_body) {
            let mut effects = NormalEffects::default();
            effects.push(super::Effect::Wait(Box::new(wait)));
            return Some(effects);
        }
        let empty = Facts::default();
        return super::sequence::effects_in_body(module, entry_body, &boundary, &empty, entry_ops);
    }

    let mut seen = Facts::default();
    seen.insert(entry, ());
    let mut completed = Facts::default();
    let mut pending = Vec::with_capacity(entry_callees.len() + 1);
    pending.push((entry, true));
    pending.extend(entry_callees.into_iter().map(|callee| (callee, false)));
    let mut program_size = entry_ops;
    let mut order = Vec::new();
    while let Some((id, expanded)) = pending.pop() {
        if expanded {
            order.push(id);
            continue;
        }
        if seen.insert(id, ()).is_some() {
            continue;
        }
        let body = module.machine(id)?;
        pending.push((id, true));
        for op in body.operations() {
            program_size += 1;
            if let Some(call) = op.declared_invocation()
                && let TargetMachineCallable::Machine(callee) = call.callee
            {
                // A local guard has to keep its cleanup attached until it is dropped.
                // The path interpreter handles those constructors at the call site.
                if let Some(result) = op.result.structural()
                    && module
                        .structural_type(result.structural_type)?
                        .nominal_cleanup
                        .is_some()
                {
                    continue;
                }
                pending.push((callee, false));
            }
        }
    }
    for id in order {
        let body = module.machine(id)?;
        // A reply can write its signal only after the request wait returns.
        // Keep the complete retry in the same ordered summary as later writes.
        let effects = if let Some(wait) = crate::synchronization::spin_wait(module, body) {
            let mut effects = NormalEffects::default();
            effects.push(super::Effect::Wait(Box::new(wait)));
            Some(effects)
        } else {
            super::sequence::effects_in_body(module, body, &boundary, &completed, program_size)
        };
        completed.insert(id, effects);
    }
    completed.remove(&entry)?
}
