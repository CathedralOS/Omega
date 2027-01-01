// Project a checked call closure onto the controller locations named in the
// installation's contracts. Summaries retain order and multiplicity. A path
// may only join another path with the same observable prefix.
use super::{
    Calls, InvocationSite, OperationKind, StaticInterruptOperation, TerminalMachine,
    TerminalModule, Terminator, operation_kind,
};
use terminal_semantics::plain_affine::completion_effects::{Location, Write, observed, required};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Action {
    Device(Write),
    Settle,
}

fn policy(body: &TerminalMachine) -> Result<Vec<Action>, String> {
    let mut actions: Vec<_> = required(body)?.into_iter().map(Action::Device).collect();
    actions.push(Action::Settle);
    Ok(actions)
}

pub(super) struct Policy {
    locations: Vec<Location>,
    limit: usize,
}

impl Policy {
    pub(super) fn new(
        module: &TerminalModule,
        registration: &super::TerminalInstalledInterruptRegistration,
    ) -> Result<Self, String> {
        let mut locations = Vec::new();
        let mut limit = 1;
        for callback in &registration.callbacks {
            let mut entries = module.machines.iter().filter(|body| {
                body.declaration.as_ref().is_some_and(|declaration| {
                    declaration.same_identity_as(
                        &module.identities,
                        &callback.body,
                        &module.identities,
                    )
                })
            });
            let (Some(body), None) = (entries.next(), entries.next()) else {
                return Err("completion policy has no unique installed entry".into());
            };
            let actions = policy(body)?;
            limit = limit.max(actions.len());
            for action in actions {
                if let Action::Device(Write(port, _)) = action {
                    locations.push(port);
                }
            }
        }
        locations.sort_unstable();
        locations.dedup();
        Ok(Self { locations, limit })
    }

    fn action(
        &self,
        module: &TerminalModule,
        body: &TerminalMachine,
        kind: &OperationKind,
    ) -> Result<Option<Action>, String> {
        if operation_kind(module, kind) == Some(StaticInterruptOperation::FinishCompletion) {
            return Ok(Some(Action::Settle));
        }
        Ok(observed(body, kind, Some(&self.locations))?.map(Action::Device))
    }

    pub(super) fn verify(
        &self,
        module: &TerminalModule,
        calls: &Calls<'_>,
        root: &TerminalMachine,
    ) -> Result<(), String> {
        let expected = policy(root)?;
        let mut summaries = calls.bodies.map(|_, _| None::<Vec<Action>>);
        let mut active = calls.bodies.map(|_, _| false);
        let mut stack = vec![(root.id, false)];
        while let Some((id, expanded)) = stack.pop() {
            if summaries.get(id).is_some_and(Option::is_some) {
                continue;
            }
            let visiting = active.get_mut(id).ok_or("missing controller path body")?;
            if !expanded {
                if *visiting {
                    return Err(format!("recursive controller path through {id:?}"));
                }
                *visiting = true;
                stack.push((id, true));
                stack.extend(
                    calls
                        .get(id)?
                        .iter()
                        .flat_map(|call| &call.callees)
                        .map(|&callee| (callee, false)),
                );
                continue;
            }
            *visiting = false;
            let body = module.machine(id).ok_or("arrival path lost its machine")?;
            let mut effects = Vec::new();
            for call in calls.get(id)? {
                for callee in &call.callees {
                    let summary = summaries
                        .get(*callee)
                        .and_then(Option::as_ref)
                        .ok_or("missing callee effect proof")?;
                    if !summary.is_empty() {
                        let site = call
                            .site
                            .ok_or("cleanup may change interrupt completion state")?;
                        effects.push((site, summary.as_slice()));
                    }
                }
            }
            effects.sort_unstable_by_key(|row| row.0);
            let summary = self
                .summarize(module, body, &effects)
                .map_err(|reason| format!("{id:?}: {reason}"))?;
            *summaries.get_mut(id).ok_or("missing summary slot")? = Some(summary);
        }
        let observed = summaries.get(root.id).and_then(Option::as_ref);
        if observed != Some(&expected) {
            return Err(format!(
                "arrival {:?} requires {expected:?}, observed {observed:?}",
                root.id
            ));
        }
        Ok(())
    }

    fn summarize(
        &self,
        module: &TerminalModule,
        body: &TerminalMachine,
        calls: &[(InvocationSite, &[Action])],
    ) -> Result<Vec<Action>, String> {
        let mut result = None;
        let mut incoming = vec![None; body.blocks.len()];
        let first = body.block_slot(body.entry).ok_or("missing entry block")?;
        incoming[first] = Some(Vec::new());
        let mut queue = vec![first];
        let apply = |trace: &mut Vec<Action>, site| {
            if let Ok(slot) = calls.binary_search_by_key(&site, |row| row.0) {
                trace.extend_from_slice(calls[slot].1);
            }
        };
        while let Some(slot) = queue.pop() {
            let block = &body.blocks[slot];
            let mut trace = incoming[slot].clone().ok_or("missing effect prefix")?;
            for op in &block.operations {
                if let Some(action) = self.action(module, body, &op.kind)? {
                    trace.push(action);
                }
                apply(&mut trace, InvocationSite::Operation(op.id));
                if trace.len() > self.limit {
                    return Err("repeated controller effect or settlement".into());
                }
            }
            match block.terminator {
                Terminator::InvokeNoNormal { edge, .. } => {
                    apply(&mut trace, InvocationSite::InvokeNoNormal(edge))
                }
                Terminator::ExternalCompletion { edge, .. } => {
                    apply(&mut trace, InvocationSite::ExternalCompletion(edge))
                }
                Terminator::Crash { .. } | Terminator::EliminateEmpty { .. } => continue,
                Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::PrivilegeExit { .. } => {}
            }
            let mut successors = block.terminator.successor_target_iter().peekable();
            if successors.peek().is_none() {
                if result.as_ref().is_some_and(|old| *old != trace) {
                    return Err("exits disagree on completion effects".into());
                }
                result = Some(trace);
                continue;
            }
            for next in successors {
                let target = body.block_slot(next).ok_or("missing successor")?;
                if let Some(old) = &incoming[target] {
                    if *old != trace {
                        return Err("paths disagree on completion effects".into());
                    }
                } else {
                    incoming[target] = Some(trace.clone());
                    queue.push(target);
                }
            }
        }
        Ok(result.unwrap_or_default())
    }
}
