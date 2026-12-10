use super::engine::{EffectObservations, Replay, ResultObservations, StorageFrame, Summary};
use super::*;

impl Replay<'_> {
    pub(crate) fn empty_interface_summary(&self, machine: &DescriptorMachine) -> Option<Summary> {
        if machine.returns.is_some() {
            return None;
        }
        for row in &machine.places {
            let DescriptorDefinition::Parameter {
                structural_type,
                access,
                ..
            } = row.definition
            else {
                continue;
            };
            if !self
                .slot_kind
                .writable_slots_indexed(&self.type_index, row.place, structural_type, access)?
                .is_empty()
                || self.slot_kind.may_write_indirect_contents_indexed(
                    &self.type_index,
                    structural_type,
                    &StructuralArgument {
                        place: row.place,
                        path: Vec::new(),
                        access,
                    },
                )
            {
                return None;
            }
        }
        let mut pending = Vec::new();
        let root_body = self.machine(machine.id)?;
        if !root_body.unresolved_contents_writes.is_empty() {
            return None;
        }
        self.validate_graph_cached(root_body)?;
        for (_, call) in root_body.known_invocations() {
            if call.argument_contents.iter().any(Option::is_none) {
                return None;
            }
            match &call.target {
                DescriptorInvocationTarget::Machine(callee) => {
                    if *callee != machine.id {
                        pending.push(*callee);
                    }
                }
                DescriptorInvocationTarget::PrepareWorker { .. } => {}
                DescriptorInvocationTarget::Provider {
                    invalidates_contents: effect,
                    ..
                } => {
                    if *effect {
                        return None;
                    }
                }
                DescriptorInvocationTarget::Public {
                    effects_machine,
                    realizations,
                    invalidates_contents: effect,
                    ..
                } => {
                    if *effect {
                        return None;
                    }
                    pending.extend(
                        effects_machine
                            .iter()
                            .copied()
                            .filter(|id| *id != machine.id),
                    );
                    pending.extend(realizations.iter().copied().filter(|id| *id != machine.id));
                }
            }
        }
        if !pending.is_empty() {
            let mut visited = std::collections::HashSet::<_, arena::BuildIndexHasher>::default();
            visited.insert(machine.id);
            while let Some(identity) = pending.pop() {
                if !visited.insert(identity) {
                    continue;
                }
                let known = self
                    .precomputed
                    .and_then(|table| table.get(identity.get() as usize))
                    .and_then(|slot| slot.get())
                    .and_then(|entry| entry.as_deref())
                    .or_else(|| {
                        self.summaries
                            .get(&identity)
                            .and_then(|entry| entry.as_deref())
                    });
                if let Some(summary) = known {
                    if summary.invalidates_contents {
                        return None;
                    }
                    continue;
                }
                let body = self.machine(identity)?;
                if !body.unresolved_contents_writes.is_empty() {
                    return None;
                }
                self.validate_graph_cached(body)?;
                for (_, call) in body.known_invocations() {
                    if call.argument_contents.iter().any(Option::is_none) {
                        return None;
                    }
                    match &call.target {
                        DescriptorInvocationTarget::Machine(callee) => pending.push(*callee),
                        DescriptorInvocationTarget::PrepareWorker { .. } => {}
                        DescriptorInvocationTarget::Provider {
                            invalidates_contents: effect,
                            ..
                        } => {
                            if *effect {
                                return None;
                            }
                        }
                        DescriptorInvocationTarget::Public {
                            effects_machine,
                            realizations,
                            invalidates_contents: effect,
                            ..
                        } => {
                            if *effect {
                                return None;
                            }
                            pending.extend(effects_machine);
                            pending.extend(realizations);
                        }
                    }
                }
            }
        }
        Some(Summary {
            result: ResultObservations::Observed {
                slots: None,
                contents: Vec::new(),
                unknown: Vec::new(),
            },
            result_cases: Default::default(),
            effects: EffectObservations::Observed(Vec::new()),
            invalidates_contents: false,
            storage_frame: StorageFrame::default(),
        })
    }
}
