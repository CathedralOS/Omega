use super::engine::{EffectObservations, Replay, ResultObservations, StorageFrame, Summary};
use super::*;

struct VisitedMachines {
    inline: [u64; 4],
    overflow: Vec<u64>,
    sparse: Vec<MachineId>,
}

impl VisitedMachines {
    fn new() -> Self {
        Self {
            inline: [0; 4],
            overflow: Vec::new(),
            sparse: Vec::new(),
        }
    }

    fn insert(&mut self, id: MachineId) -> bool {
        let raw = id.get();
        if raw < 256 {
            let word = (raw >> 6) as usize;
            let bit = 1u64 << (raw & 63);
            let prev = self.inline[word];
            self.inline[word] = prev | bit;
            (prev & bit) == 0
        } else if raw < 4096 {
            let word = ((raw - 256) >> 6) as usize;
            let bit = 1u64 << (raw & 63);
            if word >= self.overflow.len() {
                self.overflow.resize(word + 1, 0);
            }
            let prev = self.overflow[word];
            self.overflow[word] = prev | bit;
            (prev & bit) == 0
        } else {
            match self.sparse.binary_search(&id) {
                Ok(_) => false,
                Err(pos) => {
                    self.sparse.insert(pos, id);
                    true
                }
            }
        }
    }
}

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
            let mut visited = VisitedMachines::new();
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

#[cfg(test)]
mod tests {
    use super::VisitedMachines;
    use semantic_vocabulary::MachineId;

    #[test]
    fn visited_machines_tracks_inline_overflow_and_sparse_ids() {
        let mut visited = VisitedMachines::new();
        for raw in [1u64, 63, 64, 255, 256, 512, 4095, 4096, 1_000_000] {
            let id = MachineId::new(raw).expect("nonzero machine id");
            assert!(visited.insert(id), "first insert of {raw} must succeed");
            assert!(
                !visited.insert(id),
                "duplicate insert of {raw} must be false"
            );
        }
    }
}
