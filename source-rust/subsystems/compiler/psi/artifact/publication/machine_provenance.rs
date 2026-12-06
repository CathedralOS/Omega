use semantic_vocabulary::MachineId;
use source_text::SourceSpan;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TerminalMachineProvenance {
    machines: Vec<(MachineId, (String, Option<SourceSpan>))>,
    callers: Vec<(MachineId, MachineId)>,
}

impl TerminalMachineProvenance {
    fn machine_entry(&self, machine: MachineId) -> Option<&(String, Option<SourceSpan>)> {
        self.machines
            .binary_search_by_key(&machine, |&(id, _)| id)
            .ok()
            .map(|index| &self.machines[index].1)
    }

    fn caller_entry(&self, machine: MachineId) -> Option<MachineId> {
        self.callers
            .binary_search_by_key(&machine, |&(id, _)| id)
            .ok()
            .map(|index| self.callers[index].1)
    }

    pub fn for_root(
        &self,
        module: &terminal_psi::TerminalModule,
        entry: MachineId,
        name: Option<(&str, Option<SourceSpan>)>,
    ) -> Self {
        let mut provenance = Self {
            machines: self.machines.clone(),
            callers: Vec::new(),
        };
        if let Some((name, span)) = name {
            match provenance
                .machines
                .binary_search_by_key(&entry, |&(id, _)| id)
            {
                Ok(index) => provenance.machines[index].1 = (name.to_owned(), span),
                Err(index) => provenance
                    .machines
                    .insert(index, (entry, (name.to_owned(), span))),
            }
        }
        let mut pending = std::collections::VecDeque::from([entry]);
        let mut visited = vec![entry];
        while let Some(current) = pending.pop_front() {
            let Some(body) = module
                .execution
                .unoptimized_behavior
                .iter()
                .find(|body| body.machine == current)
            else {
                continue;
            };
            for operation in &body.operations {
                let mut visit = |callee| {
                    if let Err(index) = visited.binary_search(&callee) {
                        visited.insert(index, callee);
                        provenance.record_caller(callee, current);
                        pending.push_back(callee);
                    }
                };
                match operation {
                    terminal_psi::UnoptimizedBehaviorOperation::Invocation { callee, .. }
                    | terminal_psi::UnoptimizedBehaviorOperation::NominalCleanup {
                        callee, ..
                    } => visit(*callee),
                    terminal_psi::UnoptimizedBehaviorOperation::BoundaryInvocation {
                        boundary,
                        ..
                    } => {
                        for candidate in module
                            .interfaces
                            .provider_candidates
                            .iter()
                            .filter(|candidate| candidate.boundary == *boundary)
                        {
                            visit(candidate.candidate);
                        }
                    }
                    _ => {}
                }
            }
        }
        provenance
    }

    pub fn name(&mut self, machine: MachineId, name: String, span: Option<SourceSpan>) {
        if let Err(index) = self.machines.binary_search_by_key(&machine, |&(id, _)| id) {
            self.machines.insert(index, (machine, (name, span)));
        }
    }

    pub fn record_caller(&mut self, machine: MachineId, caller: MachineId) {
        if let Err(index) = self.callers.binary_search_by_key(&machine, |&(id, _)| id) {
            self.callers.insert(index, (machine, caller));
        }
    }

    fn named_ancestor(
        &self,
        machine: MachineId,
    ) -> Option<(MachineId, &(String, Option<SourceSpan>))> {
        let mut current = machine;
        for _ in 0..=self.callers.len() {
            if let Some(named) = self.machine_entry(current) {
                return Some((current, named));
            }
            current = self.caller_entry(current)?;
        }
        None
    }

    pub fn exact_name(&self, machine: MachineId) -> Option<&str> {
        self.machine_entry(machine).map(|(name, _)| name.as_str())
    }

    pub fn label(&self, machine: MachineId) -> String {
        match self.named_ancestor(machine) {
            Some((named, (name, _))) if named == machine => {
                format!("machine `{name}` (Terminal machine {machine})")
            }
            Some((named, (name, _))) => format!(
                "Terminal machine {machine}, reached through machine `{name}` (Terminal machine {named})"
            ),
            None => format!("Terminal machine {machine}"),
        }
    }

    pub fn source_span(&self, machine: MachineId) -> Option<SourceSpan> {
        let (_, (_, span)) = self.named_ancestor(machine)?;
        *span
    }
}

#[cfg(test)]
mod tests {
    use super::TerminalMachineProvenance;
    use semantic_vocabulary::{BlockId, InvocationSite, MachineId, OperationId};
    use terminal_psi::{TerminalModule, UnoptimizedBehaviorOperation, UnoptimizedMachineBehavior};

    #[test]
    fn root_attribution_uses_retained_edges_without_source_or_live_bodies() {
        let entry = MachineId::new(1).unwrap();
        let helper = MachineId::new(2).unwrap();
        let cleanup = MachineId::new(3).unwrap();
        let other = MachineId::new(4).unwrap();
        let block = BlockId::new(1).unwrap();
        let site = InvocationSite::Operation(OperationId::new(1).unwrap());
        let mut module = TerminalModule::declarations();
        module.execution.unoptimized_behavior = vec![
            UnoptimizedMachineBehavior {
                machine: entry,
                operations: vec![UnoptimizedBehaviorOperation::Invocation {
                    block,
                    site,
                    callee: helper,
                }],
            },
            UnoptimizedMachineBehavior {
                machine: helper,
                operations: vec![
                    UnoptimizedBehaviorOperation::Invocation {
                        block,
                        site,
                        callee: entry,
                    },
                    UnoptimizedBehaviorOperation::NominalCleanup {
                        block,
                        callee: cleanup,
                    },
                ],
            },
            UnoptimizedMachineBehavior {
                machine: other,
                operations: Vec::new(),
            },
        ];
        let mut names = TerminalMachineProvenance::default();
        names.name(entry, "generic declaration label".into(), None);
        let rooted = names.for_root(&module, entry, Some(("selected application", None)));
        assert!(rooted.label(cleanup).contains("selected application"));
        assert!(!rooted.label(other).contains("selected application"));
        let another = names.for_root(&module, other, Some(("other application", None)));
        assert!(!another.label(cleanup).contains("selected application"));
        assert!(!another.label(cleanup).contains("other application"));
        assert!(
            names.label(entry).contains("generic declaration label"),
            "rooting mutated shared names"
        );
    }
}
