// Support module collecting private callback, worker, and installed-interrupt entry roots for `AdmittedLoweringFacts`.
use super::AdmittedLoweringFacts;
use terminal_semantics::callable_values::{CallableInvocationRoot, CallableInvocationRoots};

impl AdmittedLoweringFacts {
    /// Collect the private callback, worker, and interrupt entry roots installed by each boundary call.
    pub fn private_entry_roots(&self) -> Result<CallableInvocationRoots, String> {
        self.private_entry_roots_for_machines(
            self.module().machines.iter().map(|machine| machine.id),
        )
    }

    /// Collect the private callback, worker, and interrupt entry roots installed by
    /// boundary calls in `machines` (matching a lowered plan's function scope).
    pub fn private_entry_roots_for_machines(
        &self,
        machines: impl IntoIterator<Item = semantic_vocabulary::MachineId>,
    ) -> Result<CallableInvocationRoots, String> {
        let module = self.module();
        let selected = select_root_machines(module, machines)?;
        let helpers = self.installed_interrupts().helpers();
        let callbacks = self.native_callbacks().callbacks();
        let interrupt_entries = self.installed_interrupts().entries();
        if self.native_execution_scope.is_none()
            && helpers.is_empty()
            && callbacks.is_empty()
            && interrupt_entries.is_empty()
        {
            return Ok(CallableInvocationRoots::new());
        }
        let installed_helpers = if helpers.is_empty() {
            Vec::new()
        } else {
            provider_correspondence::CallbackProviderDeclarations::installed_helper_roots(module)
        };
        let mut roots = CallableInvocationRoots::new();
        for machine in selected {
            for operation in machine.blocks.iter().flat_map(|block| &block.operations) {
                let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = operation.kind
                else {
                    continue;
                };
                let mut entries = Vec::new();
                if let Some(worker) = self
                    .native_execution_scope
                    .as_ref()
                    .and_then(|scope| scope.prepared_worker(boundary))
                {
                    entries.push(worker.shape().selected.entry_machine);
                }
                // Admission owns which helper operations can execute. Ignore an
                // unused proposal; retain the admitted helper's exact declarations.
                if !helpers.is_empty()
                    && helpers.iter().any(|helper| {
                        helper.installation_machine() == machine.id
                            && helper.installation() == operation.id
                    })
                {
                    let index = installed_helpers
                        .binary_search_by_key(&(machine.id, operation.id), |(operation, _)| {
                            *operation
                        })
                        .map_err(|_| {
                            "admitted interrupt installation lost its exact checked helper declarations"
                        })?;
                    entries.extend(
                        installed_helpers[index]
                            .1
                            .as_ref()
                            .map_err(Clone::clone)?
                            .iter()
                            .copied(),
                    );
                }
                if !callbacks.is_empty() {
                    entries.extend(
                        callbacks
                            .iter()
                            .filter(|callback| {
                                callback.registrar_machine == machine.id
                                    && callback.terminal_operation == operation.id
                            })
                            .map(|callback| callback.entry().machine()),
                    );
                }
                if !interrupt_entries.is_empty() {
                    entries.extend(
                        interrupt_entries
                            .iter()
                            .filter(|entry| {
                                entry.machine == machine.id && entry.operation == operation.id
                            })
                            .map(|entry| entry.entry().machine()),
                    );
                }
                if !entries.is_empty() {
                    if entries.len() > 1 {
                        entries.sort_unstable();
                        entries.dedup();
                    }
                    roots.push(CallableInvocationRoot {
                        caller: machine.id,
                        operation: operation.id,
                        entries,
                    });
                }
            }
        }
        if roots.len() > 1 {
            roots.sort_unstable_by_key(|row| (row.caller, row.operation));
            if roots.windows(2).any(|pair| {
                (pair[0].caller, pair[0].operation) == (pair[1].caller, pair[1].operation)
            }) {
                return Err("callable entry roots have ambiguous registrar occurrences".into());
            }
        }
        Ok(roots)
    }
}

fn select_root_machines(
    module: &terminal_psi::TerminalModule,
    machines: impl IntoIterator<Item = semantic_vocabulary::MachineId>,
) -> Result<Vec<&terminal_psi::TerminalMachine>, String> {
    let mut selected: Vec<semantic_vocabulary::MachineId> = machines.into_iter().collect();
    if selected.len() > 1 {
        selected.sort_unstable();
        selected.dedup();
    }
    selected
        .into_iter()
        .map(|machine_id| {
            module.machine(machine_id).ok_or_else(|| {
                "private entry root caller is absent from the retained module".into()
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::select_root_machines;
    use semantic_vocabulary::MachineId;

    fn empty_machine(id: u64) -> terminal_psi::TerminalMachine {
        terminal_psi::TerminalMachine {
            id: MachineId::new(id).expect("nonzero machine id"),
            attachment: None,
            structural_places: Vec::new(),
            call_formations: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            entry: semantic_vocabulary::BlockId::new(1).expect("nonzero block id"),
            blocks: Vec::new(),
            ranked_scc: None,
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            contract: terminal_psi::MachineContract::empty(
                semantic_vocabulary::ContractId::new(id).expect("nonzero contract id"),
            ),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        }
    }

    #[test]
    fn root_machine_selection_scopes_to_requested_subset_and_rejects_absent_machines() {
        let mut module = terminal_psi::TerminalModule::declarations();
        module.machines.push(empty_machine(1));
        module.machines.push(empty_machine(2));
        module.machines.push(empty_machine(3));

        let id1 = MachineId::new(1).expect("nonzero");
        let id3 = MachineId::new(3).expect("nonzero");
        let absent = MachineId::new(99).expect("nonzero");

        let selected = select_root_machines(&module, [id3, id1, id3]).expect("present subset");
        let ids: Vec<MachineId> = selected.iter().map(|machine| machine.id).collect();
        assert_eq!(ids, vec![id1, id3]);

        assert_eq!(
            select_root_machines(&module, [id1, absent]).unwrap_err(),
            "private entry root caller is absent from the retained module"
        );
    }
}
