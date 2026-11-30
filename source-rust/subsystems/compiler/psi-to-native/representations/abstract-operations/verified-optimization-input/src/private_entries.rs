//! Private callback and installed-interrupt entry roots admitted for this program.
use super::AdmittedLoweringFacts;
use terminal_semantics::callable_values::{CallableInvocationRoot, CallableInvocationRoots};

impl AdmittedLoweringFacts {
    /// Collect the private callback, worker, and interrupt entry roots installed by each boundary call.
    pub fn private_entry_roots(&self) -> Result<CallableInvocationRoots, String> {
        let module = self.module();
        let installed_helpers =
            provider_correspondence::CallbackProviderDeclarations::installed_helper_roots(module);
        let mut roots = CallableInvocationRoots::new();
        for machine in &module.machines {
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
                if self.installed_interrupts().helpers().iter().any(|helper| {
                    helper.installation_machine() == machine.id
                        && helper.installation() == operation.id
                }) {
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
                entries.extend(
                    self.native_callbacks()
                        .callbacks()
                        .iter()
                        .filter(|callback| {
                            callback.registrar_machine == machine.id
                                && callback.terminal_operation == operation.id
                        })
                        .map(|callback| callback.entry().machine()),
                );
                entries.extend(
                    self.installed_interrupts()
                        .entries()
                        .iter()
                        .filter(|entry| {
                            entry.machine == machine.id && entry.operation == operation.id
                        })
                        .map(|entry| entry.entry().machine()),
                );
                if !entries.is_empty() {
                    entries.sort_unstable();
                    entries.dedup();
                    roots.push(CallableInvocationRoot {
                        caller: machine.id,
                        operation: operation.id,
                        entries,
                    });
                }
            }
        }
        roots.sort_unstable_by_key(|row| (row.caller, row.operation));
        if roots
            .windows(2)
            .any(|pair| (pair[0].caller, pair[0].operation) == (pair[1].caller, pair[1].operation))
        {
            return Err("callable entry roots have ambiguous registrar occurrences".into());
        }
        Ok(roots)
    }
}
