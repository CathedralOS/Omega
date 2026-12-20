// Connects lowered target boundary calls to their admitted private entry roots
// and selected checked-body machines for callable-invocation analysis.

use target_operations::TargetOperationPlan;
use terminal_semantics::callable_values::{
    CallableBoundaryImplementation, CallableInvocationRoots,
};
use verified_optimization_input::AdmittedLoweringFacts;

#[derive(Debug, Default)]
pub struct NativeCallableBindings {
    additional_exports: Vec<semantic_vocabulary::MachineId>,
    private_entries: CallableInvocationRoots, // Host-entered callbacks and interrupt roots installed by machines in the target plan.
    checked_bodies: Vec<CallableBoundaryImplementation>, // Sorted, deduplicated `(boundary, machine)` pairs for admitted checked-body calls.
}

impl NativeCallableBindings {
    pub(super) fn roots(
        &self,
        entry: semantic_vocabulary::MachineId,
    ) -> impl Iterator<Item = semantic_vocabulary::MachineId> {
        std::iter::once(entry).chain(self.additional_exports.iter().copied())
    }

    /// Independent callbacks and interrupt entries start with inputs from the host.
    pub fn private_entries(&self) -> &CallableInvocationRoots {
        &self.private_entries
    }

    /// A call to a checked body passes the values supplied at that call.
    pub fn checked_bodies(&self) -> &[CallableBoundaryImplementation] {
        &self.checked_bodies
    }

    /// Find the private entries each call installs and the selected machine it invokes.
    pub fn from_target_plan(
        lowering: &AdmittedLoweringFacts,
        target: &TargetOperationPlan,
    ) -> Result<Self, String> {
        if target.psi != lowering.terminal() || target.entry != lowering.entry() {
            return Err("callable roots belong to another Terminal program or entry".into());
        }
        Ok(Self {
            additional_exports: lowering.additional_exports().to_vec(),
            private_entries: lowering.private_entry_roots_for_machines(
                target.functions.iter().map(|function| function.machine),
            )?,
            checked_bodies: checked_boundary_bodies(lowering.module(), target)?,
        })
    }
}

fn checked_boundary_bodies(
    module: &terminal_psi::TerminalModule,
    target: &TargetOperationPlan,
) -> Result<Vec<CallableBoundaryImplementation>, String> {
    let mut checked_bodies = Vec::new();
    for function in &target.functions {
        for operation in function.graph.operations() {
            let target_operations::TargetUnitOperation::Call {
                origin,
                psi_operation,
                target: callee,
                ..
            } = operation
            else {
                continue;
            };
            let (boundary, selected) = match origin {
                target_operations::NativeCallOrigin::Authored => continue,
                target_operations::NativeCallOrigin::ProgramEntry {
                    boundary, entry, ..
                } => (*boundary, *entry),
                target_operations::NativeCallOrigin::InstalledProvider {
                    boundary,
                    provider,
                    ..
                } => (*boundary, provider.candidate),
            };
            if callee.machine() != Some(selected) {
                return Err("selected native boundary call differs from its admitted body".into());
            }
            let owner = module
                .machine(function.machine)
                .ok_or("selected native boundary caller is absent from the retained module")?;
            let mut sources = owner
                .operations()
                .filter(|source| source.id == *psi_operation);
            let (Some(source), None) = (sources.next(), sources.next()) else {
                return Err("selected native boundary call has no exact source occurrence".into());
            };
            if !matches!(source.kind, terminal_psi::OperationKind::BoundaryCall { boundary: found, .. } if found == boundary)
                || module.machine(selected).is_none()
            {
                return Err(
                    "selected native boundary body does not rejoin its admitted source call".into(),
                );
            }
            checked_bodies.push(CallableBoundaryImplementation {
                boundary,
                machine: selected,
            });
        }
    }
    if checked_bodies.len() > 1 {
        if !checked_bodies.is_sorted() {
            checked_bodies.sort_unstable();
        }
        checked_bodies.dedup();
    }
    Ok(checked_bodies)
}
