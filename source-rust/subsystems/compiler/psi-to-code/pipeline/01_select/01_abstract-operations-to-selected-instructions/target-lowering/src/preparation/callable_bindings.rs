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
        Self::require_target(lowering, target)?;
        Ok(Self::from_admission(lowering))
    }

    pub(crate) fn require_target(
        lowering: &AdmittedLoweringFacts,
        target: &TargetOperationPlan,
    ) -> Result<(), String> {
        if target.psi != lowering.terminal() || target.entry != lowering.entry() {
            return Err("callable roots belong to another Terminal program or entry".into());
        }
        Ok(())
    }

    pub(crate) fn from_admission(lowering: &AdmittedLoweringFacts) -> Self {
        Self {
            additional_exports: lowering.additional_exports().to_vec(),
            private_entries: lowering.private_entry_roots().clone(),
            checked_bodies: lowering.checked_bodies().to_vec(),
        }
    }
}
