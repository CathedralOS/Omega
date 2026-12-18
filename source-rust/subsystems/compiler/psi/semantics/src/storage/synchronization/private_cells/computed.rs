// Resolve indirect callable invocations from either a frame's concrete
// `ScalarFact::Literal` or the lazily computed whole-program
// `ReachableCallableInvocations` table.

use super::super::progress::ScalarFact;
use super::super::selected::{BoundaryResolver, SelectedCall};
use super::activation::Frame;
use crate::callable_values::{
    CallableBoundaryImplementation, ReachableCallableInvocation, ReachableCallableInvocations,
    ReachedCallableTarget, reachable_callable_invocations, terminal_callable_values,
};
use semantic_vocabulary::{CallableInvocationSite, InvocationSite, MachineId, OperationId};
use std::cell::OnceCell;
use terminal_psi::{CallableInvocationInputs, TerminalModule};

pub(super) enum Dispatch {
    Machine(MachineId),
    Fork(usize),
}

pub(super) struct Invocations {
    entry: MachineId, // Original executable entry used to root callable reachability.
    reached: OnceCell<Option<ReachableCallableInvocations>>, // Computed on first indirect call without a concrete local literal.
}

impl Invocations {
    pub(super) fn new(entry: MachineId) -> Self {
        Self {
            entry,
            reached: OnceCell::new(),
        }
    }

    /// A value in this activation fixes one target even when the same helper
    /// was called elsewhere with a different descriptor.
    pub(super) fn selected_at(
        &self,
        module: &TerminalModule,
        boundary: BoundaryResolver<'_>,
        frame: &mut Frame<'_>,
        operation: OperationId,
        call: &CallableInvocationInputs<'_>,
    ) -> Option<Dispatch> {
        let catalog = &module.execution.callables;
        if let Some(ScalarFact::Literal(value)) = frame.bindings.fact(&call.callee)
            && let Some(target) = value.selected_machine(catalog, call.contract)
        {
            return Some(Dispatch::Machine(target));
        }
        let reached = self.site(module, boundary, frame.machine.id, operation)?;
        if !reached.targets_are_resolved() {
            return None;
        }
        if let [target] = reached.selected_machines.as_slice() {
            return Some(Dispatch::Machine(*target));
        }
        let ReachedCallableTarget::Callable(values) = &reached.target else {
            return None;
        };
        let Some(arm) = frame.selected_arm.take() else {
            return Some(Dispatch::Fork(values.descriptors.len()));
        };
        // The callback value remains the same when the selected body receives
        // or forwards it again on this path.
        let descriptor = *values.descriptors.get(arm)?;
        let body = catalog.descriptor(descriptor)?;
        let value = crate::synchronization::Scalar::Callable {
            contract: body.contract,
            descriptor,
        };
        frame
            .bindings
            .bind_fact(call.callee, ScalarFact::Literal(value));
        Some(Dispatch::Machine(body.machine))
    }

    pub(super) fn site(
        &self,
        module: &TerminalModule,
        boundary: BoundaryResolver<'_>,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<&ReachableCallableInvocation> {
        self.reached
            .get_or_init(|| {
                let supplied = module
                    .interfaces
                    .boundary_machines
                    .iter()
                    .filter_map(|row| {
                        let SelectedCall::Local(body) = boundary(row.id)? else {
                            return None;
                        };
                        Some(CallableBoundaryImplementation {
                            boundary: row.id,
                            machine: body,
                        })
                    })
                    .collect::<Vec<_>>();
                let program = terminal_callable_values(module)
                    .ok()?
                    .with_boundary_implementations(&supplied)
                    .ok()?;
                reachable_callable_invocations(&program, [self.entry]).ok()
            })
            .as_ref()?
            .site(
                machine,
                CallableInvocationSite::Invocation(InvocationSite::Operation(operation)),
            )
    }
}
