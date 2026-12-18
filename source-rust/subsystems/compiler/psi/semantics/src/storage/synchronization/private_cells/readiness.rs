// Reconstructs a partial-coverage `Execution` right after an authenticated
// readiness pause so we check only the suffix operations still ahead.

use super::super::progress::{PrivateWaitFailure, ProgressFailure};
use super::activation::{Bindings, Destination, Frame};
use super::control::{Coverage, Execution};
use super::storage::Storage;
use semantic_vocabulary::{BlockId, BoundaryMachineId, MachineId, OperationId};
use std::rc::Rc;
use terminal_psi::{
    AtomicAccessEvent, Operation, OperationKind, OperationResult, TargetMachineCallable,
    TerminalModule,
};

#[derive(Clone, Copy)]
pub struct PausedCall {
    pub machine: MachineId,     // Active machine on the paused call stack.
    pub block: BlockId,         // Block containing the suspended invocation.
    pub operation: OperationId, // Suspended call operation; resumption starts at position + 1.
}

pub enum ProgressStart<'a> {
    Entry(MachineId),
    /// Active call sites from the outermost caller down to the pending host call.
    Readiness {
        entry: MachineId,
        callers: &'a [PausedCall],
        parked: PausedCall,
        boundary: BoundaryMachineId,
    },
}

impl From<MachineId> for ProgressStart<'_> {
    fn from(value: MachineId) -> Self {
        Self::Entry(value)
    }
}

pub(super) fn continuation<'m>(
    module: &'m TerminalModule,
    entry: MachineId,
    callers: &[PausedCall],
    parked: PausedCall,
    boundary: BoundaryMachineId,
) -> Result<Execution<'m>, PrivateWaitFailure> {
    let mut stack = Vec::with_capacity(callers.len() + 1);
    let mut memory = Storage::default();
    let mut destination = Destination::Unit;
    let mut expected_machine = entry;
    for (index, call) in callers.iter().chain(std::iter::once(&parked)).enumerate() {
        let unknown = || PrivateWaitFailure {
            machine: call.machine,
            operation: call.operation,
            cause: ProgressFailure::UnprovedContinuation,
        };
        if call.machine != expected_machine {
            return Err(unknown());
        }
        let machine = module.machine(call.machine).ok_or_else(unknown)?;
        let block = machine.block(&call.block).ok_or_else(unknown)?;
        let position = block
            .operations
            .iter()
            .position(|op| op.id == call.operation)
            .ok_or_else(unknown)?;
        let op = &block.operations[position];
        let invocation = op.declared_invocation().ok_or_else(unknown)?;
        if index == callers.len() {
            if invocation.callee != TargetMachineCallable::Boundary(boundary)
                || op.suspension_crossing.is_none()
                || !matches!(op.result, OperationResult::Unit)
            {
                return Err(unknown());
            }
            let declaration = module.boundary_machine(boundary).ok_or_else(unknown)?;
            if declaration.completion != terminal_psi::BoundaryCompletion::NormalReturn
                || !declaration.crash_routes.is_empty()
                || !super::opaque_calls::returns_without_new_authority(
                    module,
                    declaration,
                    op,
                    &invocation,
                )
            {
                return Err(unknown());
            }
        } else {
            let TargetMachineCallable::Machine(callee) = invocation.callee else {
                return Err(unknown());
            };
            if op.suspension_crossing.is_none() {
                return Err(unknown());
            }
            expected_machine = callee;
        }
        let mut frame = Frame::enter(machine, Bindings::new(module, machine), destination)
            .ok_or_else(unknown)?;
        frame.block = block;
        // An object established in this straight-line prefix is fresh. Retain
        // its contents only while no other operand can have captured an alias.
        // The park provides no facts about external storage or the call result.
        for prior in &block.operations[..position] {
            match &prior.kind {
                OperationKind::EstablishZeroedStructural {}
                | OperationKind::EstablishStructuralLocal {}
                | OperationKind::AtomicAccess {
                    event: AtomicAccessEvent::Store { .. } | AtomicAccessEvent::Load { .. },
                    ..
                } if frame.step(module, prior, &mut memory).is_some() => {}
                _ if super::super::spin::constant(prior).is_some() => {
                    frame.step(module, prior, &mut memory);
                }
                OperationKind::EstablishReference {
                    source,
                    storage: None,
                } => {
                    frame.bindings.places.remove(&source.place);
                }
                OperationKind::ReleaseReference { source, .. } => {
                    frame.bindings.places.remove(source);
                }
                _ if forget_completed_call_inputs(module, prior, &mut frame.bindings) => {}
                _ => {
                    frame.bindings = Bindings::new(module, machine);
                }
            }
        }
        for arg in invocation.structural_arguments {
            frame.bindings.places.remove(&arg.place);
        }
        frame.position = position + 1;
        destination = Destination::of(op);
        stack.push(Rc::new(frame));
    }
    // The same host call can remain parked, be refused, or return. Only its
    // normal return reaches this suffix; its eventual return is no premise.
    Ok(Execution {
        stack,
        memory,
        coverage: Coverage::Partial,
    })
}

// The park is evidence that these prefix calls already returned. Their
// results are unknown. A fresh local still tracked has never been lent,
// stored in another object, exposed by address, or passed as an actual.
fn forget_completed_call_inputs(
    module: &TerminalModule,
    op: &Operation,
    bindings: &mut Bindings<'_>,
) -> bool {
    let Some(call) = op.declared_invocation() else {
        return false;
    };
    if op.suspension_crossing.is_some()
        || call.required_contract.is_some()
        || !call.claim_transfers.is_empty()
        || !call.completion_receipts.is_empty()
        || !call.crash_continuations.is_empty()
    {
        return false;
    }
    let formals = match call.callee {
        TargetMachineCallable::Machine(id) => {
            let Some(callee) = module.machine(id) else {
                return false;
            };
            if callee.declaration.is_none()
                || callee.published_may_suspend
                || callee.published_may_block
                || !callee.published_service_ceiling.is_empty()
                || !callee.published_synchronous_entries.is_empty()
                || !callee.published_writes.as_ref().is_some_and(Vec::is_empty)
                || callee.parameters.len() != call.arguments.len()
            {
                return false;
            }
            &callee.structural_parameters
        }
        TargetMachineCallable::Boundary(id) => {
            let Some(row) = module.boundary_machine(id) else {
                return false;
            };
            if !super::opaque_calls::returns_without_new_authority(module, row, op, &call)
                || row.completion != terminal_psi::BoundaryCompletion::NormalReturn
            {
                return false;
            }
            &row.structural_parameters
        }
    };
    if formals.len() != call.structural_arguments.len()
        || !formals
            .iter()
            .zip(call.structural_arguments)
            .all(|(formal, actual)| formal.access == actual.access)
    {
        return false;
    }
    for actual in call.structural_arguments {
        bindings.places.remove(&actual.place);
    }
    true
}
