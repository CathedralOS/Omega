// Follows a lock-guard constructor through its owned destructor on the same
// symbolic storage so we can record what it acquires and what cleanup writes.

use super::super::activation::{Bindings, Destination, Frame};
use super::super::storage::{Location, Storage, Stored};
use super::super::successor;
use super::{Acquisition, AtomicWrite, CellUpdate, Operand, ScalarFact, Subject};
use crate::synchronization::selected::{BoundaryResolver, SelectedCall, Summaries};
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_psi::{
    AtomicAccessEvent, OperationKind, StructuralAccess, TerminalAffineCleanupAction,
    TerminalMachine, TerminalModule, Terminator,
};

/// Acquisitions occur in order and remain held on the successful return.
/// Cleanup writes occur only when the selected destructor consumes that result.
/// Keep the writes in order: different symbolic parameters may alias after
/// substitution, and a later write can restore the blocking word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct OwnedGuardLocks {
    pub(in crate::storage::synchronization) acquisitions: Vec<Acquisition>, // Ordered; all remain held on normal return.
    pub(in crate::storage::synchronization) cleanup: MachineId, // Nominal destructor that consumes the guard.
    pub(in crate::storage::synchronization) cleanup_writes: Vec<AtomicWrite>, // Ordered; later writes can re-block aliased params.
}

struct Analysis<'m, 'b> {
    module: &'m TerminalModule,
    boundary: BoundaryResolver<'b>,
    spins: Summaries,
    storage: Storage,
    roots: Vec<Location>, // Symbolic homes for the constructor's structural parameters.
    acquired: Vec<Acquisition>,
    writes: Vec<AtomicWrite>,
}

impl<'m> Analysis<'m, '_> {
    fn subject(&self, location: &Location) -> Option<Subject> {
        self.roots.iter().enumerate().find_map(|(parameter, root)| {
            let path = root.suffix(location)?;
            Subject::from_fixed(parameter, path)
        })
    }

    fn acquire(&mut self, frame: &Frame<'_>, op: &terminal_psi::Operation) -> Option<()> {
        let call = op.declared_invocation()?;
        if !matches!(op.result, terminal_psi::OperationResult::Unit)
            || !call.crash_continuations.is_empty()
        {
            return None;
        }
        let wait = match SelectedCall::resolve(call.callee, self.boundary)? {
            SelectedCall::Local(id) => self.spins.get(self.module, id, self.boundary)?,
            SelectedCall::ImportedWait(wait) => wait,
            _ => return None,
        };
        let wait = wait.single_cell()?;
        // Negating `while_value` gives the condition that allows the wait to
        // proceed; for a CAS acquisition, its sole passing word must be `expected`.
        let mut enabled = wait.while_value;
        enabled.positive = !enabled.positive;
        let update = wait.update.try_map(|operand| operand.literal())?;
        let held = match update {
            CellUpdate::Replace(value) => value,
            CellUpdate::CompareExchange {
                expected,
                replacement,
            } if enabled.sole_blocked_value() == Some(expected) => replacement,
            _ => return None,
        };
        if wait.while_value.matches(held) != Some(true) {
            return None;
        }
        let actual = call.structural_arguments.get(wait.subject.parameter)?;
        if actual.access != StructuralAccess::SharedBorrow {
            return None;
        }
        let root = self
            .storage
            .locate(&frame.bindings, actual.place, &actual.path)?;
        let target = self.storage.project(root, &wait.subject.fixed_path()?)?;
        let subject = self.subject(&target)?;
        self.acquired.push(Acquisition {
            subject,
            held,
            blocked: wait.while_value,
            update: update.try_map(|value| Some(ScalarFact::Literal(value)))?,
        });
        self.storage
            .set(&target, Stored::Scalar(ScalarFact::Literal(held)));
        Some(())
    }

    fn body(
        &mut self,
        machine: &'m TerminalMachine,
        bindings: Bindings<'m>,
        cleanup: bool,
    ) -> Option<Frame<'m>> {
        let mut frame = Frame::enter(machine, bindings, Destination::Unit)?;
        loop {
            for op in &frame.block.operations {
                if op.declared_invocation().is_some() {
                    if cleanup {
                        return None;
                    }
                    self.acquire(&frame, op)?;
                    continue;
                }
                match &op.kind {
                    OperationKind::AtomicAccess {
                        place,
                        path,
                        event: AtomicAccessEvent::Store { value, .. },
                        resident_obligation: _,
                    } if cleanup => {
                        let target = self.storage.locate(&frame.bindings, *place, path)?;
                        let subject = self.subject(&target)?;
                        let ScalarFact::Literal(value) = *frame.bindings.fact(value)? else {
                            return None;
                        };
                        self.writes.push(AtomicWrite {
                            subject,
                            value: Operand::Literal(value),
                        });
                    }
                    OperationKind::AtomicAccess { .. } | OperationKind::RegisterAccess { .. } => {
                        return None;
                    }
                    OperationKind::StoreStructuralField {
                        destination, path, ..
                    }
                    | OperationKind::StructuralScalarFieldStore {
                        destination, path, ..
                    } => {
                        let target = self.storage.locate(&frame.bindings, *destination, path)?;
                        if self.subject(&target).is_some() {
                            return None;
                        }
                    }
                    _ => {}
                }
                frame.step(self.module, op, &mut self.storage)?;
            }
            let successor::Selection::Ready(actions) =
                successor::prepare(self.module, &mut frame, &mut self.storage)?
            else {
                return None;
            };
            if actions
                .iter()
                .any(|action| matches!(action, TerminalAffineCleanupAction::InvokeOwned(_)))
            {
                return None;
            }
            if frame.arrival.is_none() {
                return Some(frame);
            }
            frame.arrive(false)?;
        }
    }
}

pub(in crate::storage::synchronization) fn guard_locks(
    module: &TerminalModule,
    constructor: MachineId,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Option<OwnedGuardLocks> {
    let machine = module.machine(constructor)?;
    let result = machine.result.structural()?;
    let cleanup = module
        .structural_type(result.structural_type)?
        .nominal_cleanup
        .as_ref()?
        .cleanup_machine;
    let destructor = module.machine(cleanup)?;
    let [guard] = destructor.structural_parameters.as_slice() else {
        return None;
    };
    if !destructor.parameters.is_empty()
        || guard.access != StructuralAccess::Owned
        || guard.structural_type != result.structural_type
    {
        return None;
    }

    if machine.structural_parameters.is_empty()
        || !machine
            .structural_parameters
            .iter()
            .all(|formal| matches!(formal.access, terminal_psi::reading_borrow_pair_pattern!()))
    {
        return None;
    }

    let mut analysis = Analysis {
        module,
        boundary: &boundary,
        spins: Summaries::default(),
        storage: Storage::default(),
        roots: Vec::with_capacity(machine.structural_parameters.len()),
        acquired: Vec::new(),
        writes: Vec::new(),
    };
    let mut bindings = Bindings::entry(module, machine);
    for formal in &machine.structural_parameters {
        let root = analysis.storage.allocate(Stored::Unknown);
        bindings.places.insert(formal.place, root.clone());
        analysis.roots.push(root);
    }
    let finished = analysis.body(machine, bindings, false)?;
    let Terminator::ReturnStructural { source, .. } = &finished.block.terminator else {
        return None;
    };
    if analysis.acquired.is_empty() {
        return None;
    }
    let returned = finished.bindings.places.get(source)?.clone();
    let mut bindings = Bindings::new(module, destructor);
    bindings.places.insert(guard.place, returned);
    let finished = analysis.body(destructor, bindings, true)?;
    if !matches!(finished.block.terminator, Terminator::ReturnUnit { .. }) {
        return None;
    }
    Some(OwnedGuardLocks {
        acquisitions: analysis.acquired,
        cleanup,
        cleanup_writes: analysis.writes,
    })
}
