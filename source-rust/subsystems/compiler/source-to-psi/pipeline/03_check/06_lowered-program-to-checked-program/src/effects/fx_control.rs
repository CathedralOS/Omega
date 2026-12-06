//! Enforces canonical x87/MXCSR floating-point control restoration after
//! `fxrstor64` before ordinary checked code resumes
//! (`wiki/spec/language/assembly.md#privilege-and-trap-frame-instructions`).

use crate::refusal;
use semantic_vocabulary::{BlockId, OperationId, PlaceId, StructuralPlaceKind};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{
    FxStateOperation, Operation, OperationKind, RegisterAccessEvent, StructuralStorageUse,
    TerminalMachine, Terminator,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum ControlState {
    Canonical,
    Arbitrary(OperationId),
}

#[derive(Clone, PartialEq, Eq)]
struct State {
    control: ControlState,
    /// Dense table indexed by `PlaceId` marking unaliased local roots currently
    /// holding a canonical `fxsave64` image captured while
    /// `control == ControlState::Canonical` and unmodified since.
    canonical_images: Vec<bool>,
}

impl State {
    fn entry(place_slots: usize) -> Self {
        Self {
            control: ControlState::Canonical,
            canonical_images: vec![false; place_slots],
        }
    }

    fn slot(place: PlaceId) -> usize {
        usize::try_from(place.get()).unwrap_or(usize::MAX)
    }

    fn set_canonical(&mut self, place: PlaceId, canonical: bool) {
        if let Some(entry) = self.canonical_images.get_mut(Self::slot(place)) {
            *entry = canonical;
        }
    }

    fn is_canonical(&self, place: PlaceId) -> bool {
        self.canonical_images
            .get(Self::slot(place))
            .copied()
            .unwrap_or(false)
    }

    fn join(&mut self, incoming: &Self) -> bool {
        let mut changed = false;
        if let ControlState::Arbitrary(op) = incoming.control
            && self.control == ControlState::Canonical
        {
            self.control = ControlState::Arbitrary(op);
            changed = true;
        }
        for (current, other) in self
            .canonical_images
            .iter_mut()
            .zip(incoming.canonical_images.iter())
        {
            if *current && !*other {
                *current = false;
                changed = true;
            }
        }
        changed
    }
}

fn is_exclusive_root(machine: &TerminalMachine, place: PlaceId) -> bool {
    machine
        .structural_places
        .iter()
        .find(|row| row.id == place)
        .is_some_and(|row| match row.kind {
            StructuralPlaceKind::OperationResult { producer, .. } => {
                machine.operation(producer).is_some_and(|op| {
                    matches!(
                        op.kind,
                        OperationKind::EstablishStructuralLocal {}
                            | OperationKind::EstablishZeroedStructural {}
                    )
                })
            }
            StructuralPlaceKind::Parameter { .. } => {
                terminal_psi::StructuralParameterDeclaration::find_by_place(
                    &machine.structural_parameters,
                    place,
                )
                .is_some_and(|param| {
                    matches!(
                        param.access,
                        terminal_psi::StructuralAccess::Owned
                            | terminal_psi::StructuralAccess::MutableBorrow
                    )
                })
            }
            _ => false,
        })
}

fn operation_uses_floating_controls(operation: &Operation) -> bool {
    if operation.result.scalar_ref().is_some_and(|result| {
        matches!(
            result.scalar_type,
            semantic_vocabulary::ScalarType::IeeeFloat(_)
        )
    }) {
        return true;
    }
    matches!(
        operation.kind,
        OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
    )
}

fn invalidated_roots(operation: &Operation, out: &mut Vec<PlaceId>) {
    if let Some(result) = operation.result.structural() {
        out.push(result.place);
    }
    for (used, access) in operation.kind.storage_uses() {
        let pure_read = access.is_some_and(|op| op.reads_and_writes() == (true, false));
        if pure_read {
            continue;
        }
        let root = match used {
            StructuralStorageUse::Place(place) => Some(place),
            StructuralStorageUse::Projection(projection) => Some(projection.root),
            StructuralStorageUse::Canonical { root, .. }
            | StructuralStorageUse::ObservedField { root, .. } => Some(root),
            StructuralStorageUse::Element { .. } | StructuralStorageUse::Type(_) => None,
        };
        if let Some(root) = root {
            out.push(root);
        }
    }
}

fn validate_machine(machine: &TerminalMachine) -> Checked<()> {
    let has_fx_restore = machine.operations().any(|op| {
        matches!(
            op.kind,
            OperationKind::FxState {
                operation: FxStateOperation::Restore,
                ..
            }
        )
    });
    if !has_fx_restore {
        return Ok(());
    }

    let block_index = |id: BlockId| machine.blocks.iter().position(|b| b.id == id);
    let Some(entry_idx) = block_index(machine.entry) else {
        return Ok(());
    };

    let place_slots = machine
        .structural_places
        .iter()
        .map(|row| usize::try_from(row.id.get()).unwrap_or(0))
        .max()
        .map_or(0, |max_id| max_id + 1);
    let mut entry_states: Vec<Option<State>> = vec![None; machine.blocks.len()];
    entry_states[entry_idx] = Some(State::entry(place_slots));
    let mut worklist = vec![entry_idx];

    while let Some(idx) = worklist.pop() {
        let Some(mut state) = entry_states[idx].clone() else {
            continue;
        };
        let block = &machine.blocks[idx];
        let mut halted = false;
        for operation in &block.operations {
            match &operation.kind {
                OperationKind::FxState {
                    operation: FxStateOperation::Save,
                    source,
                } => {
                    let canonical = source.path.is_empty()
                        && is_exclusive_root(machine, source.place)
                        && state.control == ControlState::Canonical;
                    state.set_canonical(source.place, canonical);
                }
                OperationKind::FxState {
                    operation: FxStateOperation::Restore,
                    source,
                } => {
                    if source.path.is_empty() && state.is_canonical(source.place) {
                        state.control = ControlState::Canonical;
                    } else {
                        state.control = ControlState::Arbitrary(operation.id);
                    }
                }
                OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::ProcessorHalt,
                    ..
                } => {
                    halted = true;
                    break;
                }
                _ => {
                    if let ControlState::Arbitrary(_) = state.control
                        && operation_uses_floating_controls(operation)
                    {
                        return Err(refusal(
                            RefusalReason::Violation,
                            machine.id,
                            Construct::Operation(operation.id),
                            "fxrstor64 restored arbitrary FPU/SSE control state without re-establishing canonical controls before ordinary checked code resumes",
                        ));
                    }
                    let mut touched = Vec::new();
                    invalidated_roots(operation, &mut touched);
                    for place in touched {
                        state.set_canonical(place, false);
                    }
                }
            }
        }
        if halted {
            continue;
        }
        match &block.terminator {
            Terminator::Return { edge, .. }
            | Terminator::ReturnUnit { edge, .. }
            | Terminator::ReturnStructural { edge, .. }
            | Terminator::InvokeNoNormal { edge, .. } => {
                if let ControlState::Arbitrary(_) = state.control {
                    return Err(refusal(
                        RefusalReason::Violation,
                        machine.id,
                        Construct::Edge(*edge),
                        "fxrstor64 restored arbitrary FPU/SSE control state without re-establishing canonical controls before ordinary checked code resumes",
                    ));
                }
            }
            Terminator::PrivilegeExit { .. }
            | Terminator::Crash { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::EliminateEmpty { .. } => {}
            Terminator::Jump { target, .. } => {
                propagate(
                    &mut entry_states,
                    &mut worklist,
                    block_index(*target),
                    &state,
                );
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                propagate(
                    &mut entry_states,
                    &mut worklist,
                    block_index(when_true.target),
                    &state,
                );
                propagate(
                    &mut entry_states,
                    &mut worklist,
                    block_index(when_false.target),
                    &state,
                );
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases {
                    propagate(
                        &mut entry_states,
                        &mut worklist,
                        block_index(case.target),
                        &state,
                    );
                }
            }
        }
    }
    Ok(())
}

fn propagate(
    entry_states: &mut [Option<State>],
    worklist: &mut Vec<usize>,
    target: Option<usize>,
    state: &State,
) {
    let Some(target) = target else {
        return;
    };
    match &mut entry_states[target] {
        None => {
            entry_states[target] = Some(state.clone());
            worklist.push(target);
        }
        Some(existing) => {
            if existing.join(state) {
                worklist.push(target);
            }
        }
    }
}

pub(crate) fn validate(elaboration: &Elaboration) -> Checked<()> {
    for machine in &elaboration.module.machines {
        validate_machine(machine)?;
    }
    Ok(())
}
