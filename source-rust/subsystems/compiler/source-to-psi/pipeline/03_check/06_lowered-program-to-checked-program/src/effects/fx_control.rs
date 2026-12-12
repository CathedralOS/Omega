//! Enforces canonical x87/MXCSR floating-point control restoration after
//! `fxrstor64` before ordinary checked code resumes
//! (`wiki/spec/language/assembly.md#privilege-and-trap-frame-instructions`).

use crate::refusal;
use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment, OperationId, PlaceId, StructuralPlaceKind,
};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{
    FxStateOperation, Operation, OperationKind, RegisterAccessEvent, StructuralPathSegment,
    StructuralStorageUse, TerminalMachine, Terminator,
};

type CanonicalImageKey = (
    PlaceId,
    Vec<CanonicalStructuralPathSegment<terminal_psi::TerminalIdentityIndex>>,
);

#[derive(Clone, Copy, PartialEq, Eq)]
enum ControlState {
    Canonical,
    Arbitrary(OperationId),
}

#[derive(Clone, PartialEq, Eq)]
struct State {
    control: ControlState,
    /// Sorted set of resolved `(root, static_path)` locations on exclusive
    /// storage currently holding a canonical `fxsave64` image captured while
    /// `control == ControlState::Canonical` and unmodified since.
    canonical_images: Vec<CanonicalImageKey>,
}

impl State {
    fn entry() -> Self {
        Self {
            control: ControlState::Canonical,
            canonical_images: Vec::new(),
        }
    }

    fn invalidate_root(&mut self, root: PlaceId) {
        self.canonical_images.retain(|(place, _)| *place != root);
    }

    fn mark_canonical(&mut self, key: CanonicalImageKey) {
        self.invalidate_root(key.0);
        if let Err(index) = self.canonical_images.binary_search(&key) {
            self.canonical_images.insert(index, key);
        }
    }

    fn is_canonical(&self, key: &CanonicalImageKey) -> bool {
        self.canonical_images.binary_search(key).is_ok()
    }

    fn join(&mut self, incoming: &Self) -> bool {
        let mut changed = false;
        if let ControlState::Arbitrary(op) = incoming.control
            && self.control == ControlState::Canonical
        {
            self.control = ControlState::Arbitrary(op);
            changed = true;
        }
        if !self.canonical_images.is_empty() {
            if incoming.canonical_images.is_empty() {
                self.canonical_images.clear();
                changed = true;
            } else {
                let before = self.canonical_images.len();
                let mut left_read = 0usize;
                let mut left_write = 0usize;
                let mut right_read = 0usize;
                let right = &incoming.canonical_images;
                while left_read < before && right_read < right.len() {
                    match self.canonical_images[left_read].cmp(&right[right_read]) {
                        std::cmp::Ordering::Equal => {
                            if left_write != left_read {
                                self.canonical_images.swap(left_write, left_read);
                            }
                            left_write += 1;
                            left_read += 1;
                            right_read += 1;
                        }
                        std::cmp::Ordering::Less => {
                            left_read += 1;
                        }
                        std::cmp::Ordering::Greater => {
                            right_read += 1;
                        }
                    }
                }
                if left_write != before {
                    self.canonical_images.truncate(left_write);
                    changed = true;
                }
            }
        }
        changed
    }
}

fn descriptor_place_is_immutable(
    machine: &TerminalMachine,
    place: PlaceId,
    producer: OperationId,
) -> bool {
    for operation in machine.operations() {
        if operation.id == producer {
            continue;
        }
        if operation
            .result
            .structural()
            .is_some_and(|result| result.place == place)
        {
            return false;
        }
        for (used, access) in operation.kind.storage_uses() {
            let pure_read = access.is_some_and(|op| op.reads_and_writes() == (true, false));
            if pure_read {
                continue;
            }
            let touches = match used {
                StructuralStorageUse::Place(used_place) => used_place == place,
                StructuralStorageUse::Projection(projection) => projection.root == place,
                StructuralStorageUse::Canonical { root, .. }
                | StructuralStorageUse::ObservedField { root, .. } => root == place,
                StructuralStorageUse::Element { .. } | StructuralStorageUse::Type(_) => false,
            };
            if touches {
                return false;
            }
        }
    }
    true
}

fn resolve_storage_location(
    machine: &TerminalMachine,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Option<CanonicalImageKey> {
    let mut current_place = place;
    let mut current_path: Vec<StructuralPathSegment> = path.to_vec();
    for _ in 0..16 {
        let Some((producer, _)) = machine.producing_operation(current_place) else {
            break;
        };
        if !descriptor_place_is_immutable(machine, current_place, producer.id) {
            break;
        }
        match &producer.kind {
            OperationKind::MoveStructuralValue { source } => {
                let mut next_path = source.path.clone();
                next_path.extend(current_path);
                current_place = source.place;
                current_path = next_path;
            }
            OperationKind::EstablishReference {
                source,
                storage: None,
            } => {
                let mut next_path = source.path.clone();
                if matches!(current_path.first(), Some(StructuralPathSegment::Referent)) {
                    next_path.extend_from_slice(&current_path[1..]);
                } else {
                    next_path.extend(current_path);
                }
                current_place = source.place;
                current_path = next_path;
            }
            _ => break,
        }
    }
    let static_path = current_path
        .iter()
        .map(|segment| match segment {
            StructuralPathSegment::Field(field) => {
                Some(CanonicalStructuralPathSegment::Field(*field))
            }
            StructuralPathSegment::Case(case) => Some(CanonicalStructuralPathSegment::Case(*case)),
            StructuralPathSegment::FixedIndex(index) => {
                Some(CanonicalStructuralPathSegment::FixedIndex(*index))
            }
            StructuralPathSegment::Referent => Some(CanonicalStructuralPathSegment::Referent),
            StructuralPathSegment::RuntimeIndex { .. }
            | StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. } => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((current_place, static_path))
}

fn resolve_root_place(machine: &TerminalMachine, place: PlaceId) -> PlaceId {
    let mut current = place;
    for _ in 0..16 {
        let Some((producer, _)) = machine.producing_operation(current) else {
            break;
        };
        if !descriptor_place_is_immutable(machine, current, producer.id) {
            break;
        }
        match &producer.kind {
            OperationKind::MoveStructuralValue { source }
            | OperationKind::EstablishReference {
                source,
                storage: None,
            } => {
                current = source.place;
            }
            _ => break,
        }
    }
    current
}

fn is_exclusive_root(machine: &TerminalMachine, place: PlaceId) -> bool {
    let row = usize::try_from(place.get() - 1)
        .ok()
        .and_then(|slot| machine.structural_places.get(slot))
        .filter(|row| row.id == place)
        .or_else(|| machine.structural_places.iter().find(|row| row.id == place));
    row.is_some_and(|row| match row.kind {
        StructuralPlaceKind::OperationResult { producer, .. } => {
            machine.operation(producer).is_some_and(|op| {
                matches!(
                    op.kind,
                    OperationKind::EstablishStructuralLocal {}
                        | OperationKind::EstablishZeroedStructural {}
                        | OperationKind::EstablishRecord { .. }
                        | OperationKind::EstablishStructuralArray { .. }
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

fn invalidated_roots(machine: &TerminalMachine, operation: &Operation, out: &mut Vec<PlaceId>) {
    if let Some(result) = operation.result.structural() {
        out.push(result.place);
        out.push(resolve_root_place(machine, result.place));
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
            out.push(resolve_root_place(machine, root));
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

    let dense_blocks = machine
        .blocks
        .iter()
        .enumerate()
        .all(|(block_index, block)| block.id.get() == (block_index as u64) + 1);
    let sorted_blocks: Vec<(BlockId, usize)> = if dense_blocks || machine.blocks.len() <= 8 {
        Vec::new()
    } else {
        let mut entries: Vec<_> = machine
            .blocks
            .iter()
            .enumerate()
            .map(|(block_index, block)| (block.id, block_index))
            .collect();
        // Stable sort preserves first-match semantics of `Iterator::position`.
        entries.sort_by_key(|&(id, _)| id);
        entries
    };
    let block_index = |id: BlockId| -> Option<usize> {
        if dense_blocks {
            let slot = usize::try_from(id.get()).ok()?.checked_sub(1)?;
            return (slot < machine.blocks.len()).then_some(slot);
        }
        if !sorted_blocks.is_empty() {
            let pos = sorted_blocks.partition_point(|&(bid, _)| bid < id);
            return sorted_blocks
                .get(pos)
                .filter(|&&(bid, _)| bid == id)
                .map(|&(_, idx)| idx);
        }
        machine.blocks.iter().position(|b| b.id == id)
    };
    let Some(entry_idx) = block_index(machine.entry) else {
        return Ok(());
    };

    let mut entry_states: Vec<Option<State>> = vec![None; machine.blocks.len()];
    entry_states[entry_idx] = Some(State::entry());
    let mut worklist = vec![entry_idx];
    let mut touched = Vec::new();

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
                    if !state.canonical_images.is_empty() {
                        let root = resolve_root_place(machine, source.place);
                        state.invalidate_root(source.place);
                        state.invalidate_root(root);
                    }
                    if state.control == ControlState::Canonical
                        && let Some(key) =
                            resolve_storage_location(machine, source.place, &source.path)
                        && is_exclusive_root(machine, key.0)
                    {
                        state.mark_canonical(key);
                    }
                }
                OperationKind::FxState {
                    operation: FxStateOperation::Restore,
                    source,
                } => {
                    if !state.canonical_images.is_empty()
                        && let Some(key) =
                            resolve_storage_location(machine, source.place, &source.path)
                        && state.is_canonical(&key)
                    {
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
                    if !state.canonical_images.is_empty() {
                        touched.clear();
                        invalidated_roots(machine, operation, &mut touched);
                        for &place in &touched {
                            state.invalidate_root(place);
                        }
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
