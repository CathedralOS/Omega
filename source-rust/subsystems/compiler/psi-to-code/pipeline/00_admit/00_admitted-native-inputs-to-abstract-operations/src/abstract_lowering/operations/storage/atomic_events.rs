// Support module in `operations::storage` that lowers `AtomicAccess` operations into `AbstractOperation::AtomicEvent` and computes their backward-reaching residency/coherence edges.

use abstract_operations::atomic::{AbstractAtomicLocation, AtomicStorageTypes};
use abstract_operations::{
    AbstractAtomicEvent, AbstractOperation, AtomicResidencyEdge, AtomicResidencySource,
};
use semantic_vocabulary::{OperationId, PlaceId, ScalarType};
use terminal_psi::{
    AtomicAccessEvent, Operation, OperationKind, StructuralPathSegment, StructuralTypeDeclaration,
    TerminalMachine,
};

use crate::abstract_lowering::operations::LoweringError;

pub(crate) type PreparedEvents = std::vec::IntoIter<(
    semantic_vocabulary::MachineId,
    OperationId,
    Result<AbstractOperation, LoweringError>,
)>;

pub(crate) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    types: &AtomicStorageTypes<'_>,
) -> Result<AbstractOperation, LoweringError> {
    let structural_types = types.declarations();
    let OperationKind::AtomicAccess {
        place,
        path,
        event,
        resident_obligation,
    } = &operation.kind
    else {
        unreachable!("the atomic router dispatches only AtomicAccess");
    };
    let malformed = || LoweringError::VerifiedAtomicAccessMalformed(operation.id);
    let root = terminal_semantics::arrival_parameter(machine, *place)
        .map(|parameter| parameter.structural_type)
        .or_else(|| {
            machine
                .producing_operation(*place)
                .map(|(_, structural_type)| structural_type)
        })
        .ok_or(LoweringError::UnsupportedAtomicAccess(operation.id))?;
    let leaf = field_type(structural_types, root, path).ok_or_else(malformed)?;
    let location = AbstractAtomicLocation {
        root: *place,
        path: path.clone(),
    };
    let prior = || {
        operation
            .result
            .scalar()
            .filter(|result| result.scalar_type == leaf)
            .map(|result| result.into())
            .ok_or_else(malformed)
    };
    let lowered = match *event {
        AtomicAccessEvent::Load { ordering } => AbstractAtomicEvent::Load {
            location,
            ordering,
            result: prior()?,
        },
        AtomicAccessEvent::Store { value, ordering } => {
            if operation.result != terminal_psi::OperationResult::Unit {
                return Err(malformed());
            }
            AbstractAtomicEvent::Store {
                location,
                ordering,
                value,
            }
        }
        AtomicAccessEvent::ReadModifyWrite {
            operation: arithmetic,
            operand,
            ordering,
        } => AbstractAtomicEvent::ReadModifyWrite {
            location,
            operation: arithmetic.into(),
            ordering,
            operand,
            prior: prior()?,
        },
        AtomicAccessEvent::Swap { value, ordering } => AbstractAtomicEvent::Swap {
            location,
            ordering,
            value,
            prior: prior()?,
        },
        AtomicAccessEvent::CompareExchange {
            expected,
            replacement,
            success,
            failure,
        } => AbstractAtomicEvent::CompareExchange {
            location,
            success,
            failure,
            expected,
            replacement,
            observed: prior()?,
        },
        AtomicAccessEvent::CompareExchangeOnce {
            custody,
            expected,
            replacement,
            success,
            failure,
        } => {
            let outcome = operation
                .result
                .as_structural()
                .filter(|result| terminal_psi::types::atomic_once_result_is_plain(result, custody))
                .ok_or_else(malformed)?;
            terminal_psi::types::atomic_once_outcome_cases(
                terminal_psi::find_structural_type(structural_types, outcome.structural_type)
                    .ok_or_else(malformed)?,
                leaf,
                custody,
            )
            .ok_or_else(malformed)?;
            AbstractAtomicEvent::CompareExchangeOnce {
                location,
                success,
                failure,
                expected,
                replacement,
                outcome: outcome.clone(),
                custody,
            }
        }
    };
    if !lowered.ordering_is_legal() || !lowered.custody_is_consistent() {
        return Err(malformed());
    }
    let retained = if !lowered.observes_resident() && !lowered.joins_modification_order() {
        None
    } else {
        let reached = reaching_fact(machine, operation.id, types)?;
        Some(match reached.as_slice() {
            [] => return Err(LoweringError::UnsupportedAtomicCoherence(operation.id)),
            [Reaching::Initial] => AtomicResidencyEdge::InitialResidency,
            [Reaching::Atomic(write_op)] => AtomicResidencyEdge::Write {
                operation: *write_op,
            },
            [Reaching::Effect(effect_op)] => AtomicResidencyEdge::AfterEffect {
                operation: *effect_op,
            },
            [Reaching::Unknown] => {
                return Err(LoweringError::UnsupportedAtomicCoherence(operation.id));
            }
            many => {
                let mut sources = Vec::with_capacity(many.len());
                for &reaching in many {
                    sources.push(match reaching {
                        Reaching::Initial => AtomicResidencySource::Initial,
                        Reaching::Atomic(write_op) => AtomicResidencySource::Write {
                            operation: write_op,
                        },
                        Reaching::Effect(effect_op) => AtomicResidencySource::AfterEffect {
                            operation: effect_op,
                        },
                        Reaching::Unknown => {
                            return Err(LoweringError::UnsupportedAtomicCoherence(operation.id));
                        }
                    });
                }
                AtomicResidencyEdge::PathAlternatives { sources }
            }
        })
    };
    let (reads_from, modification_after) = match retained {
        None => (None, None),
        Some(edge) => (
            lowered.observes_resident().then(|| edge.clone()),
            lowered.joins_modification_order().then_some(edge),
        ),
    };
    Ok(AbstractOperation::AtomicEvent {
        psi_operation: operation.id,
        event: lowered,
        resident_obligation: *resident_obligation,
        reads_from,
        modification_after,
    })
}

fn field_type(
    structural_types: &[StructuralTypeDeclaration],
    root: semantic_vocabulary::StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<ScalarType> {
    terminal_semantics::atomic_cell_type(structural_types.iter(), root, path)
        .map(|cell| cell.scalar_type())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Reaching {
    Initial,
    Atomic(OperationId),
    Effect(OperationId),
    Unknown,
}

fn insert_unique_sorted<T: Ord>(values: &mut Vec<T>, value: T) -> bool {
    if values.last().is_some_and(|last| *last < value) {
        values.push(value);
        return true;
    }
    match values.binary_search(&value) {
        Ok(_) => false,
        Err(index) => {
            values.insert(index, value);
            true
        }
    }
}

// Compressed sparse row (CSR) predecessor table indexed by dense block index.
struct PredecessorGraph {
    offsets: Vec<usize>, // Length `block_count + 1`; slice `offsets[i]..offsets[i + 1]` gives block `i`'s predecessors.
    predecessors: Vec<usize>, // Deduplicated predecessor block indices packed contiguously per successor.
}

impl PredecessorGraph {
    fn build(machine: &TerminalMachine) -> Self {
        let block_count = machine.blocks.len();
        let mut block_indices: Vec<(semantic_vocabulary::BlockId, usize)> = machine
            .blocks
            .iter()
            .enumerate()
            .map(|(block_index, block)| (block.id, block_index))
            .collect();
        if block_indices.len() > 1 && !block_indices.is_sorted_by_key(|&(id, _)| id) {
            block_indices.sort_unstable_by_key(|&(id, _)| id);
        }

        let mut dedup_edges: Vec<(usize, usize)> = Vec::new();
        let mut counts = vec![0usize; block_count];
        let mut last_predecessor = vec![usize::MAX; block_count];
        for (predecessor_index, predecessor) in machine.blocks.iter().enumerate() {
            for successor in predecessor.terminator.successor_targets() {
                if let Ok(position) = block_indices.binary_search_by_key(&successor, |&(id, _)| id)
                {
                    let successor_index = block_indices[position].1;
                    if last_predecessor[successor_index] != predecessor_index {
                        last_predecessor[successor_index] = predecessor_index;
                        counts[successor_index] += 1;
                        dedup_edges.push((successor_index, predecessor_index));
                    }
                }
            }
        }

        let mut offsets = Vec::with_capacity(block_count + 1);
        let mut cursor = 0usize;
        for &count in &counts {
            offsets.push(cursor);
            cursor += count;
        }
        offsets.push(cursor);

        let mut predecessors = vec![0usize; cursor];
        let mut write_cursors = offsets[..block_count].to_vec();
        for (successor_index, predecessor_index) in dedup_edges {
            let destination = write_cursors[successor_index];
            predecessors[destination] = predecessor_index;
            write_cursors[successor_index] = destination + 1;
        }

        Self {
            offsets,
            predecessors,
        }
    }

    #[inline]
    fn predecessors_of(&self, block_index: usize) -> &[usize] {
        &self.predecessors[self.offsets[block_index]..self.offsets[block_index + 1]]
    }
}

// Walk backward along the CFG from `target` to collect every reaching write,
// effect, or `Initial` entry residency for the atomic cell. Fail closed with
// `UnsupportedAtomicCoherence` on cycles without an intervening write,
// unreachable blocks, or any unknown/unprojectable predecessor edge.
fn reaching_fact(
    machine: &TerminalMachine,
    target: OperationId,
    types: &AtomicStorageTypes<'_>,
) -> Result<Vec<Reaching>, LoweringError> {
    let unsupported = || LoweringError::UnsupportedAtomicCoherence(target);
    let (target_block_index, target_block, target_operation_index, location) = machine
        .blocks
        .iter()
        .enumerate()
        .find_map(|(block_index, block)| {
            block
                .operations
                .iter()
                .enumerate()
                .find_map(|(operation_index, operation)| {
                    (operation.id == target).then(|| {
                        if let OperationKind::AtomicAccess { place, path, .. } = &operation.kind {
                            Some((
                                block_index,
                                block.id,
                                operation_index,
                                AbstractAtomicLocation {
                                    root: *place,
                                    path: path.clone(),
                                },
                            ))
                        } else {
                            None
                        }
                    })
                })
        })
        .flatten()
        .ok_or_else(unsupported)?;
    let mut predecessors: Option<PredecessorGraph> = None;
    let mut reached = Vec::new();
    let mut visited = Vec::new();
    let mut pending = vec![(
        target_block_index,
        target_block,
        target_operation_index,
        location,
        Vec::new(),
    )];
    while let Some((block_index, block, before, location, mut ancestry)) = pending.pop() {
        if !insert_unique_sorted(&mut visited, (block, before, location.clone())) {
            continue;
        }
        let coordinate = (block, before, location.root);
        if ancestry.contains(&coordinate) {
            return Err(unsupported());
        }
        ancestry.push(coordinate);
        let declaration = &machine.blocks[block_index];
        if let Some(write) = declaration.operations[..before]
            .iter()
            .rev()
            .find_map(|operation| {
                latest_write(operation, location.root, &location.path, machine, types)
            })
        {
            if matches!(write, Reaching::Unknown) {
                return Err(unsupported());
            }
            insert_unique_sorted(&mut reached, write);
            continue;
        }
        if block == machine.entry {
            if !machine
                .structural_parameters
                .iter()
                .any(|row| row.place == location.root)
            {
                return Err(unsupported());
            }
            insert_unique_sorted(&mut reached, Reaching::Initial);
        }
        if block == machine.entry
            && machine.blocks.len() == 1
            && machine.blocks[0].terminator.successor_targets().is_empty()
        {
            continue;
        }
        let predecessor_table =
            predecessors.get_or_insert_with(|| PredecessorGraph::build(machine));
        let block_predecessors = predecessor_table.predecessors_of(block_index);
        if block != machine.entry && block_predecessors.is_empty() {
            return Err(unsupported());
        }
        for (predecessor_position, &predecessor_index) in block_predecessors.iter().enumerate() {
            let predecessor = &machine.blocks[predecessor_index];
            match terminal_semantics::projection_before_edge(
                machine,
                block,
                predecessor,
                location.root,
            ) {
                Some(source) => {
                    let mut path = Vec::with_capacity(source.path.len() + location.path.len());
                    path.extend_from_slice(source.path);
                    path.extend_from_slice(&location.path);
                    let next_ancestry = if predecessor_position + 1 == block_predecessors.len() {
                        std::mem::take(&mut ancestry)
                    } else {
                        ancestry.clone()
                    };
                    pending.push((
                        predecessor_index,
                        predecessor.id,
                        predecessor.operations.len(),
                        AbstractAtomicLocation {
                            root: source.root,
                            path,
                        },
                        next_ancestry,
                    ));
                }
                None => {
                    return Err(unsupported());
                }
            }
        }
    }
    Ok(reached)
}

fn latest_write(
    operation: &Operation,
    root: PlaceId,
    path: &[StructuralPathSegment],
    machine: &TerminalMachine,
    types: &AtomicStorageTypes<'_>,
) -> Option<Reaching> {
    let root = &root;
    if operation
        .result
        .structural()
        .is_some_and(|result| result.place == *root)
    {
        return Some(Reaching::Effect(operation.id));
    }
    let may_alias = |other, other_path: &[terminal_psi::StructuralPathSegment]| {
        abstract_operations::atomic::atomic_projections_may_alias(
            &machine.structural_places,
            std::iter::once(machine.structural_parameters.as_slice()).chain(
                machine
                    .blocks
                    .iter()
                    .map(|block| block.structural_parameters.as_slice()),
            ),
            types,
            *root,
            path,
            other,
            other_path,
        )
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog"
    )]
    match &operation.kind {
        OperationKind::AtomicAccess {
            place: other_root,
            path: other_path,
            event,
            ..
        } => {
            if other_root == root && other_path == path && event.modifies_resident() {
                return Some(Reaching::Atomic(operation.id));
            }
            if event.modifies_resident()
                && ((other_root != root && may_alias(*other_root, other_path))
                    || other_root == root
                        && (path.contains(&terminal_psi::StructuralPathSegment::Referent)
                            || other_path.contains(&terminal_psi::StructuralPathSegment::Referent)))
            {
                return Some(Reaching::Effect(operation.id));
            }
        }
        OperationKind::StructuralScalarFieldStore {
            destination,
            path: other_path,
            field: other_field,
            ..
        } => {
            let Some(other_type) = terminal_semantics::arrival_parameter(machine, *destination)
                .map(|parameter| parameter.structural_type)
                .or_else(|| machine.producing_operation(*destination).map(|(_, ty)| ty))
            else {
                return Some(Reaching::Unknown);
            };
            let Some(declaration) = terminal_semantics::projected_field_declaration(
                types.declarations().iter(),
                other_type,
                other_path,
                *other_field,
            ) else {
                return Some(Reaching::Unknown);
            };
            let mut complete = other_path.clone();
            complete.push(StructuralPathSegment::Field(declaration.identity));
            let other_path = &complete;
            if (destination != root && may_alias(*destination, other_path))
                || (destination == root
                    && (path.contains(&terminal_psi::StructuralPathSegment::Referent)
                        || other_path.contains(&terminal_psi::StructuralPathSegment::Referent)
                        || terminal_semantics::structural_paths_may_overlap(other_path, path)))
            {
                return Some(Reaching::Effect(operation.id));
            }
        }
        OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::BooleanStructuralField { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | terminal_psi::structural_leaf_copy_pair_pattern!()
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. } => {}
        _ => {
            let lends_root = operation
                .kind
                .structural_projections()
                .iter()
                .any(|projection| {
                    projection.root == *root || may_alias(projection.root, projection.path)
                });
            if lends_root {
                return Some(Reaching::Effect(operation.id));
            }
        }
    }
    None
}
