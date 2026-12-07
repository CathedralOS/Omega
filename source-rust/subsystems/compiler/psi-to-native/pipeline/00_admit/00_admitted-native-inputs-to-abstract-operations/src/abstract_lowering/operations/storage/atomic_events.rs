use std::collections::{BTreeMap, BTreeSet};

use abstract_operations::atomic::AbstractAtomicLocation;
use abstract_operations::{
    AbstractAtomicEvent, AbstractOperation, AtomicResidencyEdge, AtomicResidencySource,
};
use semantic_vocabulary::{OperationId, PlaceId, ScalarType};
use terminal_psi::{
    AtomicAccessEvent, Operation, OperationKind, StructuralPathSegment, StructuralTypeDeclaration,
    TerminalMachine,
};

use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    structural_types: &[StructuralTypeDeclaration],
) -> Result<AbstractOperation, LoweringError> {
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
                structural_types
                    .iter()
                    .find(|row| row.id == outcome.structural_type)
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
    let reached = reaching_fact(machine, operation.id, structural_types)?;
    let retained = if !lowered.observes_resident() && !lowered.joins_modification_order() {
        None
    } else {
        let source = |reaching| match reaching {
            Reaching::Initial => Ok(AtomicResidencySource::Initial),
            Reaching::Atomic(operation) => Ok(AtomicResidencySource::Write { operation }),
            Reaching::Effect(operation) => Ok(AtomicResidencySource::AfterEffect { operation }),
            Reaching::Unknown => Err(LoweringError::UnsupportedAtomicCoherence(operation.id)),
        };
        let sources = reached
            .iter()
            .copied()
            .map(source)
            .collect::<Result<Vec<_>, _>>()?;
        Some(match sources.as_slice() {
            [AtomicResidencySource::Initial] => AtomicResidencyEdge::InitialResidency,
            [AtomicResidencySource::Write { operation }] => AtomicResidencyEdge::Write {
                operation: *operation,
            },
            [AtomicResidencySource::AfterEffect { operation }] => {
                AtomicResidencyEdge::AfterEffect {
                    operation: *operation,
                }
            }
            [] => return Err(LoweringError::UnsupportedAtomicCoherence(operation.id)),
            _ => AtomicResidencyEdge::PathAlternatives { sources },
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

fn reaching_fact(
    machine: &TerminalMachine,
    target: OperationId,
    structural_types: &[StructuralTypeDeclaration],
) -> Result<BTreeSet<Reaching>, LoweringError> {
    let unsupported = || LoweringError::UnsupportedAtomicCoherence(target);
    let (target_block, target_index, location) = machine
        .blocks
        .iter()
        .find_map(|block| {
            block
                .operations
                .iter()
                .enumerate()
                .find_map(|(index, operation)| {
                    (operation.id == target).then(|| match &operation.kind {
                        OperationKind::AtomicAccess { place, path, .. } => Some((
                            block.id,
                            index,
                            AbstractAtomicLocation {
                                root: *place,
                                path: path.clone(),
                            },
                        )),
                        _ => None,
                    })
                })
        })
        .flatten()
        .ok_or_else(unsupported)?;
    let blocks = machine
        .blocks
        .iter()
        .map(|block| (block.id, block))
        .collect::<BTreeMap<_, _>>();
    let mut reached = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let mut pending = vec![(target_block, target_index, location, Vec::new())];
    while let Some((block, before, location, mut ancestry)) = pending.pop() {
        if !visited.insert((block, before, location.clone())) {
            continue;
        }
        let coordinate = (block, before, location.root);
        if ancestry.contains(&coordinate) {
            reached.insert(Reaching::Unknown);
            continue;
        }
        ancestry.push(coordinate);
        let declaration = blocks.get(&block).ok_or_else(unsupported)?;
        let local = (location.root, location.path.clone());
        if let Some(write) = declaration.operations[..before]
            .iter()
            .rev()
            .find_map(|operation| latest_write(operation, &local, machine, structural_types))
        {
            reached.insert(write);
            continue;
        }
        if block == machine.entry {
            reached.insert(
                if machine
                    .structural_parameters
                    .iter()
                    .any(|row| row.place == location.root)
                {
                    Reaching::Initial
                } else {
                    Reaching::Unknown
                },
            );
        }
        let mut has_predecessor = false;
        for predecessor in &machine.blocks {
            if !predecessor.terminator.successor_targets().contains(&block) {
                continue;
            }
            has_predecessor = true;
            match terminal_semantics::projection_before_edge(
                machine,
                block,
                predecessor,
                location.root,
            ) {
                Some(source) => {
                    let mut path = source.path.to_vec();
                    path.extend_from_slice(&location.path);
                    pending.push((
                        predecessor.id,
                        predecessor.operations.len(),
                        AbstractAtomicLocation {
                            root: source.root,
                            path,
                        },
                        ancestry.clone(),
                    ));
                }
                None => {
                    reached.insert(Reaching::Unknown);
                }
            }
        }
        if block != machine.entry && !has_predecessor {
            reached.insert(Reaching::Unknown);
        }
    }
    Ok(reached)
}

type Location = (PlaceId, Vec<StructuralPathSegment>);

fn latest_write(
    operation: &Operation,
    location: &Location,
    machine: &TerminalMachine,
    structural_types: &[StructuralTypeDeclaration],
) -> Option<Reaching> {
    let (root, path) = location;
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
            structural_types.iter(),
            *root,
            path,
            other,
            other_path,
        )
    };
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
                structural_types.iter(),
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
