//! A failed loan replay can hide the move that emptied an input. A second
//! move from the same private storage is provable without rebuilding its loans.

use super::{Site, Unavailable, UnavailableReason, index};
use crate::control_graph::{DominatorTree, checked_dominators};
use semantic_vocabulary::{BlockId, OperationId, PlaceId, StructuralPlaceKind};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralArgument, TerminalMachine, TerminalModule,
};

type Position = (BlockId, usize);

struct Move<'a> {
    at: Position,
    operation: OperationId,
    input: &'a StructuralArgument,
    output: PlaceId,
}

fn before(dominators: &DominatorTree, earlier: Position, later: Position) -> bool {
    if earlier.0 == later.0 {
        earlier.1 < later.1
    } else {
        dominators.dominates(earlier.0, later.0)
    }
}

/// A private home can be initialized before the first move. A later store or
/// an exposed address could put a new value there before the second move.
fn stays_moved(
    machine: &TerminalMachine,
    root: PlaceId,
    kind: StructuralPlaceKind,
    first: Position,
    dominators: &DominatorTree,
) -> bool {
    let definition = match kind {
        StructuralPlaceKind::OperationResult { producer, .. } => Some(producer),
        StructuralPlaceKind::Parameter { .. }
            if machine
                .signature_structural_parameter(root)
                .is_some_and(|arg| arg.access == StructuralAccess::Owned) =>
        {
            None
        }
        StructuralPlaceKind::BlockParameter { block, position }
            if dominators.dominates(block, first.0)
                && machine
                    .block(&block)
                    .and_then(|block| block.structural_parameters.get(position as usize))
                    .is_some_and(|arg| {
                        arg.place == root && arg.access == StructuralAccess::Owned
                    }) =>
        {
            None
        }
        _ => return false,
    };
    let mut defined = definition.is_none();
    for block in &machine.blocks {
        for (position, op) in block.operations.iter().enumerate() {
            if op
                .result
                .as_structural()
                .is_some_and(|result| result.place == root)
            {
                if defined
                    || Some(op.id) != definition
                    || !before(dominators, (block.id, position), first)
                {
                    return false;
                }
                defined = true;
            }
            match &op.kind {
                OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanStructuralField { .. }
                | OperationKind::PrimitiveScalarRead { .. } => continue,
                OperationKind::MoveStructuralValue { source }
                    if source.access == StructuralAccess::Owned =>
                {
                    continue;
                }
                OperationKind::StoreStructuralField {
                    destination, value, ..
                } if *destination == root
                    && value.place != root
                    && before(dominators, (block.id, position), first) =>
                {
                    continue;
                }
                _ => {}
            }
            if op
                .kind
                .storage_uses_with_arguments(|arg| arg.access != StructuralAccess::Owned)
                .into_iter()
                .any(|(storage, _)| crate::storage::storage_use_root(storage) == Some(root))
            {
                return false;
            }
        }
        // An edge can lend the home to its destination or call. A read of
        // the sum tag or a cleanup action cannot give the home a new value.
        let borrows =
            |arg: &StructuralArgument| arg.place == root && arg.access != StructuralAccess::Owned;
        if block
            .terminator
            .successor_storage_transfers()
            .flat_map(|(_, arguments)| arguments)
            .any(borrows)
            || block
                .terminator
                .declared_invocation()
                .is_some_and(|(_, call)| call.structural_arguments.iter().any(borrows))
        {
            return false;
        }
    }
    defined
}

/// Find a second explicit move, optionally limited to the failing operation
/// or the move that supplied one of that operation's owned inputs.
pub fn transferred_input_at(
    module: &TerminalModule,
    machine: &TerminalMachine,
    requested: Option<OperationId>,
) -> Option<Unavailable> {
    let consumer = match requested {
        Some(op) => Some(machine.operation(op)?),
        None => None,
    };
    let mut moves = (0..machine.structural_places.len())
        .map(|_| Vec::new())
        .collect::<Vec<_>>();
    let types = std::cell::LazyCell::new(|| {
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types)
    });
    for block in &machine.blocks {
        for (position, op) in block.operations.iter().enumerate() {
            let OperationKind::MoveStructuralValue { source } = &op.kind else {
                continue;
            };
            let Some(result) = op.result.as_structural() else {
                continue;
            };
            if source.access != StructuralAccess::Owned
                || source.path.iter().any(|step| {
                    !matches!(
                        step,
                        terminal_psi::StructuralPathSegment::Case(_)
                            | terminal_psi::StructuralPathSegment::Field(_)
                    )
                })
            {
                continue;
            }
            let root_type = machine.structural_place_type(source.place)?;
            let Some((_, ty)) =
                crate::canonical_static_projection(&*types, root_type, &source.path)
            else {
                continue;
            };
            if ty.id == result.structural_type && !ty.is_copyable() {
                moves.get_mut(index(source.place.get()).ok()?)?.push(Move {
                    at: (block.id, position),
                    operation: op.id,
                    input: source,
                    output: result.place,
                });
            }
        }
    }
    let mut dominators: Option<DominatorTree> = None;
    for uses in moves {
        if uses.len() < 2 {
            continue;
        }
        let dom = match dominators.as_ref() {
            Some(dom) => dom,
            None => dominators.insert(checked_dominators(machine).ok()?),
        };
        for later in &uses {
            if let Some(op) = consumer
                && op.id != later.operation
                && !op.kind.structural_arguments().iter().any(|arg| {
                    arg.place == later.output
                        && arg.access == StructuralAccess::Owned
                        && machine
                            .producing_operation(arg.place)
                            .is_some_and(|(producer, _)| producer.id == later.operation)
                })
            {
                continue;
            }
            let root = later.input.place;
            let kind = machine.structural_places.get(index(root.get()).ok()?)?.kind;
            if uses.iter().any(|first| {
                (first.input.path.starts_with(&later.input.path)
                    || later.input.path.starts_with(&first.input.path))
                    && before(dom, first.at, later.at)
                    && stays_moved(machine, root, kind, first.at, dom)
            }) {
                return Some(Unavailable {
                    site: Site::Operation(later.operation),
                    place: root,
                    reason: UnavailableReason::Use,
                });
            }
        }
    }
    None
}
