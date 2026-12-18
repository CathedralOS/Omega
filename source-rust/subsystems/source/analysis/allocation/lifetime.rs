// Straight-line escape check that classifies a library allocation as `Lifetime::Carried` when its owned result leaves the cycle.
use super::super::Lifetime;
use semantic_vocabulary::BlockId;
use terminal_psi::{
    Block, Operation, OperationKind, StructuralAccess, StructuralArgument,
    StructuralStoreDisposition, TerminalMachine, Terminator,
};

// Follow a whole owned result through straight-line jumps and vacant-local
// initializations until an edge exits `cycle` carrying that place. Because a
// fallible library call can return a failure variant on that same edge,
// `Lifetime::Carried` means a possible escape rather than a guaranteed live
// allocation.
pub(super) fn library<'machine>(
    machine: &'machine TerminalMachine,
    cycle: &[BlockId],
    mut block: &'machine Block,
    operation: &Operation,
) -> Lifetime {
    let Some(result) = operation.result.structural() else {
        return Lifetime::Unknown;
    };
    if block
        .operations
        .last()
        .is_none_or(|last| last.id != operation.id)
    {
        return Lifetime::Unknown;
    }
    let mut place = result.place;
    // A straight-line chain cannot visit more than the component's blocks.
    for _ in cycle {
        let owns_result = |argument: &StructuralArgument| {
            argument.place == place
                && argument.path.is_empty()
                && argument.access == StructuralAccess::Owned
        };
        for (_, target, arguments) in block.terminator.successor_edge_transfers() {
            if cycle.binary_search(&target).is_ok() {
                continue;
            }
            if arguments.iter().any(owns_result) {
                return Lifetime::Carried;
            }
            if arguments.is_empty()
                && let Some(first) = machine
                    .block(&target)
                    .and_then(|exit| exit.operations.first())
                && let OperationKind::MoveStructuralValue { source } = &first.kind
                && owns_result(source)
            {
                return Lifetime::Carried;
            }
        }
        let Terminator::Jump {
            target,
            structural_arguments,
            ..
        } = &block.terminator
        else {
            break;
        };
        if !structural_arguments.is_empty() || cycle.binary_search(target).is_err() {
            break;
        }
        let Some(next) = machine.block(target) else {
            break;
        };
        block = next;
        match block.operations.as_slice() {
            [] => {}
            [local, store]
                if matches!(local.kind, OperationKind::EstablishStructuralLocal {})
                    && let OperationKind::StoreStructuralField {
                        disposition: StructuralStoreDisposition::Vacant,
                        destination,
                        path,
                        field: None,
                        value,
                        ..
                    } = &store.kind
                    && path.is_empty()
                    && local
                        .result
                        .structural()
                        .is_some_and(|created| created.place == *destination)
                    && owns_result(value) =>
            {
                place = *destination
            }
            _ => break,
        }
    }
    Lifetime::Unknown
}
