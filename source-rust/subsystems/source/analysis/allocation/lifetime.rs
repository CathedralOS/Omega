use super::super::Lifetime;
use semantic_vocabulary::{BlockId, StructuralCaseId};
use terminal_psi::{
    Block, Operation, OperationKind, StructuralAccess, StructuralArgument,
    StructuralStoreDisposition, TerminalMachine, Terminator,
};

/// The checked activation stack releases the most recent claim first. If the
/// attempt ends its block and the success arm immediately pops a claim, there
/// is no intervening establishment, split or merge that could change the top.
pub(super) fn activation(
    machine: &TerminalMachine,
    cycle: &[BlockId],
    block: &Block,
    operation: &Operation,
    established_case: StructuralCaseId,
) -> Lifetime {
    if let Terminator::StructuralCase {
        source,
        path,
        cases,
    } = &block.terminator
        && path.is_empty()
        && operation
            .result
            .structural()
            .is_some_and(|result| *source == result.place)
        && block
            .operations
            .last()
            .is_some_and(|last| last.id == operation.id)
        && let Some(success) = cases.iter().find(|edge| edge.case == established_case)
        && cycle.binary_search(&success.target).is_ok()
        && let Some(arm) = machine.block(&success.target)
    {
        for action in &arm.operations {
            match action.kind {
                OperationKind::ReleaseActivationClaim { .. } => return Lifetime::Iteration,
                OperationKind::EstablishActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. } => break,
                _ => {}
            }
        }
    }
    Lifetime::Activation
}

/// Follow whole owned results through straight-line initialization of locals.
/// A fallible call may transfer a failure variant, so this is a possible escape.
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
