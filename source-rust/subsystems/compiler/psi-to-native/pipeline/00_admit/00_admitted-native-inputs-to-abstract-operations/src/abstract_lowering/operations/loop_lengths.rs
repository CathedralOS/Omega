//! Move the leading descriptor measurements of a loop header to its unconditional
//! incoming edge. Even a zero-trip loop executes these reads in the original order.
use abstract_operations::{AbstractFunction, AbstractOperation};
use semantic_vocabulary::BlockId;
use terminal_psi::{StructuralAccess, StructuralPathSegment};

use super::loop_fusion::{FlatMap, build_predecessor_map, is_pure_header_op};

fn invariant_input(function: &AbstractFunction, op: &AbstractOperation) -> bool {
    let (place, path) = match op {
        AbstractOperation::ByteSequenceLength { source, .. }
        | AbstractOperation::ElementViewLength { source, .. }
            if source.access == StructuralAccess::SharedBorrow =>
        {
            (source.place, &source.path)
        }
        AbstractOperation::StructuralByteSequenceFieldLength { source, path, .. } => {
            (*source, path)
        }
        _ => return false,
    };
    path.iter()
        .all(|segment| matches!(segment, StructuralPathSegment::Field(_)))
        && function
            .structural_parameter(place)
            .is_some_and(|p| p.access == StructuralAccess::SharedBorrow)
}

fn read_only(op: &AbstractOperation) -> bool {
    match op {
        AbstractOperation::Jump {
            structural_bindings,
            cleanup_actions,
            ..
        } => structural_bindings.is_empty() && cleanup_actions.is_empty(),
        AbstractOperation::Conditional {
            when_true,
            when_false,
            ..
        } => [when_true, when_false]
            .iter()
            .all(|edge| edge.structural_bindings.is_empty() && edge.cleanup_actions.is_empty()),
        AbstractOperation::ByteSequenceRead { .. }
        | AbstractOperation::ElementViewRead { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. } => true,
        _ => is_pure_header_op(op),
    }
}

fn preheader(
    function: &AbstractFunction,
    header: BlockId,
    preds: &FlatMap<BlockId, Vec<BlockId>>,
) -> Option<usize> {
    let [a, b] = preds.get(&header)?.as_slice() else {
        return None;
    };
    'candidate: for (incoming, latch) in [(*a, *b), (*b, *a)] {
        let idx = function
            .blocks
            .binary_search_by_key(&incoming, |b| b.block)
            .ok()?;
        let Some(jump @ AbstractOperation::Jump { target, .. }) =
            function.blocks[idx].operations.last()
        else {
            continue;
        };
        if incoming == header || incoming == latch || *target != header || !read_only(jump) {
            continue;
        }
        // Walk every path into the backedge. Reaching the function entrance or
        // preheader before the header would admit a path bypassing the moved load.
        let mut pending = vec![latch];
        let mut visited = vec![false; function.blocks.len()];
        let mut reached_header = false;
        while let Some(id) = pending.pop() {
            if id == header {
                reached_header = true;
                continue;
            }
            let index = function
                .blocks
                .binary_search_by_key(&id, |b| b.block)
                .ok()?;
            if std::mem::replace(&mut visited[index], true) {
                continue;
            }
            if id == function.entry
                || id == incoming
                || !function.blocks[index].operations.iter().all(read_only)
            {
                continue 'candidate;
            }
            pending.extend(preds.get(&id)?);
        }
        if reached_header {
            return Some(idx);
        }
    }
    None
}

pub(super) fn hoist(function: &mut AbstractFunction) {
    let mut preds = None;
    for idx in 0..function.blocks.len() {
        let block = &function.blocks[idx];
        if block.block == function.entry {
            continue;
        }
        let count = block
            .operations
            .iter()
            .take_while(|op| invariant_input(function, op))
            .count();
        if count == 0 || !block.operations[count..].iter().all(read_only) {
            continue;
        }
        let predecessors = preds.get_or_insert_with(|| build_predecessor_map(function));
        if let Some(target) = preheader(function, block.block, predecessors) {
            let loads: Vec<_> = function.blocks[idx].operations.drain(..count).collect();
            let dest = &mut function.blocks[target].operations;
            let end = dest.len() - 1;
            dest.splice(end..end, loads);
        }
    }
}
